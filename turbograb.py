#!/usr/bin/env python3
"""TurboGrab: a fast video downloader that runs entirely on your iPhone in a-Shell.

  python3 turbograb.py                 open the app (and install it as the command "turbograb")
  python3 turbograb.py LINK            download one link and open the share sheet
  python3 turbograb.py --update        update the site support (yt-dlp)

Options: -q best|1080|720|480|audio|choose   -c CONNECTIONS (1-32, default 16)   -y (do not ask before large downloads)
"""
import argparse
import base64
import ctypes
import http.client
import http.server
import errno
import json
import mimetypes
import os
import plistlib
import queue
import re
import select
import shlex
import shutil
import socket
import ssl
import subprocess
import sys
import threading
import time
import unicodedata
import urllib.parse
import uuid
import zipfile

MIB = 1024 * 1024
TIMEOUT = 20
MAX_JOBS = 3
CONVERT_LIMIT = 1800  # seconds of video that are converted without asking
PACKAGES = 'yt-dlp yt-dlp-ejs certifi'
JS_ENGINE = os.environ.get('TURBOGRAB_JSC', '/System/Library/Frameworks/JavaScriptCore.framework/JavaScriptCore')
JS_LIMIT = 150  # seconds
# The WebKit plugin an earlier version installed can wait forever, or switch to the YouTube app.
os.environ['YTDLP_NO_PLUGINS'] = '1'
QUALITIES = ('best', '1080', '720', '480', 'audio', 'choose')
USER_AGENT = 'Mozilla/5.0 (iPhone; CPU iPhone OS 18_0 like Mac OS X) AppleWebKit/605.1.15 (KHTML, like Gecko) Version/18.0 Mobile/15E148 Safari/604.1'
# Sites that never serve a plain file at the shared link, so we skip checking.
SOCIAL = re.compile(r'(^|\.)(youtube\.com|youtu\.be|tiktok\.com|instagram\.com|facebook\.com|fb\.watch|x\.com|twitter\.com|t\.co|'
                    r'reddit\.com|redd\.it|vimeo\.com|snapchat\.com|threads\.(net|com)|pinterest\.com|pin\.it|twitch\.tv|'
                    r'dailymotion\.com|linkedin\.com|tumblr\.com|bsky\.app)$', re.I)


def in_ashell():
    return sys.platform == 'ios' or (sys.platform == 'darwin' and os.uname().machine.startswith(('iPhone', 'iPad', 'iPod')))


def remove_tree(path):
    """shutil.rmtree can hang a-Shell, so delete one by one."""
    for base, dirs, files in os.walk(path, topdown=False):
        for n in files:
            try:
                os.remove(os.path.join(base, n))
            except OSError:
                pass
        for n in dirs:
            try:
                os.rmdir(os.path.join(base, n))
            except OSError:
                pass
    try:
        os.rmdir(path)
    except OSError:
        pass


# Files that are text, but still files when the link says so.
TEXT_FILES = 'txt csv tsv json xml srt vtt ass md log yaml yml ics vcf rtf tex sql ini conf gpx kml py js css sh'.split()
OTHER_FILES = 'zip rar 7z tar gz tgz bz2 xz pdf epub mobi doc docx xls xlsx ppt pptx odt ods apk ipa dmg iso exe msi deb ttf otf psd'.split()
# How these files start. A site sometimes sends an error page under the name of the file.
SIGNS = {**dict.fromkeys(('zip', 'docx', 'xlsx', 'pptx', 'epub', 'apk', 'ipa', 'odt', 'ods'), b'PK'), 'pdf': b'%PDF', 'rar': b'Rar!',
         '7z': b'7z\xbc\xaf', 'gz': b'\x1f\x8b', 'tgz': b'\x1f\x8b', 'bz2': b'BZh', 'xz': b'\xfd7zXZ', 'png': b'\x89PNG', 'jpg': b'\xff\xd8', 'gif': b'GIF8'}


class UserError(Exception):
    """A problem worth showing to the user as it is. Temporary ones may go away by themselves."""

    def __init__(self, text, temporary=False):
        super().__init__(text)
        self.temporary = temporary


class Cancelled(Exception):
    pass


class HttpError(Exception):
    def __init__(self, status):
        super().__init__(f'the site answered HTTP {status}')
        self.status = status


def default_folder():
    docs = os.path.expanduser('~/Documents')  # the only folder a-Shell shows in Files
    return os.path.join(docs if os.path.isdir(docs) else os.path.expanduser('~'), 'TurboGrab')


# ------------------------------------------------------------------- network

_resolve = socket.getaddrinfo
_fastest = {}


def fast_getaddrinfo(host, port, family=0, type=0, proto=0, flags=0):
    """Puts the address that answers first at the front.

    A site has several addresses. Python tries them one by one and waits the
    full timeout for each dead one (typically IPv6 on a mobile network), where
    Safari tries them side by side. This does the same for yt-dlp and for us.
    """
    found = _resolve(host, port, family, type, proto, flags)
    tcp = [a for a in found if a[1] in (0, socket.SOCK_STREAM)]
    if len({a[4][0] for a in tcp}) < 2 or not port:
        return found
    key = (host, port, family)
    best, when = _fastest.get(key, (None, 0))
    if time.monotonic() - when > 300 or best not in [a[4] for a in tcp]:
        best = _race(tcp)
        if best:
            _fastest[key] = best, time.monotonic()
    return sorted(found, key=lambda a: a[4] != best)


def _race(addresses, wait=5):
    """Connect to all at once; the first that answers wins."""
    socks = {}
    try:
        for fam, _, proto, _, addr in addresses[:8]:
            try:
                k = socket.socket(fam, socket.SOCK_STREAM, proto)
            except OSError:
                continue
            k.setblocking(False)
            socks[k] = addr
            k.connect_ex(addr)
        end, waiting = time.monotonic() + wait, set(socks)
        while waiting and time.monotonic() < end:
            _, ready, bad = select.select([], list(waiting), list(waiting), max(0, end - time.monotonic()))
            for k in {*ready, *bad}:
                if k.getsockopt(socket.SOL_SOCKET, socket.SO_ERROR) == 0:
                    return socks[k]
                waiting.discard(k)
    except (OSError, ValueError):
        pass
    finally:
        for k in socks:
            k.close()
    return None


class Connections:
    """Knows the open connections of every job, so that Cancel can close them at
    once, and so that dead ones are dropped as soon as the phone wakes up."""

    def __init__(self):
        self.lock, self.open = threading.Lock(), {}

    def install(self):
        if getattr(socket.socket, 'turbograb', None):
            return
        socket.socket.turbograb = True
        connect, start = socket.socket.connect, threading.Thread.start

        def owned_connect(sock, address):
            job = getattr(threading.current_thread(), 'job', None)
            if job and job.cancelled.is_set():
                raise OSError('cancelled')
            result = connect(sock, address)
            if job:
                with self.lock:
                    self.open[sock.fileno()] = job, sock.getsockname(), sock.getpeername()
            return result

        def start_with_job(thread):  # threads work for the job of the thread that starts them
            if not hasattr(thread, 'job'):
                thread.job = getattr(threading.current_thread(), 'job', None)
            return start(thread)

        socket.socket.connect, threading.Thread.start = owned_connect, start_with_job

    def drop(self, job=None):
        with self.lock:
            chosen = [(fd, c) for fd, c in self.open.items() if job is None or c[0] is job]
            for fd, (_, here, there) in chosen:
                del self.open[fd]
                try:
                    with socket.socket(fileno=os.dup(fd)) as s:
                        if (s.getsockname(), s.getpeername()) == (here, there):  # the number may be in use for something else
                            s.shutdown(socket.SHUT_RDWR)
                except OSError:
                    pass


open_connections = Connections()


# ---------------------------------------------------------------- downloading

_ssl_context = None


def ssl_context():
    global _ssl_context
    if _ssl_context is None:
        ctx = ssl.create_default_context()
        try:
            import certifi
            ctx.load_verify_locations(certifi.where())
        except ImportError:
            pass
        _ssl_context = ctx
    return _ssl_context


class Client:
    """One keep-alive connection. Each download worker owns one."""

    def __init__(self):
        self.conn = self.key = None

    def close(self):
        if self.conn:
            self.conn.close()
        self.conn = self.key = None

    def get(self, url, headers):
        for _ in range(6):
            u = urllib.parse.urlsplit(url)
            if u.scheme not in ('http', 'https') or not u.hostname:
                raise UserError('Unsupported link.')
            key = (u.scheme, u.hostname, u.port)
            if key != self.key:
                self.close()
                if u.scheme == 'https':
                    proxy = urllib.parse.urlsplit(os.environ.get('HTTPS_PROXY') or os.environ.get('https_proxy') or '')
                    at = (proxy.hostname, proxy.port) if proxy.hostname else (u.hostname, u.port)
                    self.conn = http.client.HTTPSConnection(*at, timeout=TIMEOUT, context=ssl_context())
                    if proxy.hostname:
                        self.conn.set_tunnel(u.hostname, u.port or 443)
                else:
                    self.conn = http.client.HTTPConnection(u.hostname, u.port, timeout=TIMEOUT)
                self.key = key
            path = urllib.parse.quote(u.path or '/', safe="/%:@!$&'()*+,;=~-._")
            query = '?' + urllib.parse.quote(u.query, safe="/?%:@!$&'()*+,;=~-._[]") if u.query else ''
            self.conn.request('GET', path + query, headers={'User-Agent': USER_AGENT, **headers, 'Accept-Encoding': 'identity'})
            res = self.conn.getresponse()
            if res.status in (301, 302, 303, 307, 308) and res.getheader('Location'):
                new = urllib.parse.urljoin(url, res.getheader('Location'))
                self.close()
                if urllib.parse.urlsplit(new).hostname != u.hostname:  # never leak cookies to another site
                    headers = {k: v for k, v in headers.items() if k.lower() not in ('cookie', 'authorization')}
                url = new
                continue
            res.final_url = url
            return res
        raise UserError('Too many redirects.')


def probe(url, headers=None):
    """Ask for one byte to learn the size, the type and whether ranges work."""
    client = Client()
    try:
        res = client.get(url, {**(headers or {}), 'Range': 'bytes=0-0'})
        if res.status not in (200, 206):
            raise HttpError(res.status)
        m = re.search(r'/(\d+)$', res.getheader('Content-Range') or '')
        ranges = res.status == 206 and bool(m)
        return {
            'url': res.final_url, 'ranges': ranges,
            'size': int(m[1]) if ranges else int(res.getheader('Content-Length') or 0),
            'type': (res.getheader('Content-Type') or '').split(';')[0].strip().lower(),
            'disposition': res.getheader('Content-Disposition') or '',
        }
    finally:
        client.close()


class Download:
    """One file over many connections (the "IDM" part).

    The file is cut into chunks that the connections pull one after another.
    When none is left, an idle connection takes over half of the largest
    unfinished chunk, so one slow connection never holds up the end.
    Unfinished work survives run() failing: call run() again to continue.
    """

    def __init__(self, path, connections=16, gate=None, cancelled=None, min_split=MIB // 2, retries=8):
        self.path, self.connections, self.min_split, self.retries = path, connections, min_split, retries
        self.gate = gate or threading.Event()          # cleared = paused
        if gate is None:
            self.gate.set()
        self.cancelled = cancelled or threading.Event()
        self.lock = threading.Lock()
        self.size = self.done = self.hint = 0
        self.pending, self.active = None, []
        self.status = ''                               # what it is waiting for, if anything
        self.checked_url = None                        # the link the finished parts are known to match

    def run(self, url, headers=None):
        self.url, self.headers = url, headers or {}
        info = self._retry_probe()
        if self.pending is not None:  # the notes are only worth something together with the file
            kept = os.path.getsize(self.path) if os.path.exists(self.path) else 0
            if kept < max((b for _, b in self._finished()), default=0):
                self.pending = None
        fd = os.open(self.path, os.O_RDWR | os.O_CREAT, 0o644)
        try:
            if info['ranges'] and info['size']:
                if self.pending is None or self.size != info['size'] or not self._still_matches(fd):
                    self._plan(info['size'])
                self.checked_url = self.url
                self._parallel(fd)
            else:
                self.pending, self.size = None, info['size']
                self._single(fd)
        finally:
            os.close(fd)

    def saved(self):
        """What is needed to continue after the app was closed."""
        with self.lock:
            left = [list(s) for s in [*self.active, *(self.pending or [])] if s[0] < s[1]]
            return {'size': self.size, 'done': self.done, 'left': left, 'started': self.pending is not None}

    def restore(self, state):
        if state.get('started') and os.path.exists(self.path):
            self.size, self.done, self.pending = state['size'], state['done'], [list(s) for s in state['left']]

    def _finished(self):
        """The stretches of the file that are complete."""
        out, pos = [], 0
        for a, b in sorted(self.pending) + [[self.size, self.size]]:
            if a > pos:
                out.append((pos, a))
            pos = max(pos, b)
        return out

    def _still_matches(self, fd):
        """Before continuing with another link or another day: is this still the same file?"""
        if self.url == self.checked_url or not self.done:
            return True
        if self.done != self.size - sum(b - a for a, b in self.pending):
            return False
        finished = self._finished()
        for a, b in {finished[0], max(finished, key=lambda f: f[1] - f[0]), finished[-1]}:
            start = max(a, b - 16384)
            client = Client()
            try:
                res = client.get(self.url, {**self.headers, 'Range': f'bytes={start}-{b - 1}'})
                if res.status != 206 or res.read() != os.pread(fd, b - start, start):
                    return False
            finally:
                client.close()
        return True

    def _retry_probe(self):
        for attempt in range(4):
            self._checkpoint()
            try:
                return probe(self.url, self.headers)
            except (OSError, http.client.HTTPException):
                if attempt == 3:
                    raise
                self.status = f'Connection lost, trying again ({attempt + 1} of 3)'
                self.cancelled.wait(2 ** attempt)

    def _checkpoint(self):
        self.gate.wait()
        if self.cancelled.is_set():
            raise Cancelled()

    def _plan(self, size):
        self.size, self.done = size, 0
        # Chunks stay <= 10 MiB because some sites (YouTube) throttle bigger requests.
        chunk = min(10 * MIB, max(self.min_split, -(-size // (self.connections * 2))))
        self.pending = [[s, min(size, s + chunk)] for s in range(0, size, chunk)]

    def _next(self):
        """Caller holds the lock."""
        if self.pending:
            seg = self.pending.pop(0)
        else:
            big = max(self.active, key=lambda s: s[1] - s[0], default=None)
            if big is None or big[1] - big[0] < 2 * self.min_split:
                return None
            mid = big[0] + (big[1] - big[0] + 1) // 2
            seg, big[1] = [mid, big[1]], mid
        self.active.append(seg)
        return seg

    def _parallel(self, fd):
        self.active, self.workers, self.error = [], 0, None  # unfinished work went back to pending
        while self.pending and not self.error:
            count = max(1, min(self.connections, -(-(self.size - self.done) // self.min_split)))
            self.workers = count
            threads = [threading.Thread(target=self._worker, args=(fd,), daemon=True) for _ in range(count)]
            for t in threads:
                t.start()
            for t in threads:
                t.join()
        if self.error:
            raise self.error
        if self.done != self.size:
            raise OSError(f'incomplete download: {self.done} of {self.size} bytes')

    def _worker(self, fd):
        client, seg, fails = Client(), None, 0
        try:
            while True:
                with self.lock:
                    seg = None if self.error else self._next()
                if seg is None:
                    return
                while seg[0] < seg[1]:
                    before = seg[0]
                    try:
                        self._fetch(client, fd, seg)
                        fails = 0
                    except (OSError, http.client.HTTPException, HttpError) as e:
                        client.close()
                        if getattr(e, 'fatal', False):
                            raise
                        fails = 1 if seg[0] > before else fails + 1
                        busy = isinstance(e, HttpError) and e.status in (429, 503)
                        with self.lock:
                            # The site limits connections: hand the work back, carry on with fewer.
                            if busy and self.workers > 1:
                                return
                        permanent = isinstance(e, HttpError) and not busy and e.status < 500
                        if permanent or fails > self.retries:
                            raise
                        self.status = f'Connection lost, trying again ({fails} of {self.retries})'
                        self.cancelled.wait(min(5, 0.25 * 2 ** fails))
                        self._checkpoint()
                with self.lock:
                    self.active.remove(seg)
        except Exception as e:  # noqa: BLE001 - reported by _parallel
            with self.lock:
                self.error = self.error or e
        finally:
            client.close()
            with self.lock:
                self.workers -= 1
                if seg in self.active:  # keep the unfinished part for later
                    self.active.remove(seg)
                    if seg[0] < seg[1]:
                        self.pending.insert(0, seg)

    def _fetch(self, client, fd, seg):
        self._checkpoint()
        start, end = seg
        res = client.get(self.url, {**self.headers, 'Range': f'bytes={start}-{end - 1}'})
        got = res.getheader('Content-Range') or ''
        if res.status != 206:
            raise HttpError(res.status)
        if not got.startswith(f'bytes {start}-') or not got.endswith(f'/{self.size}'):
            raise OSError('the site sent the wrong part of the file')
        while True:
            self._checkpoint()
            if self.error:
                raise self.error
            data = res.read1(256 * 1024)
            if not data:
                raise OSError('connection closed early')
            with self.lock:
                # seg[1] may have shrunk: another connection took over the tail.
                pos = seg[0]
                data = data[:max(0, seg[1] - pos)]
            self._write(fd, data, pos)
            with self.lock:
                # The tail may have been taken while we wrote; count only our part.
                n = max(0, min(len(data), seg[1] - pos))
                seg[0] += n
                self.done += n
                self.status = ''
                finished, whole = seg[0] >= seg[1], seg[1] == end
            if finished:
                if whole:
                    res.read()       # leaves the connection reusable
                else:
                    client.close()   # more data is coming that we do not want
                return

    @staticmethod
    def _write(fd, data, pos):
        view = memoryview(data)
        try:
            while view:
                n = os.pwrite(fd, view, pos)
                view, pos = view[n:], pos + n
        except OSError as e:
            e.fatal = True  # disk full: retrying cannot help
            raise

    def _single(self, fd):
        """No range support: one connection, restarted from zero on failure."""
        for attempt in range(4):
            if attempt:
                self.status = f'This site cannot continue a download, starting over ({attempt} of 3)'
            client = Client()
            os.ftruncate(fd, 0)
            self.done = 0
            try:
                self._checkpoint()
                res = client.get(self.url, self.headers)
                if res.status != 200:
                    raise HttpError(res.status)
                while True:
                    self._checkpoint()
                    data = res.read1(256 * 1024)
                    if not data:
                        break
                    self._write(fd, data, self.done)
                    self.done += len(data)
                    self.status = ''
                if self.size and self.done != self.size:
                    raise OSError('connection closed early')
                self.size = self.done
                return
            except (OSError, http.client.HTTPException, HttpError) as e:
                if attempt == 3 or getattr(e, 'fatal', False) or (isinstance(e, HttpError) and e.status < 500 and e.status != 429):
                    raise
                self.cancelled.wait(2 ** attempt)
            finally:
                client.close()


# ---------------------------------------------------------- finding the video

def find_url(text):
    """Share sheets often send text such as "Look at this! https://... #fun"."""
    m = re.search(r'https?://[^\s<>"]+', text or '', re.I)
    if not m:
        raise UserError('No link found. Paste a link that starts with https://')
    return m[0].rstrip('\'),.;!’')


def is_real(codec):
    return bool(codec) and codec != 'none'


def is_http(f):
    return f.get('protocol') in ('http', 'https') and not f.get('fragments')


def has_video(f):
    if f.get('vcodec') == 'none' or f.get('ext') == 'mhtml':
        return False
    return is_real(f.get('vcodec')) or bool(f.get('height')) or not is_real(f.get('acodec'))


def video_ok(f):
    """Can the Photos app play it? An unknown codec on social sites is H.264."""
    if not is_real(f.get('vcodec')):
        return f.get('ext') in ('mp4', 'mov', 'm4v')
    return bool(re.match(r'avc|h264|hev|hvc|h265|bytevc1', f['vcodec'], re.I))


def audio_ok(f):
    return not is_real(f.get('acodec')) or bool(re.match(r'mp4a|aac|mp3|ac-3|ec-3|alac', f['acodec'], re.I))


def short_side(f):
    """"1080p" means the short side, so vertical videos are handled correctly."""
    w, h = f.get('width') or 0, f.get('height') or 0
    return min(w, h) if w and h else h


def size_of(f):
    return f.get('filesize') or f.get('filesize_approx') or 0


def pick(info, quality, can_merge, avoid=()):
    """Choose the best formats the iPhone can play. Returns (formats, is_audio)."""
    formats = [f for f in (info.get('formats') or [info]) if f.get('url') and not f.get('has_drm') and f.get('format_id') not in avoid]

    def rank(f):  # original language, no watermark, stereo rather than surround, plain files, bitrate
        language = f.get('language_preference')
        if language is None:  # YouTube's segmented tracks do not say, and are of low quality
            language = 0 if is_http(f) else -1
        return (language, f.get('preference') or 0, (f.get('audio_channels') or 2) <= 2,
                not str(f.get('format_id')).endswith('-drc'), is_http(f), f.get('tbr') or f.get('abr') or 0, size_of(f))

    videos = [f for f in formats if has_video(f)]
    audios = [f for f in formats if not has_video(f) and f.get('acodec') != 'none' and f.get('ext') != 'mhtml']
    audio = max(audios, key=lambda f: (audio_ok(f), *rank(f)), default=None)

    if quality == 'audio':
        with_sound = [f for f in videos if f.get('acodec') != 'none']
        # When every video has its sound built in, a separate track is something
        # else: on TikTok it is the background song, without the voices.
        extra = len(with_sound) == len(videos) and videos and can_merge
        if audio and not extra and (can_merge or audio_ok(audio)):
            return [audio], True
        if with_sound and can_merge:  # smallest video that has the sound in it
            return [min(with_sound, key=lambda f: (not is_http(f), -(f.get('preference') or 0), size_of(f) or f.get('tbr') or 0))], True
        raise UserError('This video has no separate audio.')

    if not can_merge:
        videos = [f for f in videos if f.get('acodec') != 'none' or not audio]
    if not videos:
        if audio:
            return [audio], True
        raise UserError('No downloadable video was found at that link.')
    limit = int(quality) if quality.isdigit() else 10 ** 6
    good = [f for f in videos if video_ok(f) and audio_ok(f)] or videos
    if any(map(short_side, good)):  # do not guess when the size of another playable one is known
        good = [f for f in good if short_side(f)]
    fitting = [f for f in good if short_side(f) <= limit]
    if fitting:
        res = max(map(short_side, fitting))
    else:
        fitting, res = good, min(map(short_side, good))
    fitting = [f for f in fitting if short_side(f) == res]
    # yt-dlp lists worst to best. max() keeps the first of equals, so when nothing
    # else is known (Facebook's "sd" and "hd") the order decides.
    if not (res == 0 and limit <= 480):
        fitting.reverse()
    best = max(fitting,
               key=lambda f: (is_http(f), f.get('acodec') != 'none', *rank(f)))
    return ([best, audio] if best.get('acodec') == 'none' and audio else [best]), False


def codec_name(f):
    c = str(f.get('vcodec') or '')
    for start, name in (('avc', 'H.264'), ('h264', 'H.264'), ('hev', 'H.265'), ('hvc', 'H.265'), ('h265', 'H.265'), ('bytevc1', 'H.265'),
                        ('vp09', 'VP9'), ('vp9', 'VP9'), ('vp8', 'VP8'), ('av01', 'AV1')):
        if c.lower().startswith(start):
            return name
    return ''


def all_qualities(info, can_merge):
    """Everything the site offers, best first: [(label, formats, is_audio)]."""
    seconds = info.get('duration') or 0

    def size(formats):
        sizes = [size_of(f) or (f.get('tbr') or 0) * 125 * seconds for f in formats]
        about = 'about ' if any(sizes) and not all(size_of(f) for f in formats) else ''
        return about + human(sum(sizes)) if sizes[0] else 'size not given'

    formats = [f for f in (info.get('formats') or [info]) if f.get('url') and not f.get('has_drm') and f.get('ext') != 'mhtml']
    audio = None
    try:
        audio = pick(info, 'audio', can_merge)[0]
    except UserError:
        pass
    separate = audio and not has_video(audio[0])
    found = {}
    for n, f in enumerate(formats):
        if not has_video(f):
            continue
        silent = f.get('acodec') == 'none'
        if silent and separate and not can_merge:
            continue
        name = f'{short_side(f)}p' if short_side(f) else {'hd': 'HD', 'sd': 'SD'}.get(str(f.get('format_id')).lower(), f'Version {n + 1}' if len([x for x in formats if has_video(x)]) > 1 else 'Original')
        fps = f' {round(f["fps"])} fps' if (f.get('fps') or 0) > 31 else ''
        parts = [f, *audio] if silent and separate else [f]
        extra = [codec_name(f)] if codec_name(f) else []
        if str(f.get('format_note') or '').lower().find('watermark') >= 0:
            extra.append('watermark')
        if silent and not separate:
            extra.append('no sound')
        if not (video_ok(f) and audio_ok(f)):
            extra.append('not for Photos' if seconds > CONVERT_LIMIT else 'converted for Photos')
        label = ' · '.join([name + fps, *extra])
        rank = (is_http(f), not silent, f.get('preference') or 0, f.get('tbr') or 0, size_of(f), n)
        # The same picture often comes from several servers: keep the best of each kind.
        if label not in found or rank > found[label][0]:
            found[label] = rank, short_side(f), video_ok(f), parts
    rows = sorted(found.items(), key=lambda x: (x[1][1], x[1][2], x[1][0]), reverse=True)
    out = [(label.replace(' · ', f' · {size(parts)} · ', 1) if ' · ' in label else f'{label} · {size(parts)}', parts, False)
           for label, (_, _, _, parts) in rows]
    if audio:
        out.append((f'Only the sound · {size(audio) if separate else "from the video"}', audio, True))
    return out


def clean_name(title):
    title = re.sub(r'^[\d.,]+[KMB]? views\b[^|]*\| ', '', title or '')  # Facebook puts the counters first
    s = ''.join(' ' if c in '/\\:*?"\'`$<>|' or unicodedata.category(c) in ('Cc', 'Cf') else c for c in title or '')
    s = ' '.join(s.split()).lstrip('.-')[:70].strip()
    while len(s.encode()) > 180:
        s = s[:-1]
    return s or 'video'


NETWORK = r'timed? ?out|unreachable|refused|reset by peer|resolve|nodename|name or service|network is down|connection (?:lost|aborted|closed)|not connected|broken pipe'
TEMPORARY = NETWORK + r'|HTTP Error 5\d\d|HTTP 5\d\d|impersonat|unable to extract|temporar'


def explain(message):
    """Turns a technical message into one that says what to do."""
    msg = re.sub(r'\x1b\[[0-9;]*m', '', str(message))
    msg = re.sub(r'^ERROR:\s*', '', msg).replace('\r', '').split('; please report this issue')[0]

    def has(pattern):
        return re.search(pattern, msg, re.I)
    if has(r'unsupported url'):
        name = has(r'https?://(?:www\.)?([^/\s]+)')
        return (f'Not supported: TurboGrab cannot read videos from {name[1] if name else "this site"}, '
                'or the link does not lead to a video.')
    if has(r'no space left|errno 28'):
        return 'Not enough storage on this iPhone. Free up space and tap Try again: the finished part is kept.'
    if has(r'drm|copy.?protected'):
        return 'This video is copy-protected and cannot be downloaded.'
    if has(r'rate-?limit|not a bot|too many requests|HTTP Error 429'):
        return ('The site is limiting your connection for now. Wait a while, or switch between Wi-Fi and mobile data. '
                'If that does not help, add cookies.txt (see the README).')
    if has(r'no video|there is no video|no media'):
        return 'No video was found in this post. Photo posts are not supported.'
    if has(r'log ?in|cookies|sign in|empty media response|private|members.only|age.restricted'):
        return f'Login required: the site shows this video only to signed-in users. The README explains how to add cookies.txt. The site said: {msg[:160]}'
    if has(r'your country|geo.?restrict|not available in'):
        return 'This video is not available in your country.'
    if has(r'HTTP (?:Error )?(?:404|410)|not found|unavailable|removed|deleted|does not exist|no longer'):
        return 'Video unavailable: it may have been deleted or made private. Check that the link opens in Safari.'
    if has(r'403|forbidden'):
        return ('The site refused the request (HTTP 403). Check that the link opens in Safari, then try again later, '
                'on another network, or with cookies.txt (see the README).')
    if has(NETWORK):
        return ('Your internet connection could not reach this site. Check that the site opens in Safari. '
                'Then try again on Wi-Fi or mobile data, or with a VPN if the site is blocked where you are.')
    if has(r'HTTP (?:Error )?5\d\d'):
        return 'The site has a problem on its side right now. Try again in a few minutes.'
    if has(r'impersonat'):
        return 'The site did not accept the request this time. Trying again often works.'
    return f'The site could not be read: {msg[:200]} (if this keeps happening, run: turbograb --update)'


class Watcher:
    """Receives yt-dlp's messages: shows what it is doing, and lets Cancel interrupt it."""

    def __init__(self, job=None):
        self.job = job

    def debug(self, msg):
        job, msg = self.job, str(msg)
        if job:
            if job.cancelled.is_set():
                raise Cancelled()
            retry = re.search(r'Retrying.*?\((\d+)/(\d+)\)', msg)
            m = re.match(r'\[[\w:+-]+\] (?:\[\w+[^\]]*\] )?(?:[\w-]+: )?((?:Downloading|Solving|Extracting) .{3,60})', msg)
            if retry:
                job.step = f'Connection lost, trying again ({retry[1]} of {retry[2]})'
            elif m:
                job.step = m[1]

    info = warning = error = debug


def run_javascript(code):
    """Runs code in the JavaScript engine that is part of iOS and returns what it prints."""
    js = ctypes.CDLL(JS_ENGINE)
    ptr = ctypes.c_void_p
    for name, result, args in (
            ('JSGlobalContextCreate', ptr, [ptr]), ('JSGlobalContextRelease', None, [ptr]),
            ('JSStringCreateWithUTF8CString', ptr, [ctypes.c_char_p]), ('JSStringRelease', None, [ptr]),
            ('JSEvaluateScript', ptr, [ptr, ptr, ptr, ptr, ctypes.c_int, ctypes.POINTER(ptr)]),
            ('JSValueToStringCopy', ptr, [ptr, ptr, ptr]), ('JSStringGetMaximumUTF8CStringSize', ctypes.c_size_t, [ptr]),
            ('JSStringGetUTF8CString', ctypes.c_size_t, [ptr, ctypes.c_char_p, ctypes.c_size_t])):
        fn = getattr(js, name)
        fn.restype, fn.argtypes = result, args
    answer = {}

    def text(ctx, value):
        copy = js.JSValueToStringCopy(ctx, value, None)
        if not copy:
            return ''
        buf = ctypes.create_string_buffer(js.JSStringGetMaximumUTF8CStringSize(copy))
        js.JSStringGetUTF8CString(copy, buf, len(buf))
        js.JSStringRelease(copy)
        return buf.value.decode(errors='replace')

    def work():
        ctx = js.JSGlobalContextCreate(None)
        try:
            for part in ("var __out='';var console={log:function(x){__out+=x}};console.error=console.warn=console.info=console.debug=function(){};",
                         code, '__out'):
                source, error = js.JSStringCreateWithUTF8CString(part.encode()), ptr()
                value = js.JSEvaluateScript(ctx, source, None, None, 1, ctypes.byref(error))
                js.JSStringRelease(source)
                if error.value:
                    answer['error'] = text(ctx, error)
                    return
            answer['out'] = text(ctx, value)
        finally:
            js.JSGlobalContextRelease(ctx)

    # A thread of its own: a big stack for deeply nested code, and the page stays alive meanwhile.
    old = threading.stack_size(16 * MIB)
    try:
        t = threading.Thread(target=work, daemon=True)
        t.start()
    finally:
        threading.stack_size(old)
    t.join(JS_LIMIT)
    if 'out' not in answer:
        raise RuntimeError(answer.get('error') or 'the JavaScript engine took too long')
    return answer['out']


def register_js_engine():
    """YouTube hides its links behind a JavaScript puzzle. Let yt-dlp solve it with run_javascript."""
    if not os.path.exists(JS_ENGINE) and not in_ashell():  # iOS does not show its libraries as files
        return
    try:
        from yt_dlp.extractor.youtube.jsc._builtin.ejs import EJSBaseJCP
        from yt_dlp.extractor.youtube.jsc.provider import JsChallengeProviderError, register_preference, register_provider

        @register_provider
        class TurboGrabJCP(EJSBaseJCP):
            PROVIDER_NAME = JS_RUNTIME_NAME = 'iOS JavaScript'
            PROVIDER_VERSION = '1'
            BUG_REPORT_LOCATION = 'TurboGrab'

            def is_available(self):
                return self._available

            def _run_js_runtime(self, stdin):
                try:
                    return run_javascript(stdin)
                except (RuntimeError, OSError, AttributeError) as e:
                    type(self).is_available = lambda _: False  # do not wait for it again
                    raise JsChallengeProviderError(str(e)) from e

        register_preference(TurboGrabJCP)(lambda provider, requests: 2000)
    except (ImportError, AttributeError, AssertionError) as e:
        print(f'YouTube may be limited: {e}')


class Site:
    """Everything that touches yt-dlp. Safe to use from several threads: every call has its own YoutubeDL."""

    def __init__(self, folder):
        import yt_dlp
        from yt_dlp.postprocessor import FFmpegPostProcessor
        self.yt_dlp, self.folder = yt_dlp, folder
        register_js_engine()
        with yt_dlp.YoutubeDL(self._options()) as ydl:
            self.can_merge = bool(FFmpegPostProcessor(ydl).available)

    def _options(self, job=None, **extra):
        opts = {
            'quiet': True, 'noprogress': True, 'logger': Watcher(job), 'noplaylist': True, 'playlist_items': '1:20',
            'socket_timeout': TIMEOUT, 'cachedir': os.path.join(self.folder, '.cache'),
            # Only the command line has these by default. Without them one lost piece ends the whole download.
            # The first number is for lost connections, the second for refusals such as "too many requests".
            'retries': 7, 'fragment_retries': 5, 'skip_unavailable_fragments': False,
            'retry_sleep_functions': {k: lambda n: min(5, 0.25 * 2 ** n) for k in ('http', 'fragment')}, **extra,
        }
        cookies = os.path.join(self.folder, 'cookies.txt')
        if os.path.exists(cookies):
            opts['cookiefile'] = cookies
        # On an iPhone register_js_engine does this job, and there are no other programs to look for.
        opts['js_runtimes'] = {'node': {}} if shutil.which('node') else {}
        return opts

    def find(self, url, job=None):
        """Returns [{title, formats...}], one per video in the post."""
        host = urllib.parse.urlsplit(url).hostname or ''
        ways = [{}, {}]  # a second try, since mobile networks drop requests
        if not SOCIAL.search(host):
            try:
                f = self._plain_file(url)
                if f:
                    return [f]
            except (OSError, http.client.HTTPException):
                ways = [{}]  # that was already one try
        if re.search(r'(^|\.)(x|twitter)\.com$|^t\.co$', host, re.I):
            ways.insert(1, {'extractor_args': {'twitter': {'api': ['syndication']}}})  # another X server
        problem = None
        for extra in ways:
            try:
                entries = self._extract(url, extra, job)
                break
            except self.yt_dlp.utils.YoutubeDLError as e:
                temporary = bool(re.search(TEMPORARY, str(e), re.I))
                problem = problem or UserError(explain(e), temporary)
                if not temporary and problem.temporary is False:
                    raise problem from e
        else:
            raise problem
        if any(e.get('is_live') for e in entries):
            raise UserError('Live streams cannot be downloaded. Try again when it has ended.')
        if not entries:
            raise UserError('No downloadable video was found at that link.')
        first = entries[0]
        if first.get('direct') and 'unknown' in str(first.get('ext')):  # yt-dlp met a file it does not know
            size = first.get('filesize') or ((first.get('formats') or [{}])[0].get('filesize')) or 0
            f = self._as_file({'url': first.get('url') or url, 'size': size, 'type': 'application/octet-stream', 'disposition': ''})
            return [f] if f else entries
        return entries

    def _extract(self, url, extra, job=None):
        with self.yt_dlp.YoutubeDL(self._options(job, **extra)) as ydl:
            info = ydl.extract_info(url, download=False)
            entries = [e for e in info['entries'] if e] if info.get('entries') is not None else [info]
            for e in entries:
                e.setdefault('title', info.get('title'))
                for f in e.get('formats') or [e]:
                    if f.get('url'):
                        f['_cookie'] = ydl.cookiejar.get_cookie_header(f['url'])
        return entries

    @staticmethod
    def _plain_file(url):
        """Links straight to a file (zip, pdf, mp4...) need no extraction."""
        for wait in (1, 2, 4, None):
            try:
                p = probe(url)
                break
            except HttpError as e:
                if wait is None or e.status != 429 and e.status < 500:
                    return None
                time.sleep(wait)  # busy or limiting: that says nothing about what the link is
        return Site._as_file(p)

    @staticmethod
    def _as_file(p):
        m = re.search(r"filename\*=(?:UTF-8'')?\"?([^;\"]+)", p['disposition'], re.I) or re.search(r'filename="?([^";]+)', p['disposition'], re.I)
        name = urllib.parse.unquote(m[1] if m else os.path.basename(urllib.parse.urlsplit(p['url']).path)) or 'download'
        title, ext = os.path.splitext(os.path.basename(name))
        kind = ext[1:].lower()
        attached = p['disposition'].lower().startswith('attachment')
        if 'html' in p['type'] and not (attached and kind in ('html', 'htm')):
            if kind in OTHER_FILES:
                raise UserError(f'This link opens a web page instead of the {kind.upper()} file. The site may want a login, '
                                'or the page has its own download button: copy the link of that button.')
            return None
        if not p['type'] or re.search(r'mpegurl|dash', p['type']) or kind in ('m3u8', 'mpd'):
            return None
        if re.search(r'xml|json|^text/', p['type']) and not attached and kind not in TEXT_FILES + OTHER_FILES:
            return None
        return {'title': title, 'plain': True, 'url': p['url'], 'filesize': p['size'], 'format_id': 'file',
                'ext': re.sub(r'\W', '', ext) or (mimetypes.guess_extension(p['type']) or '.bin')[1:]}

    def fetch(self, job, f, part):
        """One segmented track (HLS/DASH), or a file the fast way could not get. Uses what find() returned."""
        def hook(d):
            job.gate.wait()
            if job.cancelled.is_set():
                raise Cancelled()
            part.done = int(d.get('downloaded_bytes') or 0)
            part.size = int(d.get('total_bytes') or d.get('total_bytes_estimate') or 0)
            job.step = ''

        info = {k: job.info.get(k) for k in ('id', 'title', 'duration', 'extractor', 'extractor_key', 'webpage_url')}
        info.update(f)
        if f.get('_cookie'):
            info['http_headers'] = {**(f.get('http_headers') or {}), 'Cookie': f['_cookie']}
        extra = {'http_chunk_size': 10 * MIB} if is_http(f) else {}  # clashes with streams made of byte ranges
        opts = self._options(job, concurrent_fragment_downloads=part.connections, **extra)
        try:
            with self.yt_dlp.YoutubeDL(opts) as ydl:
                ydl.add_progress_hook(hook)
                ok, _ = ydl.dl(part.path, info)
        except self.yt_dlp.utils.YoutubeDLError as e:
            raise UserError(explain(e), bool(re.search(TEMPORARY, str(e), re.I))) from e
        if not ok or not os.path.exists(part.path) or not os.path.getsize(part.path):
            raise UserError('The site sent an empty file. Try again later.', True)
        part.done = part.size = os.path.getsize(part.path)


# -------------------------------------------------------------- checking files

PHOTOS_VIDEO, PHOTOS_AUDIO = ('avc1', 'avc3', 'hvc1'), ('mp4a', 'ac-3', 'ec-3', 'alac')


def mp4_info(path):
    """Reads the index of an MP4 file. Returns None when it is not one.

    whole: no part of the file is missing. fragmented: Photos wants it repacked.
    """
    def boxes(f, pos, end):
        while pos + 8 <= end:
            f.seek(pos)
            head = f.read(16)
            size, kind, skip = int.from_bytes(head[:4], 'big'), head[4:8].decode('latin1'), 8
            if size == 1:
                size, skip = int.from_bytes(head[8:16], 'big'), 16
            elif size == 0:
                size = end - pos
            if size < skip:
                return
            yield kind, pos + skip, pos + size
            pos += size

    size = os.path.getsize(path)
    out = {'video': None, 'audio': None, 'width': 0, 'height': 0, 'duration': 0, 'whole': True, 'fragmented': False}
    found = False
    with open(path, 'rb') as f:
        def number(pos, n):
            f.seek(pos)
            return int.from_bytes(f.read(n), 'big')

        def seconds(a):
            v1 = number(a, 1) == 1
            scale, length = (number(a + 20, 4), number(a + 24, 8)) if v1 else (number(a + 12, 4), number(a + 16, 4))
            return length / scale if scale and length < (1 << 63 if v1 else 0xffffffff) else 0

        for kind, a, b in boxes(f, 0, size):
            if not found and kind not in ('ftyp', 'free', 'skip', 'mdat', 'moov', 'wide', 'styp', 'sidx', 'uuid', 'pnot', 'moof', 'meta', 'emsg', 'prft', 'mfra'):
                return None
            out['whole'] &= b <= size
            if kind != 'moov' or b > size:
                continue
            found = True
            for k, a1, b1 in boxes(f, a, b):
                if k == 'mvhd':
                    out['duration'] = seconds(a1)
                out['fragmented'] |= k == 'mvex'
                if k != 'trak':
                    continue
                handler, table = '', {}
                for k2, a2, b2 in boxes(f, a1, b1):
                    if k2 == 'mdia':
                        for k3, a3, b3 in boxes(f, a2, b2):
                            if k3 == 'hdlr':
                                f.seek(a3 + 8)
                                handler = f.read(4).decode('latin1')
                            if k3 == 'minf':
                                for k4, a4, b4 in boxes(f, a3, b3):
                                    if k4 == 'stbl':
                                        table = {k5: a5 for k5, a5, _ in boxes(f, a4, b4)}
                if handler not in ('vide', 'soun') or 'stsd' not in table:
                    continue
                entry = table['stsd'] + 8
                f.seek(entry + 4)
                codec = f.read(4).decode('latin1')
                if handler == 'soun':
                    out['audio'] = out['audio'] or codec
                elif not out['video']:
                    out.update(video=codec, width=number(entry + 32, 2), height=number(entry + 34, 2))
                for k5, n in (('stco', 4), ('co64', 8)):  # the last piece of picture or sound must be inside the file
                    if k5 in table and number(table[k5] + 4, 4):
                        out['whole'] &= number(table[k5] + 8 + (number(table[k5] + 4, 4) - 1) * n, n) < size
    return out if found else None


def clock(seconds):
    n = int(round(seconds))
    return f'{n // 3600}:{n % 3600 // 60:02}:{n % 60:02}' if n >= 3600 else f'{n // 60}:{n % 60:02}'


def free_space(folder):
    try:
        return shutil.disk_usage(folder).free
    except (OSError, AttributeError):
        return None


# ----------------------------------------------------------------------- jobs

class Track:
    """Progress of a track that yt-dlp downloads. Looks like a Download to the rest."""

    def __init__(self, path, connections, hint):
        self.path, self.connections, self.hint = path, connections, hint
        self.size = self.done = 0
        self.status = ''

    def saved(self):
        return None


class Job:
    def __init__(self, app, url, quality, index=None, id=None):
        self.id = id or uuid.uuid4().hex[:12]
        self.app, self.url, self.quality, self.index = app, url, quality, index
        self.connections = app.connections
        self.temp = os.path.join(app.folder, f'.part-{self.id}')
        self.title, self.path, self.error, self.note, self.photos = '', None, None, None, None
        self.info, self.formats, self.parts, self.audio = None, [], [], False
        self.agreed, self.avoid, self.restored = False, set(), None
        self.choices, self.question, self.offer = [], None, None
        self.options, self.exact = [], None
        self.gate, self.cancelled = threading.Event(), threading.Event()
        self.gate.set()
        self.streams = []
        self.notes_lock, self.closed = threading.Lock(), False
        self.reset()

    def reset(self):
        """Ready for another try. What was already downloaded stays."""
        self.state, self.error, self.temporary = 'waiting', None, False
        self.done = self.total = self.speed = 0
        self.samples, self.tries, self.step, self.since, self.percent = [], 0, '', time.monotonic(), None

    def report(self, done, total):
        now = time.monotonic()
        self.done, self.total = done, max(done, total or 0)
        if not self.samples or now - self.samples[-1][0] >= 0.2:
            self.samples = [s for s in self.samples if now - s[0] < 3] + [(now, done)]
        t, d = self.samples[0]
        if now - t > 0.3:
            self.speed = max(0, int((done - d) / (now - t)))

    def view(self):
        step = self.step
        if self.streams and self.state == 'downloading':
            self.report(sum(d.done for d in self.streams), sum(d.size or d.hint for d in self.streams))
            step = next((d.status for d in self.streams if d.status), step)
        paused = not self.gate.is_set()
        return {
            'id': self.id, 'title': self.title or self.url, 'state': 'paused' if paused and self.state == 'downloading' else self.state,
            'done': self.done, 'total': self.total, 'speed': 0 if paused else self.speed, 'error': self.error, 'note': self.note,
            'step': step, 'wait': int(time.monotonic() - self.since), 'percent': self.percent,
            'question': self.question, 'choices': self.choices, 'options': [o[0] for o in self.options] if self.state == 'asking' else [], 'offer': self.offer,
            'kept': sum(d.done for d in self.streams) if self.state == 'failed' else 0,
            'name': os.path.basename(self.path) if self.path else None,
        }

    def open_folder(self):
        with self.notes_lock:
            self.closed = False
            os.makedirs(self.temp, exist_ok=True)

    def close_folder(self):
        """Deletes the parts and the notes. Nothing may write there afterwards: a forgotten note would start the download again."""
        with self.notes_lock:
            self.closed = True
            remove_tree(self.temp)

    def save(self):
        """Written every few seconds, so that a download survives when iOS closes a-Shell."""
        with self.notes_lock:
            self._save_notes()

    def _save_notes(self):
        if self.closed or not os.path.isdir(self.temp) or self.cancelled.is_set() or self.state == 'ready':
            return
        data = {'url': self.url, 'quality': self.quality, 'index': self.index, 'title': self.title, 'agreed': self.agreed,
                'avoid': sorted(self.avoid), 'exact': self.exact, 'failed': self.error if self.state == 'failed' and not self.temporary else None,
                'paused': not self.gate.is_set(), 'formats': [f.get('format_id') for f in self.formats],
                'streams': [d.saved() for d in self.streams]}
        try:
            name = os.path.join(self.temp, 'state.json')
            with open(name + '.new', 'w') as f:
                json.dump(data, f)
            os.replace(name + '.new', name)
        except OSError:
            pass


class App:
    """Every download has its own thread. Only ffmpeg and the share sheet use the main
    thread, one at a time, because a-Shell expects commands to be started from there."""

    def __init__(self, folder, connections=16, restore=False):
        self.folder, self.connections = folder, connections
        self.phone = Phone()
        os.makedirs(folder, exist_ok=True)
        self.work, self.long_work = queue.Queue(), queue.Queue()  # conversions let the quick jobs of others go first
        self.jobs = {}
        self.lock = threading.RLock()
        self.on_wake = []
        self.settings = {'ask_above_gb': 1, 'keep_copy': False}
        try:
            with open(os.path.join(folder, '.settings.json')) as f:
                self.settings.update(json.load(f))
        except (OSError, ValueError):
            pass
        open_connections.install()
        self.site = Site(folder)
        self._clean_leftovers()
        if restore:
            self._restore()
        threading.Thread(target=self._keep_watch, args=(restore,), daemon=True).start()

    def change_settings(self, new):
        try:
            if 'ask_above_gb' in new:
                self.settings['ask_above_gb'] = min(1000, max(0, float(new['ask_above_gb'])))
            if 'keep_copy' in new:
                self.settings['keep_copy'] = new['keep_copy'] is True
        except (TypeError, ValueError):
            raise UserError('That is not a valid size.') from None
        with open(os.path.join(self.folder, '.settings.json'), 'w') as f:
            json.dump(self.settings, f)

    def _clean_leftovers(self):
        for n in os.listdir(self.folder):  # recent ones may belong to another window, or can be continued
            p = os.path.join(self.folder, n)
            if n.startswith('.part-'):
                state = os.path.join(p, 'state.json')
                days = 7 if os.path.exists(state) else 1
                if time.time() - os.path.getmtime(state if days == 7 else p) > days * 86400:
                    remove_tree(p)

    def _restore(self):
        """Downloads that were cut off when a-Shell was closed."""
        for n in sorted(os.listdir(self.folder)):
            state = os.path.join(self.folder, n, 'state.json')
            try:
                if not n.startswith('.part-') or n[6:] in self.jobs or time.time() - os.path.getmtime(state) < 8:
                    continue  # a fresh one belongs to another window that is still running
                with open(state) as f:
                    d = json.load(f)
                job = Job(self, d['url'], d['quality'], d['index'], n[6:])
            except (OSError, ValueError, KeyError):
                continue
            job.title, job.agreed, job.avoid, job.restored = d.get('title') or '', d.get('agreed'), set(d.get('avoid') or []), d
            job.exact = d.get('exact')
            if d.get('failed') or d.get('paused'):
                job.state, job.error = 'failed', d.get('failed') or 'This download was paused when TurboGrab was closed.'
            with self.lock:
                self.jobs[job.id] = job
        self._pump()

    def _keep_watch(self, restore):
        """Saves progress, and notices when iOS had put a-Shell to sleep."""
        last, started = time.time(), time.monotonic()
        while True:
            time.sleep(1)
            now = time.time()
            if now - last > 6:
                self.woke_up()
            last = now
            with self.lock:
                jobs = list(self.jobs.values())
            for j in jobs:
                if int(now) % 2 == 0:
                    j.save()
            if restore and time.monotonic() - started > 12:  # the ones that were too fresh at the start
                restore = False
                self._restore()

    def woke_up(self):
        """Connections do not survive the sleep. Close them now instead of waiting for them to time out."""
        open_connections.drop()
        for fn in self.on_wake:
            fn()
        with self.lock:
            again = [j for j in self.jobs.values() if j.state == 'failed' and j.temporary]
        for j in again:
            j.reset()
        self._pump()

    # -- called from any thread

    def add(self, text, quality='best', index=None):
        url = find_url(text)
        if quality not in QUALITIES:
            raise UserError('Unknown quality.')
        with self.lock:
            for j in self.jobs.values():
                if (j.url, j.quality, j.index or 0) == (url, quality, index or 0) and j.state != 'cancelled':
                    if j.state != 'ready':
                        raise UserError('This link is already in your list.')
                    if j.path and os.path.exists(j.path):
                        raise UserError('You already downloaded this one. Tap Clear first if you want it again.')
            job = Job(self, url, quality, index)
            self.jobs[job.id] = job
        self._pump()
        return job

    def _pump(self):
        with self.lock:
            busy = sum(j.state in ('finding', 'downloading', 'finishing') for j in self.jobs.values())
            for j in list(self.jobs.values()):
                if busy >= MAX_JOBS:
                    break
                if j.state == 'waiting':
                    j.state, j.since = 'finding', time.monotonic()
                    busy += 1
                    self._start(j, self._find)

    def _start(self, job, fn):
        t = threading.Thread(target=self._guard, args=(job, fn), daemon=True)
        t.job = job
        t.start()

    def act(self, job, action):
        if action == 'pause':
            job.gate.clear()
            job.save()
        elif action == 'resume':
            job.samples = []
            job.gate.set()
        elif action == 'cancel':
            with self.lock:
                idle = job.state in ('waiting', 'ready', 'failed', 'asking')
                self.jobs.pop(job.id, None)
                job.cancelled.set()
                job.gate.set()
            open_connections.drop(job)
            if idle:
                job.state = 'cancelled'
                job.close_folder()
            self._pump()
        elif action == 'retry' and job.state == 'failed':
            job.gate.set()
            job.reset()
            self._pump()
        elif re.fullmatch(r'pick\d+', action) and job.state == 'asking' and int(action[4:]) < len(job.options):
            _, job.formats, job.audio = job.options[int(action[4:])]
            size, free = self._size(job, job.formats), free_space(self.folder)
            if size and free is not None and size + 100e6 > free:
                raise UserError(f'Not enough storage for this one: it needs {human(size)}, and there are {human(free)}.')
            job.exact = [[f.get('format_id') for f in job.formats], job.audio]
            job.agreed, job.question, job.options, job.state = True, None, [], 'downloading'
            self._start(job, self._download)
        elif action in ('go', 'q1080', 'q720', 'q480') and job.state == 'asking':
            if action != 'go':
                job.quality = action[1:]
                job.formats, job.audio = pick(job.info, job.quality, self.site.can_merge, job.avoid)
            elif not any(c['do'] == 'go' for c in job.choices):
                raise UserError('There is not enough free space for this.')
            job.agreed, job.question, job.choices = True, None, []
            job.state = 'downloading'
            self._start(job, self._download)
        elif action == 'other' and job.state == 'ready' and job.offer == 'other':
            job.avoid |= {f.get('format_id') for f in job.formats}
            job.streams, job.path, job.note, job.offer, job.photos, job.exact = [], None, None, None, None, None
            job.quality = 'best' if job.quality == 'choose' else job.quality
            job.reset()
            self._pump()
        elif action == 'convert' and job.state == 'ready' and job.offer == 'convert':
            job.state, job.offer = 'finishing', None
            job.step = 'Waiting to be converted'
            self.long_work.put((job, self._convert_later))
        elif action == 'share' and job.path:
            self.work.put((job, self.share))
        else:
            raise UserError('That is not possible right now.')

    # -- main thread

    def step(self, timeout=0.5):
        try:
            job, fn = self.work.get_nowait() if self.work.qsize() else self.long_work.get_nowait()
        except queue.Empty:
            try:
                job, fn = self.work.get(timeout=timeout)
            except queue.Empty:
                return
        if job is None:
            fn(None)
        else:
            self._guard(job, fn)

    # -- a job's own thread, or the main thread for _finish

    def _guard(self, job, fn):
        try:
            if job.cancelled.is_set():
                raise Cancelled()
            fn(job)
        except Exception as e:  # noqa: BLE001 - shown to the user
            if job.cancelled.is_set() or isinstance(e, Cancelled):
                job.close_folder()
                job.state = 'cancelled'
            else:
                if isinstance(e, UserError):
                    job.error, job.temporary = str(e), e.temporary
                elif isinstance(e, (OSError, http.client.HTTPException, HttpError)):
                    text = 'no space left' if getattr(e, 'errno', None) == errno.ENOSPC else str(e) or 'connection lost'
                    network = isinstance(e, (OSError, http.client.HTTPException)) and not getattr(e, 'fatal', False)
                    job.error, job.temporary = explain(text), network or getattr(e, 'status', 0) >= 500
                    if network and job.error.startswith('The site could not be read'):
                        job.error = 'The connection was interrupted. Check your internet connection.'
                else:
                    job.error = f'Something went wrong inside TurboGrab: {e or type(e).__name__}'
                kept = sum(d.done for d in job.streams)
                if not kept:
                    job.close_folder()
                elif job.temporary:
                    job.error += f' The {human(kept)} already downloaded are kept.'
                job.state, job.percent = 'failed', None
                job.save()
        self._pump()

    def _find(self, job):
        items = self.site.find(job.url, job)
        if job.cancelled.is_set():
            raise Cancelled()
        if job.index is None:
            job.index = 0
            with self.lock:  # a post with several videos becomes several downloads
                for i in range(1, len(items)):
                    extra = Job(self, job.url, job.quality, i)
                    extra.title = items[i].get('title') or ''
                    self.jobs[extra.id] = extra
        if job.index >= len(items):
            raise UserError('Video unavailable: it is no longer in the post.')
        info = job.info = items[job.index]
        job.title = info.get('title') or 'video'
        job.step = ''
        if info.get('plain'):
            job.formats, job.audio = [info], False
        else:
            if job.quality == 'choose' and not job.exact:
                job.options = all_qualities(info, self.site.can_merge)
                if not job.options:
                    raise UserError('No downloadable video was found at that link.')
                job.question, job.choices, job.state = 'Choose a quality', [], 'asking'
                return
            job.formats, job.audio = self._chosen(job) or pick(info, job.quality, self.site.can_merge, job.avoid)
            if not self.site.can_merge:
                job.note = 'ffmpeg was not found, so the quality may be limited.'
        if not self._ask(job):
            job.state = 'downloading'
            self._download(job)

    @staticmethod
    def _chosen(job):
        """The quality picked from the list, when it is still there after getting fresh links."""
        if not job.exact or job.avoid:
            return None
        ids, audio = job.exact
        have = {f.get('format_id'): f for f in job.info.get('formats') or [job.info]}
        return ([have[i] for i in ids], audio) if all(i in have for i in ids) else None

    def _size(self, job, formats):
        """Best guess in bytes, or 0 when the site gives nothing to go by."""
        seconds = job.info.get('duration') or 0
        sizes = [size_of(f) or (f.get('tbr') or 0) * 125 * seconds for f in formats]
        return int(sum(sizes)) if sizes[0] else 0  # the picture counts, a missing sound size hardly matters

    def _true_sizes(self, job, formats):
        """Sites often overstate the size, X more than ten times. Ask the server before bothering the user."""
        for f in formats:
            if is_http(f) and not f.get('filesize'):
                headers = {**(f.get('http_headers') or {}), **({'Cookie': f['_cookie']} if f.get('_cookie') else {})}
                try:
                    f['filesize'] = probe(f['url'], headers)['size'] or None
                except (OSError, http.client.HTTPException, HttpError, UserError):
                    pass

    def _ask(self, job, checked=False):
        """Unusually large or long, or too little space: let the user decide. True when waiting for an answer."""
        size, seconds, free = self._size(job, job.formats), job.info.get('duration') or 0, free_space(self.folder)
        limit = float(self.settings.get('ask_above_gb') or 0) * 1e9
        # Merging needs room for the result next to the parts, and so does a second copy.
        single = len(job.formats) == 1 and is_http(job.formats[0]) and not self.settings.get('keep_copy')
        need = size if job.info.get('plain') or single else 2 * size
        full = bool(size and free is not None and need + 100e6 > free)
        large = bool(limit and (size > limit or not size and seconds > 7200))
        if job.agreed or not (full or large):
            return False
        if not checked:
            self._true_sizes(job, job.formats)
            return self._ask(job, True)
        job.question = (f'This is about {human(size)}' if size else 'The site does not say how big this is')
        job.question += f' ({clock(seconds)} long).' if seconds else '.'
        if full:
            job.question += f' It needs about {human(need)} of free space, and there are {human(free)}.'
        job.choices = []
        if not (full and size > free):
            job.choices.append({'do': 'go', 'text': 'Download'})
        if not job.audio and not job.info.get('plain'):
            now = short_side(job.formats[0])
            seen = {tuple(f.get('format_id') for f in job.formats)}
            for q in ('1080', '720', '480'):
                formats = pick(job.info, q, self.site.can_merge, job.avoid)[0]
                self._true_sizes(job, formats)
                ids, smaller = tuple(f.get('format_id') for f in formats), self._size(job, formats)
                if short_side(formats[0]) < now and ids not in seen and not (free is not None and smaller > free):
                    seen.add(ids)
                    job.choices.append({'do': f'q{q}', 'text': f'{short_side(formats[0])}p' + (f', {human(smaller)}' if smaller else '')})
        if not job.choices:
            raise UserError(f'Not enough storage: this needs about {human(need)}, and there are {human(free)}. Free up space and try again.')
        job.state = 'asking'
        return True

    def _download(self, job):
        """Runs until all parts are complete, then hands over to the main thread."""
        job.open_folder()
        fast = all(is_http(f) or f.get('plain') for f in job.formats)
        try:
            if fast and job.tries < 2:
                self._transfer(job)
            else:
                self._segments(job)
        except Exception as e:  # noqa: BLE001 - decides whether another way makes sense
            if job.cancelled.is_set() or isinstance(e, Cancelled) or getattr(e, 'fatal', False):
                raise
            job.tries += 1
            if 'limiting your connection' in str(e) or getattr(e, 'status', 0) == 429:
                job.connections = max(2, job.connections // 4)  # the site wants fewer at a time
            if job.tries == 1:      # the media links may have expired: get new ones, keep the parts
                job.state, job.step, job.since = 'finding', 'Getting fresh links', time.monotonic()
                job.agreed = True
                return self._find(job)
            if job.tries == 2 and fast and not job.info.get('plain') and isinstance(e, HttpError):
                job.streams = []
                return self._download(job)
            raise
        job.view()  # final numbers
        job.parts, job.state, job.step = [d.path for d in job.streams], 'finishing', 'Waiting to be checked'
        self.work.put((job, self._finish))

    def _tracks(self, job, make):
        """One stream per format. Keeps those of an earlier try when they belong to the same formats."""
        key = [f.get('format_id') for f in job.formats]
        if job.streams and getattr(job, 'stream_key', None) == (make, key):
            for i, d in enumerate(job.streams):
                d.connections = min(d.connections, job.connections if i == 0 else max(2, job.connections // 4))
        else:
            busy = max(1, sum(j.state == 'downloading' for j in list(self.jobs.values())))
            many = max(min(4, job.connections), job.connections // busy)
            job.streams = [make(self, job, i, f, many if i == 0 else max(2, many // 4)) for i, f in enumerate(job.formats)]
            job.stream_key = make, key
        return job.streams

    def _run_tracks(self, job, run):
        """Video and sound come down at the same time."""
        errors = []

        def one(d, f):
            try:
                run(d, f)
            except Exception as e:  # noqa: BLE001 - handled below
                errors.append(e)

        threads = [threading.Thread(target=one, args=x, daemon=True) for x in zip(job.streams, job.formats)]
        for t in threads:
            t.start()
        for t in threads:
            t.join()
        if errors:
            raise next((x for x in errors if isinstance(x, Cancelled) or getattr(x, 'fatal', False)), errors[0])

    def _make_download(self, job, i, f, connections):
        ext = re.sub(r'\W', '', f.get('ext') or '') or 'bin'
        d = Download(os.path.join(job.temp, f'part{i}.{ext}'), gate=job.gate, cancelled=job.cancelled, connections=connections)
        d.hint = size_of(f)
        old = job.restored or {}
        if old.get('formats') == [x.get('format_id') for x in job.formats] and i < len(old.get('streams') or []) and old['streams'][i]:
            d.restore(old['streams'][i])
        return d

    def _make_track(self, job, i, f, connections):
        ext = re.sub(r'\W', '', f.get('ext') or '') or 'mp4'
        return Track(os.path.join(job.temp, f'seg{i}.{ext}'), connections, self._size(job, [f]))

    def _transfer(self, job):
        """Plain files, each over many connections."""
        self._tracks(job, App._make_download)

        def run(d, f):
            headers = dict(f.get('http_headers') or {})
            if f.get('_cookie'):
                headers['Cookie'] = f['_cookie']
            d.run(f['url'], headers)
        self._run_tracks(job, run)

    def _segments(self, job):
        """Streams in many small pieces."""
        self._tracks(job, App._make_track)
        self._run_tracks(job, lambda d, f: self.site.fetch(job, f, d))

    def _finish(self, job):
        """Put the parts together, check the result, convert it if Photos could not play it, and only then show it."""
        job.state, job.speed, job.since = 'finishing', 0, time.monotonic()
        first, parts, plain = job.formats[0], job.parts, job.info.get('plain')
        out, seconds = parts[0], job.info.get('duration') or 0
        segmented = isinstance(job.streams[0], Track) if job.streams else False
        if not plain and self.site.can_merge:
            if job.audio:
                copy = re.match(r'mp4a|aac', first.get('acodec') or '', re.I)
                try:
                    out = self._ffmpeg(job, parts, ['-map', '0:a:0', '-c:a', *(['copy'] if copy else ['aac', '-b:a', '192k'])],
                                       'm4a', 'Saving the sound', seconds)
                except UserError:
                    if has_video(first):
                        raise
            else:
                index = mp4_info(out)
                if len(parts) > 1 or segmented or index is None or index['fragmented'] or index['video'] == 'hev1':
                    maps = ['-map', '0:v:0', '-map', '1:a:0'] if len(parts) > 1 else ['-map', '0:v:0', '-map', '0:a:0?']
                    hevc = (index or {}).get('video') in ('hev1', 'hvc1') or re.match(r'hev|hvc|h265|bytevc1', first.get('vcodec') or '', re.I)
                    ext = 'mp4' if video_ok(first) and all(audio_ok(f) for f in job.formats) else 'mkv'
                    # iOS refuses H.265 files with the "hev1" tag
                    out = self._ffmpeg(job, parts, [*maps, '-c', 'copy', *(['-tag:v', 'hvc1'] if hevc and ext == 'mp4' else [])], ext,
                                       'Merging video and sound' if len(parts) > 1 else 'Packing the video', seconds)
        index = self._verify(job, out)
        notes, job.offer = [], None
        if not plain and not job.audio and (index is None or index['video'] not in PHOTOS_VIDEO or index['audio'] not in (None, *PHOTOS_AUDIO)):
            length = (index or {}).get('duration') or seconds
            if not self.site.can_merge:
                notes.append('Photos cannot play this format. Open it with VLC.')
            elif length > CONVERT_LIMIT:
                notes.append(f'Photos cannot play this format, and converting {clock(length)} takes long. VLC plays it as it is.')
                job.offer = 'convert'
            else:
                job.step, job.percent = 'Waiting to be converted', None
                self.long_work.put((job, lambda job: self._finish_converted(job, out, index, length)))
                return
        self._complete(job, out, index, notes)

    def _finish_converted(self, job, out, index, length):
        notes = []
        try:
            out, index = self._convert(job, out, index, length)
            notes.append('Converted so that Photos can play it')
        except UserError as e:
            if job.cancelled.is_set():
                raise Cancelled() from e
            notes.append(f'{e} The original was kept: VLC plays it, Photos does not.')
            try:
                pick(job.info, 'best' if job.quality == 'choose' else job.quality, self.site.can_merge,
                     job.avoid | {f.get('format_id') for f in job.formats})
                job.offer = 'other'
            except (UserError, ValueError):
                pass
        self._complete(job, out, index, notes)

    def _complete(self, job, out, index, notes):
        seconds = job.info.get('duration') or 0
        length = (index or {}).get('duration') or 0
        if length and seconds - length > max(5, seconds * 0.05):
            notes.append(f'Only {clock(length)} of {clock(seconds)}: the site gives visitors just a part of this video.')
        self._save(job, out, notes)

    def _save(self, job, out, notes):
        if job.cancelled.is_set():
            raise Cancelled()
        job.step, job.percent = 'Saving', None
        job.path = self._deliver(job, out)
        job.close_folder()
        job.done = job.total = os.path.getsize(job.path)
        if job.path.endswith(('.mp4', '.mov', '.m4v')) and not any('Photos does not' in n or 'Photos cannot' in n for n in notes):
            move = not self.settings.get('keep_copy')
            job.photos = self.phone.save_video(job.path, move, job)
            if job.photos == 'saved':
                notes.insert(0, 'Saved to Photos')
                if move:  # only now, after iOS has confirmed it
                    if os.path.exists(job.path):
                        os.remove(job.path)
                    job.path = None
            elif job.photos == 'denied':
                notes.insert(0, 'Kept in Files. To save to Photos, allow it in Settings › Apps › a-Shell › Photos')
            elif job.photos:
                notes.insert(0, f'Photos did not take it ({job.photos[8:][:100]}). The video is safe in Files › a-Shell › TurboGrab')
        elif in_ashell() and job.info.get('plain'):
            notes.insert(0, 'Saved in Files › a-Shell › TurboGrab')
        job.note = ' · '.join(n for n in [*notes, job.note] if n) or None
        job.state, job.step = 'ready', ''

    def _verify(self, job, path):
        """Never call a file finished before looking at it. Returns its index, None for other kinds of files."""
        job.step, job.percent = 'Checking the file', None

        def damaged(why):
            job.streams = []  # the parts are of no use: a new try starts from zero
            job.close_folder()
            return UserError(f'The finished file did not pass the check: {why}. Tap Try again to download it once more.', False)

        size = os.path.getsize(path) if os.path.exists(path) else 0
        if not size:
            raise damaged('it is empty')
        with open(path, 'rb') as f:
            head = f.read(64)
        ext = os.path.splitext(path)[1].lower()
        index = mp4_info(path) if ext in ('.mp4', '.mov', '.m4v', '.m4a') else None
        if job.info.get('plain'):
            wanted = job.streams[0].size if job.streams else 0
            if wanted and size != wanted:
                raise damaged(f'it has {size} instead of {wanted} bytes')
            kind = ext[1:]
            if kind in SIGNS and not (SIGNS[kind] in head if kind == 'pdf' else head.startswith(SIGNS[kind])):
                if re.match(rb'\s*<(!doctype|html)', head, re.I):
                    raise damaged('the site sent a web page instead of the file')
                job.note = f'This does not look like a {kind.upper()} file. It may not open'
            elif SIGNS.get(kind) == b'PK' and not zipfile.is_zipfile(path):
                job.note = f'This {kind.upper()} file seems to be incomplete on the site itself. It may not open'
            return index
        if ext in ('.mp4', '.mov', '.m4v', '.m4a'):
            if index is None:
                raise damaged('it is not a video')
            if not index['whole']:
                raise damaged('a part of it is missing')
            if not job.audio and not index['video']:
                raise damaged('it has no picture')
            if (job.audio or len(job.formats) > 1) and not index['audio']:
                raise damaged('it has no sound')
        elif ext in ('.webm', '.mkv') and not head.startswith(b'\x1a\x45\xdf\xa3') or re.match(rb'\s*<(!doctype|html)', head, re.I):
            raise damaged('it is not a video')
        return index

    def _convert(self, job, path, index, seconds):
        """To H.264 and AAC. Uses the iPhone's video chip, copies what is fine already."""
        size, free = os.path.getsize(path), free_space(self.folder)
        if free is not None and free < size + 100e6:
            raise UserError('Conversion failed: not enough free space.')
        index = index or {}
        w = index.get('width') or job.formats[0].get('width') or 1280
        h = index.get('height') or job.formats[0].get('height') or 720
        rate = max(1_000_000, int(w * h * 4.5), int(size * 8 / seconds) if seconds else 0)  # not below the original
        sound = ['-c:a', 'copy'] if index.get('audio') in PHOTOS_AUDIO else ['-c:a', 'aac', '-b:a', '192k']
        if index.get('video') in PHOTOS_VIDEO:
            ways = [['-c:v', 'copy']]
        else:
            ways = [['-c:v', enc, '-b:v', str(rate), '-pix_fmt', 'yuv420p'] for enc in ('h264_videotoolbox', 'libx264')]
        problem = None
        for video in ways:
            try:
                out = self._ffmpeg(job, [path], ['-map', '0:v:0', '-map', '0:a:0?', *video, *sound], 'mp4', 'Converting for Photos', seconds, 'converted')
                new = mp4_info(out)
                if not new or not new['whole'] or new['video'] not in PHOTOS_VIDEO or bool(index.get('audio')) and not new['audio'] \
                        or seconds and new['duration'] < seconds * 0.95 - 2:
                    raise UserError('the result is not complete')
                return out, new
            except UserError as e:
                if job.cancelled.is_set():
                    raise Cancelled() from e
                problem = problem or e
        raise UserError(f'Conversion failed ({str(problem)[:120]}).')

    def _convert_later(self, job):
        """The user asked to convert a long video that was already saved."""
        old, note = job.path, job.note
        job.open_folder()
        try:
            index = mp4_info(old) if old.endswith('.mp4') else None
            out, _ = self._convert(job, old, index, (index or {}).get('duration') or job.info.get('duration') or 0)
        except UserError as e:
            job.close_folder()
            job.state, job.step, job.percent, job.note = 'ready', '', None, f'{e} The original was kept. {note or ""}'
            return
        job.note = None
        self._save(job, out, ['Converted so that Photos can play it. The original stays in Files'])

    def _deliver(self, job, src):
        """The file appears under its final name only now, complete."""
        ext = os.path.splitext(src)[1]
        base = os.path.join(self.folder, clean_name(job.title))
        with self.lock:
            dest, n = base + ext, 2
            while os.path.exists(dest):
                dest, n = f'{base} {n}{ext}', n + 1
            os.replace(src, dest)
        return dest

    @staticmethod
    def _ffmpeg(job, parts, args, ext, label, seconds, name='final'):
        out, log = os.path.join(job.temp, f'{name}.{ext}'), os.path.join(job.temp, 'progress.txt')
        job.step, job.percent = label, None
        cmd = ['ffmpeg', '-nostdin', '-v', 'error', '-y', '-stats_period', '0.5', '-progress', log]
        for p in parts:
            cmd += ['-i', p]
        fast = ['-movflags', '+faststart'] if ext != 'mkv' else []
        over = threading.Event()

        def follow():  # ffmpeg writes down how far it is
            while not over.wait(0.4):
                try:
                    with open(log) as f:
                        at = re.findall(r'out_time_(?:us|ms)=(\d+)', f.read()[-600:])
                    if at and seconds:
                        job.percent = min(99, int(int(at[-1]) / 10000 / seconds))
                except (OSError, ValueError):
                    pass

        open(log, 'w').close()
        threading.Thread(target=follow, daemon=True).start()
        try:
            if in_ashell():  # its commands are not real processes, so they can only be waited for
                r = subprocess.run([*cmd, *args, *fast, out], stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
                code, text = r.returncode, r.stdout
            else:
                p = subprocess.Popen([*cmd, *args, *fast, out], stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)

                def stop():
                    while not over.is_set():
                        if job.cancelled.wait(0.2):
                            return p.kill()
                threading.Thread(target=stop, daemon=True).start()
                text, _ = p.communicate()
                code = p.returncode
        finally:
            over.set()
            job.percent = None
        if job.cancelled.is_set():
            raise Cancelled()
        if code or not os.path.exists(out) or not os.path.getsize(out):
            last = text.decode(errors='replace').strip().split('\n')[-1]
            if 'No space left' in last:
                raise UserError(explain(last))
            raise UserError(f'{label} did not work: {last[:160]}')
        return out

    @staticmethod
    def share(job):
        """In a-Shell "open" shows the share sheet, which has Save Video."""
        if in_ashell():
            os.system('open ' + shlex.quote(job.path))


# ------------------------------------------------------------- iPhone features

class Phone:
    """Calls iOS directly: a-Shell runs Python inside its own process."""

    def __init__(self):
        self.objc, self.kept = None, []
        if not in_ashell():
            return
        try:
            objc = ctypes.CDLL('/usr/lib/libobjc.A.dylib')
            self.uikit = ctypes.CDLL('/System/Library/Frameworks/UIKit.framework/UIKit')
            ctypes.CDLL('/System/Library/Frameworks/Photos.framework/Photos')
            self.system = ctypes.CDLL('/usr/lib/libSystem.B.dylib')
            objc.objc_getClass.restype = objc.sel_registerName.restype = ctypes.c_void_p
            objc.objc_getClass.argtypes = objc.sel_registerName.argtypes = [ctypes.c_char_p]
            self.address = ctypes.cast(objc.objc_msgSend, ctypes.c_void_p).value
            self.objc = objc
        except (OSError, AttributeError):
            pass

    def _send(self, obj, name, *args, kinds=(), result=ctypes.c_void_p):
        if isinstance(obj, str):
            obj = self.objc.objc_getClass(obj.encode())
        if not obj:
            raise OSError('missing class')
        call = ctypes.CFUNCTYPE(result, ctypes.c_void_p, ctypes.c_void_p, *kinds)(self.address)
        return call(obj, self.objc.sel_registerName(name.encode()), *args)

    def _string(self, text):
        return self._send('NSString', 'stringWithUTF8String:', text.encode(), kinds=[ctypes.c_char_p])

    def _block(self, function, *kinds):
        """A piece of code that iOS calls back. Kept for good, because iOS may hold on to it."""
        class Description(ctypes.Structure):
            _fields_ = [('reserved', ctypes.c_ulong), ('size', ctypes.c_ulong)]

        class Block(ctypes.Structure):
            _fields_ = [('isa', ctypes.c_void_p), ('flags', ctypes.c_int), ('reserved', ctypes.c_int),
                        ('invoke', ctypes.c_void_p), ('description', ctypes.POINTER(Description))]

        call = ctypes.CFUNCTYPE(None, ctypes.c_void_p, *kinds)(lambda _, *args: function(*args))
        about = Description(0, ctypes.sizeof(Block))
        kind = ctypes.addressof(ctypes.c_void_p.in_dll(self.system, '_NSConcreteGlobalBlock'))
        block = Block(kind, 1 << 28, 0, ctypes.cast(call, ctypes.c_void_p), ctypes.pointer(about))
        self.kept.append((call, about, block))
        return ctypes.byref(block)

    def _may_add_photos(self, job):
        """True or False. Asks the user the first time and waits for the answer."""
        def status():
            return self._send('PHPhotoLibrary', 'authorizationStatusForAccessLevel:', 1, kinds=[ctypes.c_long], result=ctypes.c_long)
        if status() == 0:
            if job:
                job.step = 'Waiting for you to allow Photos'
            answered = threading.Event()
            self._send('PHPhotoLibrary', 'requestAuthorizationForAccessLevel:handler:', 1, self._block(lambda _: answered.set(), ctypes.c_long),
                       kinds=[ctypes.c_long, ctypes.c_void_p], result=None)
            answered.wait(120)
        return status() in (3, 4)

    def save_video(self, path, move=False, job=None):
        """Adds a video to Photos and waits until iOS confirms it. With move, iOS takes the file instead of copying it.

        Returns "saved", "denied", "failed: reason", or None when it is not possible here.
        """
        if not self.objc:
            return None
        try:
            # iOS ends an app that asks for Photos without this text in it, so look first.
            bundle = self._send('NSBundle', 'mainBundle')
            if not self._send(bundle, 'objectForInfoDictionaryKey:', self._string('NSPhotoLibraryAddUsageDescription'), kinds=[ctypes.c_void_p]):
                return None
            can = self.uikit.UIVideoAtPathIsCompatibleWithSavedPhotosAlbum
            can.restype, can.argtypes = ctypes.c_bool, [ctypes.c_void_p]
            if not can(self._string(path)):
                return None
            if not self._may_add_photos(job):
                return 'denied'
            if job:
                job.step = 'Saving to Photos'
            url = self._send('NSURL', 'fileURLWithPath:', self._string(path), kinds=[ctypes.c_void_p])
            library = self._send('PHPhotoLibrary', 'sharedPhotoLibrary')
            problems = []

            def add():
                try:
                    options = self._send('PHAssetResourceCreationOptions', 'new')
                    self._send(options, 'setShouldMoveFile:', move, kinds=[ctypes.c_bool], result=None)
                    request = self._send('PHAssetCreationRequest', 'creationRequestForAsset')
                    self._send(request, 'addResourceWithType:fileURL:options:', 2, url, options,  # 2 = video
                               kinds=[ctypes.c_long, ctypes.c_void_p, ctypes.c_void_p], result=None)
                except Exception as e:  # noqa: BLE001 - must not travel into iOS
                    problems.append(str(e))
            error = ctypes.c_void_p()
            done = self._send(library, 'performChangesAndWait:error:', self._block(add), ctypes.byref(error),
                              kinds=[ctypes.c_void_p, ctypes.POINTER(ctypes.c_void_p)], result=ctypes.c_bool)
            if done and not problems:
                return 'saved'
            reason = problems[0] if problems else 'no reason given'
            if error.value:
                text = self._send(self._send(error.value, 'localizedDescription'), 'UTF8String', result=ctypes.c_char_p)
                reason = (text or b'').decode(errors='replace') or reason
            return f'failed: {reason}'
        except (OSError, AttributeError, ValueError) as e:
            return f'failed: {e}'

    def stay_awake(self, seconds):
        """Keeps a-Shell running for a moment while another app is in front."""
        if not self.objc:
            return
        try:
            app = self._send('UIApplication', 'sharedApplication')
            task = self._send(app, 'beginBackgroundTaskWithExpirationHandler:', None, kinds=[ctypes.c_void_p], result=ctypes.c_ulong)
        except (OSError, AttributeError):
            return

        def end():  # iOS ends an app that never gives the time back
            self._send(app, 'endBackgroundTask:', task, kinds=[ctypes.c_ulong], result=None)
        if task:
            t = threading.Timer(seconds, end)
            t.daemon = True
            t.start()


# Colour in the symbol, dark behind it: the Dark Home Screen style removes plain backgrounds.
ICON = base64.b64decode('''
iVBORw0KGgoAAAANSUhEUgAAALQAAAC0CAIAAACyr5FlAAAQAElEQVR4AdT8Cdz961XWB1/X/T9jTshACEk4AZIAAoGEQJUpjCEkhAAhCTMySYtVtKAIUtq3
c639vLXWUi32raVFVCxY/VRf20peBgcERURUIBODARIyn5yc+Txrvd9r3b/9DP9zYggkEHeeZ+1rX/e1rrXudf/2b+/nf9D1AR/5Sbc//ZP3z7+p+KOeTf9P
/qhnf8DTP+n2j3r27R/1yU/+6MEf/ezbP/rZwR/1ybc/Y/AzPuUDgj8l/OAnP+NTWCLCEx8W344Gn2ckNxrwRwdjcvtHjT91qUXdj3p2ZvhRz759Rho8gJf/
JuJlW92ah23pEn4v5+nW8qL/0nILvMSz+R1M/+BoFvsyeGu6zvWtDo/m2uq+hDd/6Fun3FYFu6dua6m3hmc04yP8DVI08MrDpk+0J/xvAp+JZLedvpmOmO45
Zrfn+L2Hn65sOi9tvMCclujf4eeM1c55l7fGqxperfbWc1iDh3dyr23N4DU41xx6J2vrPbW257UTxucyv8Jra+DVGx+R67T734A5S8vsudvTMZgBEzOp90Je
7Uy8fG1Oi5Oj8+U5XSWufa7DrIlOXLy/UV6LZsGPT6nB3UWsU8R/4+6sboxy+DDwXvExPnjij9s6r1vhwzDI01V1Wj2usGRl3N4T3jFEw5BGTJX3Ap5rnAta
uZLTjXh0D7OjDqx0f+B0rwPrt4Xn/Fpi7sRgnqbbYOkidubL4uLq6Qu+mm45P8FXzxlPFtic7ihrYl/wXAHCGQ0x/LVcZ+iDc95ZPcemn8nlXA/9aCjc27n3
tTJZpDn9JKuRvJfOnw9jLlZ5zlhEXcL0DdPiQbjQ9CWNLuF3O8/ELZtTocwxTU5R8CEOvpQb4PA+xzuLc4L3Ovimw3FbOGxM7rpwRn9ows9krtN7aknx7MHN
C5cv4c1LsuduYe49LJ87n/OkaibsicHSBe5L+HeC5+Lo6SaRDt+LsNPLYr7dCyiimfV6OD7vb3jnrlB8RnD2Qs+7P0yyFldSG7fwJ4ze4AoPjuaEw48e/hyf
cukhnvBhxNxgpq75bjaY6gfu9OOt6ezFW9NdIHCqdxsbJfZ7DebiEPvkEk1kB7yaydJqmN9+TEXnrTfV5z3HdwWYOQnef+VmmnkvDr9x3sc6+AMvdD240OAG
vojXHGw3/9tKMA7n+Dr+XB9NuoqnC086sfkbpoPJssMsYnlweibrApdOmOpgOkGT+N4w/0s9LDWXQQjLv+N4efqx6WmtYDtdDd9AOgR3yz74vM8ChX7zLUbN
d6lGBLP1Go3526Elz+dI/qYIxtOX+RO+4NdJL2l8xrM1PqkLvfHkTmtHD7aljZEDg/m4ss0LfKgiYG9egsdYU0a/w+eSO8fujynTzO8MZjrUXrzbGMzMBdyl
mbiDw3PSG/vE0/PDY3El7RPlIMAz5WXeneh5gc/OVYtjOcfvgO/L/ODCZ/rZ/lOLu0tTiyoazQWu7uxF4R+CaYcecu+hE+yI9CMeLTEMcjWa33a8mNfRgaeF
3QGRsRHp7D3NLwr0aZpU3bhgGAmRaRK5A/MXbDW8TriZYz5lrvG9ATz82jjXGVlF//hT4RrnNxoRD4w/DpnAMp7nmO8BwZO7V8dn5nP4OHXXUQvN9IZzznjq
VhyUvZALE0309E8357zCjyca+iF2H7m/w+didjAteKImbnw5vgd589nRvKG6M69MKnfm9o7LreLey+rlyCrvMJhLMRdyePFNMJ7HKp9NzN97dcesRtmcJTfO
1JIqjAZzNnQFJrfLiXgmV+c+V6sYfb5pxnmNJtUPB3J5B1Y+fUbDXvAkojmPOHSX9q5xI/eIU1eJl09k4/fguUzF+WzOO6Wp1MxLav4HE+xLGPZc827imYXa
+YyYGJx+wgzOe87O9zvPv1cS3Uy2MkfOs7XCyyvve4Mrm1LDkEVM/46n7AMLzegXPBh19Nn7aPAfPPyhQc940KM8+TAfVnll6sIf+st1C42px+7QlFGq8Yf3
BZ9V+me1u7x78K616Hn41m/nuXD6oqL3hd6e2jZvRV3C7xmeKm4qz85ndiv3Z1phsl7z96dzTazwIrZ55x0assK00J9w2zj25oMVfasGtxefI0pEBRZ6tU48
ucHsHd67hxzrwTvK3XPu/+MTPZ7Rty/X3Xh4bXylz/OeK/1r59b8rTt12WP0RefXLvdDrff8uVxcA72vgVyhZuc9r4nvaczZpIqZ+JxlZ16dORZxzuP4d0wz
qc2XL3BvzEmj9+723BNnMJM102w0DQPmFOA3psr1uDya6afO++n9Pr5On+sjPTRuh4/Yy9QaH3g0QjOne42rLXy6BbPqufpXdkfdUlO35vrA83zvwSu7WMan
xr9zZuPA6m8D5kM3HYg7SedOQtXfPH6nDud3S5RmOiUvpuPgNrjPY1Zh6OcU6ZMpz9XM/TzTh2kNlsNfRPUF7sGXmNoMcXG3HwewD5zVy/zGPvyzuvGCqVMV
c32kk/Gh5xOPJjuCOXaRLJjoD2bcwDhPLC/23oPTOXzcdv/E356TmipcHM3VwB3FzrX4nsN8I5OYZqoMzv7pAcxkmQXxArsX/81TrenKzDQ43YJ1BV/yZOaO
Bh+l1or/tVS0E4e/qCsNVmoFr0WkLnFXOTCe7lPu+FyL0pd4gfEZBzmacaC3UR79Hzw7FdeE28s9fbaaWkTDg0dvRw+ffsCnHuTxdFbfc+dlWlEeTeDqJtIH
8d2P594gZz8+4ZnFfpd48Nw/vXHuCkauJot+zO2VFVabibNw8KymZ8cneDTzbovGJz7+azQLBdcEd/tx8OC84x3NZf2/DtOD+MYg5zNCTi0id0Hi7gc30bOm
ilJlePZ4YHvv8aibPVpkwe/+Bx/+YJzDx5PqyeWk4skv/edFE/AhwhF/i3jRDi60PDHhxGyceleZd503my4CPj4mkuYHh6cGZ58NZpUhzM7NxJX5ZhkHsaB9
ZTTQksjanlJ8DnxptRt+lIezouH66DmhUfbE8NE8HL/1vF2piEZ66sfe9jl/+Alf/l994LNe8Gj78B8H8bDpduqenBWJFD6UeCCZwgnjLxjJ+G9JYuYAI4VX
X/SmzvVBRfFofrOvPPW8mHB1dagJv3F+6Urf8T8xG9NyX2XeFR5zrvTEfPpy0k02s5A4V7C5f3aDpTASUWwUXt0il1eJ53ixCp930vgMlvBRfMJf472Iz46p
a94ChkFBhEe5efBmxL9iXfRzxQHNJb31/G98/6/7zg/+pC993Id/6qNe9B88+Q//wIc96SNuJffUiQbH/8SYTYjGedqfO9mRfCXSIlWihMfBEEaDT/nKTulH
wud8PsZXpzP6rZ2XdNmH2nTCQbRyzbaYPVUvx980r/bkOg336f8uK7Vs7vBl557pxTfBkpVzXfAt5x3D/ptOwNwV1jDBjb67DO5z/6zC1zm/4oOG+/zwUVaM
4ZM7fD5ZbB04boOv0Q/6wXvVo5w+P+Nr3u+Tv/xxLJcQwPtRT7z5q/7s0x71/jfSv7074fyauj2e53z2pc1XcLdW9LLQsN+C8Z4JfVIE/+jrfF9menVRpUtT
8cqpPZQRWdk8/VxRvjM+Vy855urrntDvHqz27By36l4Hzp6Dlb9gN0/ja/aD/jrsEz8dMsdCs/HODV6ZYDzp3yd/Kp4wE8B/9MDUJQs9L+A5leDRPwxOnzSV
/nl62sfe9hlf/3jGfIZU/J0lcEnXblnPeOFj8cGZnqcW3XYwDuvAJE3/BR/lylGfMO1c6m36Kf6+Hc067SVZg8cn/mHW+MQAJk9OeDdg/g2Oi4+Nc0mx1XcH
plVrJoWbe3AxRbul+TteFicqNPBysFfOVZObO3x3sIQm0OTmhA6M57XojX40+BjNJb7A8ZQcf3zQBFv41xg1i4dm9n49bvSNZmo94jE3vOQ/vr3HreW5Po5Y
7fd5/5vwtN1Oz4WC3g7c4RV+yrpPWFZbXlw9ErmElX2Bueam5z7huaOMZvGJ0+eenF00TS4VeeLKeDdhrjrcxQNb48sTUfpNYvoj1+yQJ2682cOeFHfvNbzR
eL9LFKxzbIrblyZlfBoRk2KCiTDiZgwPPadu9KnSw3eH7411lV9uJ/dcYzpp9GrJmfgJH7zDxx/eL/mPbn/k426spig/aqeHI8r33VO22xf+FcyJJpfO10Lf
MjMRShieWoSZP7mx9DCJ6M/7ZG4bkwWuEYHjM3gCcxCPYE6QJ6Jk4m8W5zsH+TRIzD1KPNgjRCJP7ypP9/gQ6YrYNWevRN5bYdyzq8T4M5cerGi6y5QEL3Zb
6A+f3qtEJk50u5lgRe99x67t4/biJMr29ue6tDFNlUOj4GTBW+h750qmn1kVPHj4Z3/5+z71dz/yjJLc8xL5XhJRxSKfL2949b30Se74C5rOwcTg9JOe6SdM
g6lEZI/pBJ7cnr2I/n21/+HjMzwO6InoidQlgnGAN6/pWTz6Ag/TE1n/DfKLEZAjm9rKMLnMLuF3iWcmfGtL5Pw4G6bWWoMXn1/t4Pb8Ow+4uzQ8mmBvfeYF
z4lqZor+Al8zR+MTT8/gZs/js7G8a43PtbX1KK/wo8d/eCeuU+R5Y/YOvubbn37Lc37/EytD5czEBioJYJbnKpF/9V/epfH05J5Hrg/6R+6997X4b/3UHZ47
UIN7zyFm03P6L+PTrK7WgccnOLn4iOnRQ8PX4D70rd/iOeLD3tVLLby44sQjOMbAd5kXw0+uTZTX3JPMNapjn6l3gePPv11OH2D09GDvXCJ7nlxOtwt6NHt2
RF32VOZY2YWkxY5axgFMHL437vCSF3yTNZ7R2zA6eG988Lfcdu2l/8kHnq4G0VawOVdjV+JYfM9d9ZZffYD+49+plXPy9En/amFJSJ8YWJLP5zO8sseD12km
Gr1MsjR6cBaHt8M7PPPZWOpCQ8GJLR4Ew/NE1LvEL/GYxDgGz4sJJwYW36EmPAyPZGYhmuzsn+l4mPNIFlizClZOSDKNJzbU6GGaKg/nMxIWkIiG7I3jYAfP
Qie24o/qnMeUimPB4qFJxQazeB6RDD74L/wPb3/k429kS8c1MY2e7UgT4irRa3/uHvZF1ikC049NJJU4jBJPkwlPXdODxAJ4IqcbXzBu9jnmCgi2cSOXRSRc
f/DEC4fdf5YVPSEMT80vzDxNeKc8d62TkKLn8ncRmx02HWcrXvtexxurvHhjdVZxhic6Gk6OGbE5ub2cUSu8F4ro2YQXcw/O58K1YCRRDq9zHzKuYEZw8hwe
n6aLC4znhcb20YPhr8ef8MWPe9rHv0+LHbGcTxCOrmhOa18fuWLk1/7cXXI8dQ1ZCU+6AhM3f+o5ewkuMzE1vRXRFnnLvTFx8OFzFaOHj3JlJj75tApMa84M
Tz28i+eoq/q8m3BU6HZQn+O8+o3wzhXm+NLf/jRRKZjrd+3us1wba7DXVGO1UTpTAzOXI7LFXmb/rG4s+rEHL7daYLU9PnyaBCs8d1qdeHrjqkVvmN2bueKz
zAAAEABJREFU0RjN8BXl7t/Tw4Hhn/ihj/jMb3gCabkOnL9aK/+24U5MGlcGzVX7dT9/D56iHzw9/WxMXbWGYS8X/RsTjLltMxMUwbxbEFJXu2dsWNk+mS0+
6JnJaQ4KRu/oacT0MBg3cOHD/GODj7BoMBqdMP2c44flmZck7ks9kbwLPMw74Vc6ayfKXsWozHwFz/cm+iPavPNa8IREnlIX/UzkQj+MPHp5kXvu05LmRFnu
JpDF/ulWKPGZmLpgO7yN5uhtfJggjOw4m5NrrZXezvVU3PiWR1578X/6ZO4ExdiMhgFzpSbmWhGMOz6iwGt/9q5Fbyr5tC+lxaPPPKWuTFfR4GmnB/RF+4Od
1Yf0n1yyZOPcaCHkyU0P0U/PrMqmq7KD2W93afBkHbkWbgd+p3wu6G42yEX2rsc92bX/HqGzXsHEdLDW9dGLKuXhvS6yNkbPPtdirg/j4FNWuj1w/E/8gfNO
Wjg3PG6Jiht4rd2hOe4L3BerOMN3i/jCb/2ARz+Bf9eiGbJy7JU32lwfOQP1jlpvfe199915hr/X5R42FrXOefw3xr9VazGNVIdfiyrB2+dyZDVZyo7O8brI
jQ/6NQ4oweexuzxK58bR72rkKntojt6ByxWebqi9UltrZRZEzmYt5f6x2K2ceGlXvbHWOvQ9Z7Mj04fP3jL33v+O6SjjgyaYq53P8is+5XWasjLfbuHTwQeP
J0xJ8++z6OktSngvh1+Lzr24CJr4sV/w2A/7lEcXbzKvs1wTrKrF+5VIrjodIk7ur/OZcuxCVJk+j7rBNu/TE59de50ie1m4pSKdoJlIrsDkrgVuegZ7Tvcy
9pGLg1YwV0mcV7I2Ds+/M+3cS/HKOf5reD7G4kifzHRim3GwIUYTilVp8BXemZQSm5tPoTddls3VJifCZ28by/g0+tknSixxaJsoJ6JHI5s7cHiKBzc4PjtX
8Unuhc869PRg49ZrbR9OjtzpZ3G6l/zx3JrE4XPcnGL0j/+QW57z7z4Jt1L6bK4JBkLkcguDDH5ieL5w3OUFE5+Sdp/pRAoeZ05d6XwmIIWnhzDQdEjd3fP0
z3UgoSHLxjn4Yr9GefiwCs/8iZ69T4y+uGf4lKuGaoKSe+Ucw0iJ/VCeiwM2vPIIZgi8ZuOWiaF1lTdZXAesMJGZ+yjnc65lt1l13ouOg6MPj1s0qgWt5LZQ
qgfXxm70rdJovPbZ8yI8DrbZS64A4WCY8WT13Ke93GI1ufhsXELj5n8efprAf/Nsxl433OwX/8cfpBtMu4W1Mt9gLOySsSilOa6eVv5mef3P380iPeCzdm/G
v2wjh59Vi+qLuWEmeGrBIwkffXiYtTJPO3owTKD6MiaXLOVBO4ceJdVbUxd9PAsG5dLU3Xpq08kJsxoYxp3Iq7a8edIEC7dfb3w5PhxfcryITITua3oqNRi9
Z3VH5X0QPbzMfJlCIqujjw+Yilfimv7mjMli9XK0tXMvIvdSU90o7UsRHz+EH2b60egT5cQXfMsHvM8TbqTFmuVcAT6uj/09dCLnoTLvcp2d6Q2vvCsVx/Oi
H3ucL3aqYYhjnFpgNJq6OMD7hBt7a7u1Gh6skwMMGD0RzOrEo+LG0YvqpfERIjWnzOp1MT75vX4VLvc01JM4d29eRPavxVRqynGP4jpFGVzdFoxENwx1NGI/
HSn+Do5+48p97zw3e4Af/YG3XhaP3AlGjwa+uoktwR+4ZXOKPMWTF/BE9ETuuhofcbU1Gl/iZ8GZ7DNf8L6/69Mf08cnSM6+5wooM2VRcq4M78gWYd746nvq
TLtW04+D6WRw+rHpp+mTHsCSbKbUPCnhAtNbfI4Z7ly6QjhYHFYwPqLlpvjODS9HQ+x4qqqoQgYRvaNncfSwzW+6mqcJpPH8EH7ZaV/kS/Y7w5a5N+LFlNGv
XFvsXNKC4fyWB/NGZsjAflg9beQ+2axe1gdf0Xv7zIxOta7m9lUfHE6e17gp7h7oefY1vZ3709wFth7/1Fs/8w88qbWvg3xeYMR1UDB8FO2YMxDHkisjjF7/
8rvxWSt9evwXc0By4GM+LXq4gjkcRRl+Y0nxuZJbtjfPO94Ukbx4ah255/tiDsG+qJvc87oiKbnRKJay3zlOxwi5vsQl2P3OcK4+c065NtlUg6tLVvXGLaEp
0T0jNDh8d00z7cU7ssAXesdH61Ing01uJhX+wNfI5WjOa1GXs2xfi0bR66E+B39oNFPmO0EPf+TeeMu1z/8PP+jaTYuWMSVShisDES+JB57kvVqMy379z799
+4j9NkKu4/bCB3zeJ2bnfGUv3Y6+Dpy/vyo+3Ro+WO34FPh8VqZoh++Of+I67R1mUfeyvpyzaHxQes+ZKaEcH5zh9Y7xXGndHgWRgyKSQ7wej+/UKDv3seWc
/XlEv6YDVsHE+IT5DepJipInm8kGb4fqWkctcUBgNERWiWDPqmmavTBfte3wB872fGjmnMCjwQH+OX/wiY+5/eb81Wr2xYd9IuMv8sT1h5S5nyLM6V7yxpfn
2ygOqUVBJOaJ78J7Mpn8ooc+Z3AePEq+GdhRHnEl98AOXrN6HtGv0Nnd7vyoy66jP59SPJepBYMk+toa6rIpcFrrGVgioodi3kOo1FLWlEcwHQRe4p2Zrn13
ElhTu2mJCfI+oG9FQ0gWT22tzAV40quv6jW1sooIHL104MMtq/CpYpdZNJgn9F7gFt3CryjlRPQtHXgYEy3u2/BGr/Q/2L/r0x/9kc9937k3HJ8m+Ldwpj3m
e4o+YVEi+L67647X3sscWkot25d6AOMjI9Zg9h5PemNWjonAXOvRePrp3tgL/xM2F+vlXCS0NHpJDo6e513Lo9d5LdmszRXZkqafMOIBYa4V0MRR5sXm+WAm
U1cU6Fgk6jI//cF7qno6ODDXqWyqRoOEF9mmePc3mBkxQSIaIjir0bNIVsowo6z2JQz0rrX96XN2GF68ddE/xCdu8LxLsD48JfCum1M5ecIw00c/+ebP/uYn
F9LL30NFXawmomd1Rzl3l4nl9es/+/bUkmT6kYnpn8S2icJ/CPo/mOwdrc1VzpVx6pNc0xtP1+nt8UmcvTcSlFwZzJ+6p9Vua/COh57bwbmeLJLVSaIf8QhW
mAsMNYwncivAF5dEnsKmEothcu9Kai+qdrM35Q6fUz9nar5PiCx6mqjRkBu9koVmZXYbN3vWKNFsvCaXCE+EP8XUQtM9++zJVTAaePTEwaJpJt6pnn0MTsXN
Tw/moHHmJJZ17UZ9/n/wQeumhSnXChWOyKUn3ruIiar9NwsMRrr4a+WNr7irMxPxWGbiTSfpZ5FYB77MG7dojh6SO306uThgT8QzuUKprvEJJresQ1nJRc6n
RpgLPWcxGhg0zsyjqZo5TFajmQVj0E3UxJ54GXPEvGQsO6aS4njODM83HYUpfBddNu+JwmtF79kbFzPuysXWQt/EUfo43dHn25OjKU2uglHyiU4c/boS8fSa
KqPcWMMk0tU5brqKD5qphY9OeNfdPpwcysRP//23P+YDb2lFmciwwEQP430d4KkS77zjp0+rb3j5XfFX3Kj40H60UveCH+XsKLwXVY5cr5nSolZr7ZmnW62J
PvSd+W/lzr2k9yhH76uR3rzE9aHDH2VdPWUYBjB1fRGXWuiIduhL+OD5nFbHCw04MLUplI4P/VqqZiejiY8XUdG3vKA1uLSYPcymtoaYGSFa4+yJo49nd/RE
jacXueElrYPBAZx+TC78/G1ihCes4b2iEbj1oc9+zNOf/1i8Kx0xZeoz8SOWB/v4HClxMcGcoqN/08vvbPzH09PJdf2IprPf9tqt0PLeSwuie/YIM8LDZ7o5
9CYBZ64JOXt0NHJyNbk4n+v7pJmTHk30NXRHry4ffbIsYZ8knHmKjw2+4Ok9rAjsJE/8qi9hrjtNjjOvNum9Y9m8EKvRB1ODCRJxgOaCiaYhnI7ty/qURLT9
R8MbFGeU0BxSME8mVwdm4VQrdZPLSQcmd69G39H3Rd3UDX/yefQTb37ONz2ZiRVd8G2DaO4TJu2s5w7BrV/sRXiMBnLwib/ztffff/dZPJuk3TP6FmMnx4Od
ursrIvmCGD3YJutqblYFn33NyfGC/cLsgW7c8Ycgl4iEWsUTnsStATtu12tYRTP+LItHmDzxi1vP0wSu3WyW0WD2DmJqiBpMp8y8DtypocTmXCbX7FZRdiJs
X+ib7gVP1nm8qsf/pF/BSvOt5cZp/Df28E6tmthEvkMQWwcWq27eJTBC7+2zu+1rN64XfMcH3XjrtYotk6UA0SRzZRCHP/332LGoHdGb3oTRG1/xdipSV2FS
CwzTgkCDDbLwpIaPvcEsX4qj2Q70KbIu5TpXz6Hfc4A5aWTaHn0n4mmr4UYjs6OWeZ3VU2/B3WU2woqnn+DWw0XuMlEaG/XDRK+GHxcHF/8lCZ/933IW7ajg
YYhRinrRgFFONKtgIpqJMMliFYaIT+s8i1W+PXFLa1ZHv3A9x51+dleJOMPkHiuyyOUSWkdWlDCXfGDW+uTf98THPfXWS393MMds47gCsNv3EiLYrLp1HgUm
902v5N9Gd0ViKp73QFK6MjyJbT4LYj/YKMu+3FVw9EK/d2Qc2G9P1rGXXAEXudfrZ7W1d3r4o+FWkJjZxpNT25od46xU9zuI8xmMqlua6/RyNExZq4uqYCKf
tbyvmFTJznccrpgOz/Wo8bHRhOHetfHmZXyS1Ycezfb0uZI5gqNXR9+jF8rVYPzBzDoOO5daZd4fYfjvYS3eYb1ziUxEom4YcHye+gnv89EvfHzFav5VQ1TH
dCI4/AnPCNk6BUomuaQSVdRab3r52+T0IPqBGGzTD0LPOxUlmM6PqJOm0094est+TzzYpvqhB08LKEsmNhGNzKFHw/w5VxhnlTbTT3A1224m5vSjwxPnsuJj
J2p8xNbo50qMP/yyQPLorsTw7TWOib1Waq+pdOBhRkOvrAqeXpf5toEe51oO75Oye3uiR6O1iL0WVRJZjZ6+khUljGfVMMPjb7I0eiJ8CweUO3p5Zrrrcm4X
Po943A3P+eYPKrYmTk40Ue0jihNV72j60fAKg534RnJxZZw92G/7xbubNWr1hT/C6X9660S6Pbry7gfnra/0iSY8DLOK/mIXYjJc6ugP5SW9vLYezc4qG2V7
HREfMHEZpXYPxOpaK1k595IXXbWjOUVFv5ncxza6PmpXPUVqVxnf4YuJGF+YROplLiudLU9EiQZG6bi7tv9a6MczPukSBreJozn0Ta3t2UyQLJ9nefNkmVpC
mYpGMxVZ9dLE1DK8kuul53/7U67dco0zPWOZ6+D6K4P3GYkTnVjxh8mVQVZNFrlv+YW7zs7a45y462aPjuU6+qHD2dehXHTV6eTYEfplLC85REmWUTpKMPMc
PWc209ZoingxPY/PIlad9HvvGn8VZ8deutHEE38Fd48n/Z9fH2qfMB9jceE92d1XYqYTpsiPb3GqRDcAABAASURBVNm5F1kTTVYuvO6SmGPLiTZzOSl9rsxq
4+9olFOhg2A8q8G4EXOlysmSw4BZBRPtrcd/lGTN/Rw++z/pp8qRC48DjJ27wid+9Qe834fdSnLNwpXI24VdEL0/axIrfZLITwYWPT6T+6ZXnP57m3e3p851
7JSKUzer53h2cfQP1nlu7ywKpvPsqNu6st9L+pOm+lCmq+CtKU5kGDlKTufUCecy1ceZ6qOkw5K28vrIJdSsZSzKBbNxvsV0GYbra/ZgotoaLzt671wurz70
dHPSa5TJ6tboD41M7r66PZ7wdK/ROJ4lsLdnGyae6Rvcyp129KnrqahoCNN/8OSKXE8teu4P/rce9dFf8H4tJp6FYsE59RLzUk88sK/7tw1Wd9ZEJeutr7pr
DNIDexGzoq6pODMBK3j6TA/pvIcR79f0A4PDzqV1MMz1eplLceZTrKIZPc2OJ++NDh6Nm3uDdj+7h9HQSZeGxwF/G8/im+nRs3pwS8bfRDyJ9C+SLdj57ZBq
cOXj1VTFq8SuNJhYXvsMspqiKM1vKVUbfZQ0KfaDJjH+ZqYt7nuKZjxZBatR4smzw6C50Bs2DtEfuTCdHnjOKg5sAGdeE4PpAT0+rSjL/cjH3/QZ3/xBvCgo
cTVQiJMmghHlU6PCq8/jNFFEo9R57pmS9eZX3kkPmKUWxPS2J6DsHRtYktJPeIO19Ykcn9L57pMi0cAcc9BonJiZlMY/tVgx224lxJNcRwNGX7bGkzNspdUi
V3AmMxX39VEw8WR/Yj6jaSkanPOcX66bkMB5mqB97ZRM1S5To8HQeZpF8yE2FMEsoMF46xVCSm7zJAGhyqZK8O5vdk5qQ5E7scQjhFXZCa88PhORmFyeTvpI
twYjNMHsuSc3i9HzKfvcb33KTY+8oaZksR3lmgDUfEE4C7+/n+5/28gq2QU/SuzA0YsDMP/2dc/r72sUp95S154ejj2Clf1GFAwNnN4QX8mFjxJ7HKTxEbAp
m/4VZgJnceAsK1nRdye34xM9EuZjjwZRb00H9uFpsyqb2NikQ566xWNCGGnJNC5FRxzM9YuCqxv13Lt4lygNQMkLTWstzo8sJGCiF4btPKGh6hEFZDk+UqYT
vhslC2DS4PEkbswOwcRouqOZiKZN3WY1WAdGCcO9mgiOBokx6+T+W1/+xPf7sNs4XV7lOlA+Ncq5AnZkM7M6dwhxhzOFw4yGrODwmXlJb/r5O4OYEgObfXn2
pcECi04YE9FAeKLR40XPoitz4cHMvuhZgucFSZ3lw79HeR7NHluzr9GTxQxpdnEWnlxPDzaeKFlFw6xklktOD02klFksVvEk8oK6O0avLIs1iudcxVKSgr0m
UqPilW8u7JkrdKmqFRy+u4yGCN90ycSzWlVa4zBR0bSTVV6qc+XwCk/W1mdXphNFXxMb/TqcwSf9KBcxnvA+MKc7uZP1pI++7Zkvyf/vCXWcbr5pNjiHgycF
0E+ECc+xhceUjWJUyvuCSNa+tt76yjvpgV1oiSTqgg2eiunk1D9Yg5XeMMgeZfzbOy5webELSiUKH1yHCR7PyoTp85JmmKZF7yx8Gv2hJGt44xYNdUtraxLh
Cw2rh0/R1dFtt+h5ItcSmW2JJyIKK/XsnCLLMCtM2aHWrmrkbVOJbzfRw1OPyAKRLFYvYuy3vlkdDQGGhThfKD11U7Gn7tY0WVtD2hXn9HCsbg0RDfGWx9zw
md/y1NI+XU59f3bQszBlaIzhIjrfPE78vovkSipxKsfPXr1jvo3if97PYIZPCSSIj37SZ0qZfk44gx59NJvfc4ubMklHEp8wJjcTjobVuuBnFYMwPB2eaBrn
maHH7RTV+Igspsoy+sOT6yOanALLVEdDBPM3GBcKgI7UOu0wNcCYZLUkmz3nKe8VqUMd+kBW0xNzxyM8+iBnXosNNg7hl899hpnkPq+LcnA1q+a70sknucFz
RfdoiGEGH/o0aCxJ1tJz/thTb3yfG1owtDFnD57vGehbc60Q2VJ4MWZ4hlRsUPn0SS76vbqj11tf+Tb824RMn6em7uIS7PRjZY99gceeBhCil7LHrFJl8EP1
4kFW3GJN/2hO/uLsz33kceNphMxfFsrR04N82SearLaMZ3zYr6NBj2dPXVnqQEgQXGqEzZ18Mp0ocy9SRKhXlNlVEhdV5dEscw2lUvo48eh90jOF+LTW0Yei
dBx06LOfkxt9ywuNRn9U9BX9aKirXVejPzD94P+sL3nS4z/itlaUiVDO7A7MNZH25vow140pw6RK0SRmdXKPrONecuev3XN2H8LsvZnb0b/Ba/BysFdywaWt
xD470uIMNgOMEk1aW9Gb6od+a1p7DngCjSZ7LEnO+dlxmNim4ZZXJoknGjt6Iv6X9azCMFvuHFuPZus7xtMn/lK+c1gxJs79hO7TQecu5K5aztnbdNM2TCIv
cD9fXWam7Wkhmubth2R8amInFnxK9WgSEZHbBQZuTWJ3mEr0YGI8EUXfaIDEqWuak5nvodcTP/KRz3jpE5tZMwbNuaZDYcoUCp42iM0ocTD8fJ+Ya2XrZ/Vw
IBf9xLe96u19qm479HLHmA6xwS2RnumT/okbb82hT5/p33gGJ3exicw8/HIYVnlBLObmOMNX9ZrzAvfw3alYidg3fFUtxQG8V8eHc8wMN4N+ry7qVmUnXcvJ
AkcvrswYMoSwc7jBZMp0U8633/ZUErhYJbG0shpNteGns27Gjs+OjX586AlNePbZ3drfuukJfPKBP/eprhMmC5+JToQvsrw9+Uxsw+vQbHzLo2/8tG95quJs
ChfHIu4NiOjZlC+2DCOVYY7YXBNCM9dHeGNd85ky102U5L71VW/zikZGTFLeXXJ6Y7/ZBXw3mo3pFkw8NFu540qWr+ipQm7iSY9/Ofryoc/qeNZoJtLo+Ggd
+soMo8yFVD18jw+b8H43Fn2ad84wHU11RQ9OxV68oAYHLg9cKWIwKanEkzPe8KVDzs2rDSMZTYVvSWuNDw7h1WXDyuwq/eEjoe+SzYJx6HQc7NUnn3h2b422
ZtdNbidL8mA0LWk0YKCu+VO/+Sm3POam4lzNdEQB6vWcfWkY5Ztmb7w14FwZe5XoZLWL1fBMUIVD685X5/9u1JYsz36d3npjBUu7N4aBir03q5bQMxmMg9Go
+6TntEp2R7NyVcWHLCwaXjy2JwZsaLCzaxZHE70Ezwwv+5jMXbc0el7gL5IEdHc5mjZ7mVzxgKI3a1xBygwk1E1BiBH0JLZt3qqsqglbw9bgiWWzKvO/pI2P
w4sum+DmoNAEszp6lA+tddKTbGNBLfTN08jdvSsSWZ3ImkeDXmI3H/2iJzzxmY8qLmdzxvR7umdoTpfonHSLVQ7jFBVlEa/LwodrQqrJOjvTnb98p03i7Kux
oSvxgt6IuExsNOCJYDYEjXLridoUGhbAo9wQPUpJxJJRAme/vCDVYGZIkgKnh5MPPKs4kNVJHX16k3OCQ5GF3sOYvaCh1r4ycFNyCWhynQapR1fmxVxN1Q3O
cMwEMciraOISkeWqDqOsVhcsxjZ9N6s8ObllGNU0E+Vo2HkLSs1qUSsasMGCGv2xq2jQb5/LmkYZDXqHf/yH3/asr7i9aHrOkpJFMZ2uD3h6JtqlJNSsFpgr
oFOSXMrUwYsCF58pdl9bz/6Ln/6J3/vpn/SXPvPj/+JnfMJfes7v+d7P/D1/+bn/1l/6rI/7K8/92L/83Gd93/Oe+Vee98zve/4zvu/5H/1XX/D073vB0//3
F37EX33hR37/5/2u//2FH/79X/BhP/AFH/bXvvBDf+BFH/rXXvyBf+o5j37+09K/PAU5PnahFpH9todnc81srdEc8+mZGLNiFd70xrmMXjbnMuqGr2ZDJAeT
pUC2Ra0Ct7JaccuCGUU3uXgSlzmVvHZ03APTWT7Ll8mPI2cMlvCi4zKabns03J2CLfUaXgofTXzc6kWv0UQKRqnJdYgy3aAhN3puY+gpSK1gL1/oz31GP3xW
0cye1423rU/9Ix9S7XY+NbAopemiRHJToGhIvhRP/14udXjvSEpp54qtRr8dotFotKscMfyRm9WHz51vKmKGGXu3bvrgxzzuGz72Cd/08bt/aWaIMRriyvyP
WdkMRUQ0gTSVd3X2jjL6Cu46NBfzLNM5143N1p2B0eDCbZk5tIVPGYLtxqeDaU6RsiabjlvoYs5dt8hhIpw31xTLI158Oohzbc5vVZWNO4uuap7QmM88+qNG
96y2ZRbXWuOzMgVRK2W6tXmbVTmxlFWND57oZRNTq3XoWY6P8YFjzxDRPPubnnbL+97UPt0nxFKcW+mhPdjcM7SZ2vzEYDm5RKFxa/Q7ksVow1/N9dRiVejP
/10Ezc7ddScqkd1VSaJzacf2bZ/6wY/8xCc3czO7kE1ue1aZP7wVnk02I3NybdyKOMTWR5O5Me7k9vhQLDxzJnfrZRxKU4X/3su52NFMJItVOZqWzAXEZdTm
uu3yUlVZqZ3OqpdQNzxXhnPNosmq7WLVWV3w1SbiMIxtqq4dV/zX4R89/ul1RWNTsZfR1PKsronRp26NZzWa8CtK+GCjF3WDP/Lzn/jEZz2aTdflU8TEzA7R
RFFxn6JJi9IwvGUuYqMha8edC+ZupOPsz1h19IdDVscBXrk30Fycwztuk1ttZr1jD0OE2fGWj31S9pKdMofTThdVSCNW5o/00t5XekDJ9MoW8yFmqs40vIi1
0kOtNasS5zV8W+6Cd3et5E6kOVOrbfi2ppOmKkhasNWJ6rVcNVUZLPnJFGPP6qFRNB0NvFe8TFUJHs/pbHx6KjGJNVWpgj+xahlP9Jq9eXzQlHc/47lQKl2N
JnoPnz0M3138d7VnffUHNmeZRN73yFzYaaITc93Ic1p71ejzfYJVsojnekV/KOF5OT+tfFoR4+yNH1ILJT6T1YmpNQNgX+x2otz806+owkYTrz36lj6fD82o
vFzVzBB+z9NkdxtPku3NM5NjPnsmyWVb5JbxV5M7PrShhWbONA3if7jl3MeHE6y4nfxtLclR2+yZG0rRGbjog/dBjxqaO0/Lef/xohoXvKLpbolVbMZHnHTw
9mHVrAolE5Gm1jh03HTub5RZbcJ8a6EHsNKDzSpJ3n2moKOBKunGR9z47G/50EbJsk6nJcRzz1f21USJyPu+nF2UT/y8j9lub2ZHPUxu4XDkxgG3Uqoketx2
1KXcnskga+kU6xLOXuQH3nj33qO890UW7bAX5jPzTG5nteHRlGmGwo7G7L2UVbHKrIijMZghRcM5pi7+jQ98O577HAWubpt9tUT18e9cHG10FR0VF2tFT2y7
wVVlW3PF6FyDS7WpnW4OLy6WME2WwHyecd7G+VxjsYBmVnmBco2/ONbNG1o448kqL+hqdsL7Bp7emlX4iWDpE/7QU2993M2FtTgh2l7VKjAMfeqEdenMjFId
DXrwKaInlyhWuS4nt8HvNFdNVqtwTi6xp3LiAAAQAElEQVSewr+bLQdL7EJK/yyzu8GFZtV9Z2//my/nPm84sS9W2+jVc6JEFoh549sMglX22IGj6WZKaIir
q8mlBic9WD0a5rxkKRpd0sw1cWjGB01qdeOTiyNrWk6r2Vt7kV5RsdnFrkrTazTJifJ6DR42fUSjpm/ciI1DtlPaq8RuWXs1Mf7tkz89nWqhKXtqOc7gVnIv
4vKHfs773/7x71vKQrFgJ4rZwSSWcJgf7hDH6tZAopnoOfsdz3NFA6yaJopcnbKoAtZ1uadPmVE2G5K7LK3g3D/YAljDXIlv/vP/+P43vJ25jTG2be9ICpi6
E9OOu9nQrK6JmtVlJqng0vCiPQqvk4PaCw25E7fmVGWuD/hW5oOGSon0Q8eNF+9m41iVzhpZqkoxkKcnsTxddkX5jjQM0lxbvTXkUpuo0bM3/IOlGmW3WG2e
WGhgapEbjdODxQ63Jh2Hl/KesB/zwY/4uK9/ajWbQamOXkVE4DlvwZNO3Ktu3t+swu94KTffP078geek8Y8z+neeaxrtvhzFyxYP9qVWonbEvPW2//Pn7/z7
v2g7azb7Eo+WrOoSRck3/bftQ9PNqrIYje0Qiecaio5mFooznYpRVptkFq2qvvAfzeEf3mBW16hbcScs+sOFtWUUJadBm4ttaxrMWdqs6opGo1nplc+jaNZo
RKwsVjvvJA5oNKkIxl+2aVbOruyV3KxqJTaLLJBLhJotr2u3rGf/8Q8vss3shOisufyDS4kw1eETlbtIb1783eFg+ZLGwzBzTE5ZHp8j93A4I0txOKpoayZL
2Rc+dKjBR6SxZm/nq6mF5p6f+fW3ft9Pz37rNGBkzR5F0Mwh82zjVpkVWWAVyygRoinms0+NuQm6ZPNEI0Y5n+8P0TS5Zp5eiYcmB9g2TMlMlg7SyNTgZRfq
XLPGtrX/fYLOur1GY3Z40kQfzfTEhk8aMeKTxrjT5aJ7kau2V3GdLjRgF/vcmvjjcPjQA+1xt/RMR5OrrRn8CX/4Q299P75quNqknXEdaJ/Qqo2JZjUlS0cs
NOgnHtinTwQ0ege50dMwbmYztR3Q+/g3tG5J7HHi4Jp48MHMzUJDVwp+4HV3vf6/+3sC09pazMEYBruL1ijEtlZ1pkSSF9VhBNZy92iyOpowo+wW80xc0azJ
YuY9q8KB3NGo8SlqibnBr6qTxuS2xDo9dXkUy8nkm0s330rU1YtV1VxMFU3zjca4LE33LFQbTXdgjUaNDxdXNOHjySq7Suxx6Gimyl7NhljFGbcaDXocdOEw
SqlUH/K8JzyRrxp2NS8T2Wgp200MbxqqOcV93ex4Wj2ySr+xXJzjqfE8clurZoA0KK2uDDNMvmEE97E6OKv0j9GCr7seeMOf/GHf92B3r2wd4zkhownuLqZB
XGT0MSvTbe3VBrOKhvmgYW74VG++bUxxwI1pI0ksNUrO1LuKDF5g1fC1zKGVRcRBjb6bS80tLhNTw6wpa1WyBW/yS7wAL0ezzIDQBMvRjHscotHm8WwrHfiS
xjhIS9GA6SCxyBsflD2rKWh2y3N3R0NUNI/5oNue+XVPaRwmuUL6iDDhTQKWBZZbp3tDVgdPD9G8k1zKjV50IvS5ws5zW5L74WKfeHq4osnFKmb3hv/m7z74
xruaNStzlmht2ZwW3PBgRkvzcjTtc02DN5+uJPy00LBPn3y6SUtQNHbiQhmaa4WrxKepytH0SQMv44NSWgpiTTmJ3IW0PIqFi7ZOwYdm7m8aTYPTgXM2WuLa
WrgpPNhmD2m5C59LGolZJLfaOmnSTTTGpzFDIy86aW8fYuuGW659wrd9uG+8RioZR4xhcpEe50cB5W/RaFg103E57/UwWQ0TzKpcE5OrfJOtI3ccHGVNbJST
220NJoLhuyW5K3xjp2TB7A47l4WJ6vXm7/mp+171hm5ZMGKP1Vr4s+NjvyBp7fm7cVm46dCYrHbmrMTJjcbOdUYk2+Y6y6qi5CyWcw2JWLLZb/N0SUNun2vo
H03vFpbjRVRzb0FXtubK0s5Xk3lo4FFWRaNO7AP3Yg9FN44mmFWMyuyzaokT6Gi6nbm0V5RgwQQXmskVV6rR4xY+ejTkftwf+JDbnvQINthmh2q5clo5dchg
+GYQx+o+7+Jshp8sxj2nfl0u3aEhwk+8mkvW9sznAv3yI66hssQuiPRAPHBf8GHoc/S+80defdcPvZK9mJkgYjxd7Kuql/IC3LQrOmg0VYVpd8GDt8bM5B1o
uphhfE4aqvfk9hrPRd3CE02hqfi8I42SUs1gVZMDtt2nnDRcjW11g0fD1mprlLnARw9GY+PTez+OT8F3cjlF+InGAZyIZ1M9oyh5Vsczucm6pLE+8DMef/un
vD/tUHLinLHnzp/cOb/mCPk5XR/h1TsKfyWXcprvkjs3/JXcQ/OQLClXximyaym5kkyzDxP7Cn/vK974lv/tH3ekZsLsF2xymbxVXZaKjXl2HZ7GvTUVDf0z
pVndGs+q4aPEAc+JaA6lR0ms3ho2RxarifBNXWtWE8dha+Z6YlfMLP/tTm16wmXx768tHi2uL57Nb2s0IHzhzzW5NpVcekLDoKNRcrn4WjILi+td+APJ3RqS
wGhQoCH38Oz0cEXzyCfd+sxv+NCaDAZYYiJq5VOgDTbxTIZhqcX7OKso2yf8jnLJ8vgIH7JO+haepbnOWmKVF8rewT3MEfmyd/DJPa1evpLWA6+/601/5kdV
xX1XajkTtWe/pm3l70kyQ8vmCY1QejTemsUbHzI/Xkysg9Q5l27LvARjr8FoeiSExfwbjfAcDVz05qw76pbQ5HiQqKmYg0HNItem2OGw3WUoSfTEgKMAKtdX
MJlqrmVZPMxMcRa/OHb1sM0iPuKJFTTV4Pya+W4NBD5wKNoWPTg9yGiqweJhr2v++G9/um/K/+8JhcBUVPviRCGLs1TuGX0eeeOerpKztM2q65R76Ps4+3bO
9Yg4HLnGrTtNdFuicyKnvvkDn/N4gmtyO1fMIooe7n3wTf/dj569/X6Lzlt22uG3y8Iz1pmt1eQPMxopuGzKjaZa1jzMnOX9AnxZwzCQdH6rkYAsVzA+GozG
1H+ohmVIyd35u6sNqrZprcFVxVo1kZOrqBmMOTlWVWClkkZP7C5TJzyr0Xf38I0P2KJS2cbOdnVp9Ed0XgzfRxy9wm9lcc945AfO/zuDS2eZ7wS4kS2ja2Iz
XPwnytjBl1h1c0J9cR0kN/wo+xRxAxPlnYtnN30s4vGj+EvsCJ5IeeLgki7xkyvJjPPN3/Vj9//qW+3Mx86TRRaSRFMRdzOeFGM+DsYuq7K5DtDXJU0zQ0tY
x6fQFCcoj8Ya3I3/9Z6OJmeBZ3p7GE16aPylZWqrzT2nKlGVe04VdzmFX1RS7jyj6SZB0ZiyZBNtZsdq7pCsdoNZbZw1uFWjKcdnnMNz0+qtEdVh6KQrd7bo
F7nUlfp9P/wxT37u/L8zEAt5f5cTO+dtBlCa2LTLdBQGrNN9RcPoyO1kbWayyPVk7ahT1jh0Swiuix395vt8taRz3NIF9tv+2s/c+9O/wlSxzByqsl919l7t
ZamX5wpgPuEXJ+fFfGo0dVXj8fE+F7EtL3FezDAYn+v88cH/8OxowNuTs8BnYzTkNnV7emD+i7OcnYStKoudtxbTr+GT2eERN71ybUqT5QV/aAZ7cqOplqLX
7Fmjt9fJvxS+JFMdfVd79I6G3AUvry40etqLbm9dOjPToWBYS2yGBeP2qs7W4cvzfVPwUR73iVaTSyF4eXI10UeuTG4rPo1tS4Ml+hS4YU58708NmEOzui0t
+MSNW3f/o1++82//Cy3vvbMvLzRJA2u5aTr+tLA1zK0cTY1P5yyiEZP36H3Sd+bj8Vnjv8CTe+EPL7k6nuBT7up4LvRa5EZfbCD+NZqSvcywyOQCIsalc6V1
LaWqmSY5ojPBkE9Co/TswaPR1Daxl8OsrGqc28FFrGSNRtF4lMTC39sfTxyI0U8VlLrp0flncozYzhG1T3Gi57oxzqeT1opSWcWoOE4wV8Z51CiJPv7S4eph
GPy0mJck6lr5zI2IBnXwrFoXWODKYI+KnSpo4HHQ/b/0lrd894+zx272BUNkd2zioXGvZhcre6FxGGKUi17iEGwzKxxQJuJseqxak7VYLXiUzN9cActGk1i4
TZaUq8RoYDQaFTuXq8j1nMhksZ3JbM4+eLFWRsebcKEAM8rmJleqhW83V1TyxWpwhwdXNF0+NMkCp7P49Br9WsZn+PJSj76711Kp4eO8cANPXL7vbfe36Irl
fQbzF+wwNbGd1XL+exhKTppYuSZGz6oml6goZ5Vygz3XlgwpYkuJNEJ19QlXS4qe2GDMiXKXRNy42Y6zKlfp7C33vuk7f0QPFruz8KdN88JpozPz7o3nvAtc
Kng0mZXaxq3h4+BTbpNLoei7C02NMlmjWTn10YjVUZqzB+MW/xar4Ca36SGrMKpUj36Z1aLuYm/4ytQu1FVErv2JxdbzTULcsast1/TBtQZu3OweTSn6iiZ6
e3UxMLdaNnyqRBO9eeeF35qtj2Y820bTErlFblf9yo++HrPWnDQxw53rwB4+sZTYRFY3vyP6NLFzj6wzjnZWz7OaLMgo3bzQKZakOJ/HRqbTahse5vpY7gf6
TX/uR+pt93VXdqEaTbO7Ult4UgYf4upYHLG6ZvXQ76w4RJMsm70cWTJZ0TdZjtvkthzlKRcNFckqOxGeKnL04MZ58M71ocm5LC4VFES+gXbFhRGh6Jy61bVk
VZEJD+7qrTefM2De/ur8N/qtoUu5q2QzcIvctq3emtboyT00Hf+uaPBHD5ajR6Pw69d//PWv+7E3lBgwe97RGLHYPn23kFrsnBgNdoWduJoPpsBzrmfw5m5h
citZbhgxwSjBUnyI3ZbCi8+XsgZTd/P4C8NonE3Lwyeieet3/9jZL79FTYVjL5yB0BRzQEOaKW6zujXlnFAZDfWYUjd6dQ8fTJt5T1c06uK8VOSu8VmZG7nd
aFSNz/DuaNwdPdic2vaveGr7D77OH4clY1LEytgRU1utoideyMy3iY0LtdVmO+yZqGSpSgLVobEbzbJO9WgmPUGosuXRdzBUnEstPkeqvf0XdiXDlrh0qyz9
8//hX/7KD/5atdo5e5bBO7bokKLzWZNVj8bw+982EsMfua2cPas4SCvbIhabWE0proMenMhMr+Jj9eBxaAXvqMFEvoHe+1P/KvuaYe29DCwmMDyjJYkmE3kh
JpAGcWuUpSJLnZjJW6JRjx5lJyvvfuaMJouFc3cll1XmRkw/7Wja5LKa3MJsckk7+Y/eYradTshFr4YWmZwla6Io+Wxa6ZIFVYlHtxF2D5TRBOcAwelbYDRk
Rd84cMbRKNscPf5dl3IPTRnTap/7l+gPT+FZh77urZ/7cz/7w1/8sh966d/50S952d/94h/8e1/2sr//pT/4Y1/+sh/7spf9+Fe+7Me/4u/8nMQjUgAAEABJ
REFUo9/7sn/0lS/7ya952U9+1Q/+1Ne+7J9+zQ/+zO972T/7ur/zL77+Zf/89/3gz/47L/uX//YP/vzvf9nr/8arWkxBEt1KD4msTuOHplramtwnpME98cAH
z7UlWr/3X7727X/zn3WVedU5FcUitczEq4eXeTowZkI/8vahYZ5oiFnlXASsRoObyc0omW2LF50YwlTBAT60woNZBTJKd7Hq7kTOBRFYcdbYwEcPFnYSZ6hR
uGc/PfnpQCThu8BKx7JQKploZBX1hF6ZFL44tDE8ry0ShPCkqYvcxhkHiXdtt0/+TMGWqjVpE4Lp0IdmqVveuUCw8Hd6uN5/NjhdWXFQnG975uNjH32qdVvB
V2NzZYSp0yplRrkmeuLG5xG39cCv3fHW/+nvTt1FV+PcRHaEHU2YWmPa0NIoaU5mbuFxpqQnV/QsVmpLQUJv5hBi4SmTywuDB55yre2/rwA6M3Mu5uPtGX9T
PvqdOxrhj+fkLjX3SWg67jZ/76os5lJazp2NdJiFI7xKTQfVLZkbvNbqMQPbybLQcMUESxqeEu3RO990TrmOp9iD6si18IeJP6tkG/+GGZ942rDxn7rgNspu
/Mm1+byoqVtCmd6m+iI3mma3j7jx5qc8RkwKgkiaWLVOMWaitzDnmCY2rmZX7tqrUpTSRAR11/1v+bM/dHbvAyy3ysvdJTLoNJjkzA2ePY6mnSPYmtJK//A0
5Ut6zqK78Rmeoyw04898yI0nmvHk1PqUS9XWyb/Sz/aP/qQJ1mICF/7dtf1lVOm+zDS5soQ731ysqqVkmlhtqcQnkLjilqhaMLwwqwoeR3LRWE1EQxbTIaqE
G/RERa8m7tUdxd6WTrlZpQwadcehm9ytjMYsavhKPPxrNOGNXTTkWvQMro7bbc98vMxMGTUTIR64Mxz8Ydx1iu0r/Giq1eyaeLGKvfvBfst3/cjZm+5aojgT
cOpy7Sodqsp0MnsfXhX+ssZolg2PQ1/Sq3pyLzzRmB6icatMv1ULA9XkHnozz+SiSa6icWlrajzLyWVV1cTpZ/o3uTDsf6WSbDev5fzlSaVuS12MQt1aUhUa
DYEGV/SyjCaxcVdyFb2J1YgmN3rLEIk8ydQymp4qPf596J1VUqNZ4IqG7q3r/EV5ktBQl/63hn6k6cHqQkKkN6r3I575/uiFJ6XOT7fUmxHvLemER7mvnsRW
onbkjpumNkOfvuN7/+H9r3y9pEJnYpbpxHFrEQuGHmTTT/bLBBQMr43ZRfbSbc6i0OBMqvYusrvRL2nrL/xtTmfJ1XI05F7WpB9Z1/lPb/EnK9dWteMsMM4S
gJxmQ5NJjW7uJnSzPJ0tg6lXVF1bk6peIh8+XS6nqj2aQ9+N96HJrtblXDRtOxqbXTk9iHjh6Z3ryTWa3c/UHSXJh0bR2ORGUxJ8a7vJojez2tnXrU9/PCtA
REcsn/C+Moi81XLqfXEdSBufIjuV3K3OVaK7f/Tl9/zEL1CLaSzrYmLULQqi3Psl7n5Ez9GXjL4xM1kLfaNhv81OT5rg7igzB6bdh97LVGQhe18C45b9LvzR
CM/RIMEzhz2eYKoIvahevRLlybJZZbs4Z7fojNlarq7RlQfbUtVacRm+V/i2o0fTXcDRXM5VNRpyo+9gT/fRbP3V3At/+Mm94t+VHqp2rTh3EU3aMs5Fm92F
86FJRY1mekBIrnTLh73vuvUmhC06IemIyBlklyR3SxN7IrhaOuHz1c303Hvuf8Xr3/b9/4jq4rVdRW+i+qJupytR3SqwNk+VXiQ0UZ2sLEBE4zCsdrLywuee
o6+qRe+dOBpyO3OrQonbsrvSA0ZeQu/YRI//OnLdHb2idNHDElmshl9S3MQzbMnGhT1X1KtZE3wP3xLieGV1MDwaZWotr6oCV3LdRKkbHs8WuHZu+aTvir6r
8SELTVXZp9wq+CaiL/aJP5EeWjBx1l6trs3EGSW1WEWTXDTRVxhV123PfGJBsPpOosdTQlnBMct1ENx9JfIl4y1//ofEB1Os6b/s1LJOe++WF9OASWSPXZay
XzSs6ugzqzBFAdPtVN+7i579Wh4NuWhWJdddvZWsnjzJwpOYVY+/911Artq5e7Uy5/N+7PEkt3fPuThQQFhWt+3uEo4tCBjNw8cOQ5w0RmWRle5ZMLBJ4yOc
nLzgiRceT5TchqXDHz2pRAsbefwDcTC56SGrRy5QoVmNiN9c6pZJzi88SdDxpwdeEFmc3oRu3fqM99d8CohJcZzESJgyMs5Pm1ccrKy6TzgjFbPzaZVduO87
e8uffVnf+8Bu7jS3tlglYktdOslemg4hMltW4ReMNQ8ke1Xt037RgjX6iM7nIzn6vS8a5AX+tHqeG1dz0xhP8UASHzF/H/5oktvhyZXHH3bkFMdz7hyKC4rt
3pajIDTP/ORpXLY7mVsDzz4nokoHyUwHvEzVPEH1uf+8MJEV48PT4dl97Jbudz8sKDvBP0Tk3Z6npPFufegqC9unyaIhXpML1rXH3XLjEx4VOqcOz9kkVhaD
G/7iimFfrF6Jp/sHfYXH6q3/84+cvf5tFNB0NQHIavPEHLBgX8Tk5Ak6q+yi6Z8B4ALfTe7WdDAaWGKLjCYircmK8iBCs8cWC4KP3sxELeRd2qZ5ISOUPFet
Dg1U20ab3z78xWt+54e5xEusyVWj6GKpGNskWebeZY+XolEgGvgCTy6BStp7m9yIJjee6gJXFc7dE/GfF8M3sbPp8Q9fOPfoVU1x7njRVIu9HTyeGLfZTxOP
3J21o4YH3/asD+jG14n5jBhcE5txhm8lSvhI2pj5SBvnvXUopXXnX//J+3/uV5VO3HS1ezBEuuLJyaIAVGtWJ2aVOXheOHth1fQpk8QugGWr40xayfRTwq1Y
BRPh+0Izyu3Zo+kwVsW5EnFrKlYVURNHIzDOw2cXnirikTFpUUOg7LzAVe25Iy1Ppt29eWLwgjk0w1QLpskS9Wyr53tW1fCHxuO/sogyTwjV5xpVR6nie1NW
xXKhFNXB46yJRmMq1qW6nVxW1/CsavpRl7LbYiu3PvMJJEBPlOAbmh1JFxiGq4EITwRLx+qKGRizXvf8xKvv+aF/qelBBUUporvaBlME/TCkhTp40yFNOGd8
vi8cwKrMbea/fTCKjyozYQ7JpRYfp13oUyt4a5q/FbqpQm55uUeTXL44dJEreluE6Cf3kv/ynn+PPxvAX70/g+2wxM7FUlWsVTMWdtjKucIveBuXThxNH92E
aYRGkydybXLjszWnXE1uNOgVTZv7eTMXo2G5WDD9jKZSdzt0tX1ozhlxWk1S+Fndmg5fzULTp6wbr93y4U9obhjR59SrGY1hRPVy9DBZZSbhSU6qHKVgpMQo
7//lN77tL/+DLiQ+Ikb0ljNQZ9PweTr6hNLBVzV9kjXX8aHROmZVDfSh6e1fsrdPVTkTk4nHqnAr/DndijPYy+O/OvwiyKvQh2eeHt5oSC6WVyry33jBTifQ
q9EbJ/pufFW4S9Wck6oqF1zTDbsqRlLB45IZoYk7PC529GA0y9GfcrfGdfIfvhPZp6LcWZarmojbrILVqXhyLrLc3eM/q9sBjdCEwWFyT53L7N+KzyOe8aSm
Sy6OluSa2A/5NIFh9YglPUQJc3bHPW/7H3+wHziz8M9kendSvWR6oE5NV11tqieazgent0JvVV9ahZG7Lq9u58ZtclntZVefNDj3oVngamJ1Wy4qjhKM5zgc
WetyXRvnJXf1siturir0g5kbdw7hOIga6iX6VtSquHfb7uDRxB0eTTm4Lfjod6UafaUSfKPpEx7nRs/YLUdj4QyPJlGzikM8wYb34OWpKCL8jnQFvqS5soqm
ohi3W5/5JLxzSXCfyBNZ6sGsd5hVJSm8hp9ogY9vqZZW3X92x//4g2d33mOxuzpF9kInqs70ujYfpvsi1syhoqHK8NTzyYcJGx9OkVWtdDKacahLucHJYjX7
mwmLTmhzTVc7wkz1eFpEetuRivgT02fcROfUhYmmU2ucFVkQfWY4cSlOotMT95aS6ZXhgdvGHSGxLXgWibtG82IqwbQ9+tHIw8h0Pw6V7tVWNNKqlmY1fMtC
f7WuqCglUotVcun5wPA9+6n0jJIdZp+Hj1Dq1o+5PYu8E1pUDhbVJVYxOzCMdYGlrOrE4Kw7/pcfeeA1bzAejRGdlKLBgtXsa++l96oOzeizr0xAKK/w20Gp
iw/TYF+c1mi0/cXcWuyLiq2ZbbLO/blWeB3nspmzpCjBZFnjGb4lqqOJL7iZmx02fC+TyyvmMHXpiUFa2MOKpvLZk2vfeQfQR6GDLzJhOL/RuLN/+DYaasiq
0XT0KOmsuqzRyF3tiYtea/isJgsJPSy5olGUeFZ88ExWlFI3uT18h8FzfArnBW8kVYcPnyDFajQ3P/Vxvu1m4Z8tupGLKCWSFAzZs1opG2ZWcTzh0t3/10/f
/zO/ZLJSUUdvlTSqT12qiz7RqLkSNJp17Kvp3yitg+9KK2pieGj2teccTdN/vkCGj9KZJwtFFavT6BX/wp854CY1MZ7Iu6InmjPq4nw7bqPJnKf/bupWlPDU
xT88m8KqSVQX9xEUx7mucffolqsaTVGVhqug6Qymq+QoiWgc3KeIJatizzijtFVNLnrcdkw3gi/4vapRQqFRd8904lPRGIZ99vTTFX6iu6h7OBxVOsytz3iS
5IoNGt5ubjBXD1FgsxpGaIJRtsLvmNXyff/8NXf9zZ9Umu2Ju278u6bzApsOj9U8tZhG9quTZrIoBl+DiXgeGhxUtbMmsrpYjv/JAf7QCOWiz9Mq59InT4sp
iVjNt0qwpyKx8Ax/KD2YWHXhjJ5cLNYJyUc+JF3OPpnV5NCZgmULF0cpLXMGslR0QFbZ6sEnXmhgxAK8XTWaTEdgWTkrG41PcefCsLrjSTO58TlyGYWSlX3q
4DuWYCn+Sj+3PuvJFJTYKSeW2L0qQiKMe3A36hPO15WNjfLB1731zr/w/1N2VyQIaer2MG2nFpFuE2nLWGlWo4eXTT+2Zy/qKqEpHKgCJorFqripEy9rKnrH
GIMmS6rErengy/4os0otccUkF8v2CfNCnF14xyw4FdHTQ4cXWEZFQMLLal5yrZj3TfUi9tSg+Wjy1NHgWLjQH/d5ouz0jZ5Vui8llxoSq7YV7HNnw3c0Ik0E
6roLT+LUxSea8JN7roEJ5h4YPZoo8W9gD56oU6264TG33vCB76vTlVER5voQ3YL7Ej40ZtPH6mj6zvvu+M6/3Q88qKI6tfbnBXceNT2nfxlllYK3Bmtt/daA
90wssh5ec97z+MSTLPFcnc+CrovcLmjOzzzRFRPu5iyoJfx7+xeYLxdTN8wk0T+9JaJXxVO1V6PvxtHiieRmIhRhb4n8ojbvXQvb5NTo6FsoO6udyHuuSK8u
cWUQhWHb5LZFubYPDfp1y403f+hjb/7AR8/3o2iSS7XxBKOZXPwnV1vDd6WSOC3iZT+L/bkAABAASURBVH9WUSZK4XWh2fycXAff/DFPnlUpGulSZA6zOXyk
S7zIboneuAzO+q1/7m/XW+46n7uEnoVTnzPf7rYu+kRz0tfMIXY1mkpXYg4y+vA79+CzyvU6PKposvdZTV2qnL3fk+r2p9UNN+q0d1bBRFa70eNcyvzjQ6/2
zsWxwaMBb02JzgV/qe4wkpYJrFEpEd+GwXHBN9ejWuyQ5bL4NlvbfYmT6+VcZWax6zzS5Rrm2s03POmPfuKH/7Uv/Yi/81Uf8hde9LTvecnTf/jrn/q/vuR9
v/Dp9IdGydoVd2TiBU/FxFlVZkq4zj/6k4ZirIa51EN2QZVH5DOFpfyInkOfMEliamwhsbkauCwmKlHEt33Pj5z98uuVTtSnTnbdidiRmw+hrPah0YWeWtnR
aSbo2WPiSZMmyMWt4s9UN5N40vSS73v2897+bX/qLf/vv3TnH/9v7/jmP3nHf/W9b/2OP3fPi79ec0bkchbUt1LRZlOp230R66Irkuhha9L/YoSsQnDW7Fus
Cjeul3nVMopqXjRzkqqAgrBcPCmOS+5KJowlIqIu2W7SZpUuq/vm2x/1If/rF77vSz7yxifcZqRCk3o3f9BjnvCHP+n2/+izdMsNkuJGT8kFC388M6E+qoyG
XKNMfjOp1MWSDq1TbxV9NOO5Jlq66SM/QBx5Fj2WHuGBw5yv8oYQPAXRkO+7X/bP7v9Hr6izmQlpLTCeU3d6aHpOP0fdFqsnnJLne1kyGOvMCu/qYMo7PFl4
Lvgevsj1+DjELbe8/eu+5Z4XffXZ4z/AGiZK1WPf795PecEd3/rfPvi4J5GLv8Nf7qd9+LtanAvVp67s9A/mpNbg5Ba5F/4w2Ko7aqIMxvFKJl3aySHSwThq
LVHJ6Ksd3KJvsI3mlqc95kO+58U3f/CjNY+5boS/0fAkPfLTnvLB3/ki3XBtO6RuckWvZFR2ogv/qQJPKnr8d2RX6Y2JVHoGX/gU/ejmZz7ZN904kK7UqY46
e9HG7zje//Jfvfv/+Id4mow6/Hfd87rnnRx1R0mZdI7zZLEjRkzUrOKA5+hlG2zRW+OJm7JThWermtUbb3z7H/pPzj7yY0k3q2qDiLwI0NmTPujOb/1vHnj/
23mFA3S1hLLkh/dv71UpV6Spjt5kOZhkUdxoWnQ+6k6EXqanIpJLrCp06sQ+8LET+K52vuuWjVk5V0ldu2F94H/6nHVrbgyah50dTWjjz97kmz74MY//ho9n
ajDCBx7/6K/6n/PTYSoOs6zdG1eeT1jnPhTsvvVZH9TZrCeuzr1hbVzhD7yZ88hMHnzdHXd+1/9dZ2c4x59ZFJ0zhlpynbFfwdND755ZlQ7cUaa3YaKvXuyr
w0dDb+hPPXcXPugXxYaHAWJHvOeFX9pPuJ07lMUuaJq7Kl4bA/LTN91yz9f8URAOPQ6aiCcOreKdDF5OQ17emlZf5lntyr4QJWu63W1TVd1E4yK5ukxELW++
i1U0pdmVJJSec0LZVUKJxnq/r//YWz7sfXXpEWORC2V6ir7b0mNe9PRHfNQTTrk4oEmVOGv843nBj1ITXRWHKvqECd78RJhk3fysDxIOWbxyHVSK8H1Zffpu
0SVt3Kvuvv9t3/k36+57nR6SXMVnz9FPTcWqWFQlrYOZ0uAO35Wujhn24JrVKOkNjbdmx0oWO0ITnlbgiQ8+9SMeePbzombOaqatRFZkmsvz8fvgBzzl3ud/
yamfYplTQ1LVO0r447S2M3H46a3rWLXIEjXSTzBvdl7mx8pikHqJLuN7nGXhSxKKpYKPcvlUqds2fHJbj/+KZwRc+mWRV8RxA8rZbeJjXvwM6tJr2BYYHyJd
Tg/0TZfhYUbTrI4G/ugTvif3ss+Ntz/22mMf2cjlaiRuIqdM1OCJrWM1Glar3/5d/9fZ699KAhXXME6pXSvThN89oGFlcG5KGzdG7LPRMx/yoXvZ9Dz62cu+
Vprm1rgx22a/Gp4Ec6VW3/9pz2+hh+CZCN6dB+vq475P/1yWWXByj7lRl6O3eDT48M8VtujTMr6LT4/imR4wsAaSwGpaAvHDjlgESMyrwTAmhT3wRBKJKUV/
baMph0FIS00Jnm58/9s83zR16cH+pfRhYovHyVk3P+WxrOJDbvhzf+FPFeh2eigiLZw0m4+G8nGIJkoWkMHc8rEfzJZbdEsqkVTi4EI9mLPrS3z7ru//+/f9
/L+KZ8Wt6AdtQzBY0rBvEvp0isFocG14w7MXqkMkN/OBJ7djEQ0ONRoI+sfT6PHJ9UVaA2HQuJ54e5SKUtLgdCWBkeryo297VD/y0WK//MVhHBr9lR6oTtIl
f+pCbA1tiZ0yOyjQ4IUCfCXOzmEsc19itcKA2Yn2/mGs7DkdVAp2om9+Cv3puoeNtvmV2vRN1Fwr1o1PfrTmU5DtNlNGUYXywl9UmbrsTVTftS40fdJTtA5N
5nzzx3yw8h5SU6st5XNEJ9xhmKAlJkAzwff9xMvvftk/5UVXlvPdIhUv1wrfNf0csTUa6ZjPdA7muqPb5J7050r4+IxS7NrbgXdMXWhqrX6/J3Yrq0JPh00V
foWeBZ6u/vDlFDe47TzRVLeIyWuyfMyzujzYcZsdsRp8UoqTQdJtmzbt80gmjsW9qJs++TQBE6Ps2hFmNMsUtK2um574KJq77qdTThPd3abXREF7rRsez9+6
jgNzODmba6jGv3sNJut6DT61+2xugI2evVWTu2676aYPfWJny5w97bgoluuAovQQZlZPuPXgq15753f/P45DHXHX3TG14kwVp8+iiqoPPMzuc0dWo0xugzV9
Cr3ZaRhWLynDqLfnjq3HPo6rxfQjGR+NJlE8zAJPV3/qsY+3448ztfbnvrnIrjjPVGvHeHa6WuJEyL0amV3LLBGZ1BE93ycQ5+qzibK7Sse7XD2O8PYiakd2
wvvuase88uyEmN3yJBk35RHm2nYw1w0LTRX6qcwIZ4vq7GE0+HedNOij6bO2GEVw0RW46paPfUoLGg1VTJLkbul0fdTgieHrzXfd8d//DZFfnd6qhB6cCGa/
JXrePEYHHl50mNWq3QMx/OETZR+52VfwJeU69nvuedLHUZmmpUwmUYZp8UBOvP5nXetqmX52pBN34aSJM0NOqtsLzE6F80WfnSwY0efg5aPq6IIbJt2LGlpT
aSlzg+9qk0mE6XJWa8ndtXQ4XN+xwkOmXJQdzDtgnjzMQlPlI7qznaMinezVxO5Dwz179zBZBW70cQCjvOljPrjjTA3cSPKkruphYrN6Y/558/6647/7a7r7
vuM6i6c7cTxbXUnoYRLDkHbOc9+Kkro9Snqg5I59ZG2HHZnY1jNheqbW5i9HeFHHTFscFn4aHA1zssPo6qM7q1RcFp8a9HPqgVx3U9dZJb/iv1drZ12Jwr27
VzpAvdc07jt2pUZVaqCj3ok3cx++0Sh9OJFcU+lqw3lls64JbfNuaOOgMLt6xZncdIyndZo7/tTt8DhbPr4HDNOFj8712Ql68X1MNz/rabMhrgZTZzBzkeQD
U3hwy3d+19+sX33TyWdO/fBP3Z6EruGJmj5b048qTIMzpWD6ybXSJ0z5Hjc04NGrmqnGh6y9elnPKsrh6VbBM5/uTv/iAQ8GXPkxs6r0jMNKn9NJz5ROPG6s
ErvTw1E3/mqNcsfJWlJOS3NmB96M6L7hxwtMVXoqcWdWDd/oKy6zigNToEFd/2iEYmrwqWXhs/uQwx/OHl6J8ad7cBXJroqmxp/9wM+qelaDmUvjaTQ3f8Tt
uol/ggNLcVMTSyI29agubSzf/Tf+wf0//QvdmUxi+Ms4aV1Eso64+zRO00/11K2jQzV1SzONqVI7Os5lszr6Dl8TT3XDdBfKGs/0QRXyPXOzeZUQRg99NFne
/rwrih6Kk5q64B7n8YxGfL6wau6gJTRiNKlyYAfnmwivha9MvB4XV99iOiZ/9g/emoW+ss8+acIXNXTdww5BnM42pjb50xHOZ9NfbbdgTS0VblbVoleYNrXM
fqqEtvjNqkQM7spkb37WU8UVjA3OGIApLOYl+DoYS+u+n3rVPf/nP8TfKCsJD4dJMJM5NOmBKmqMBjOHLpj0tuiiLnqD16XewDCjR+ddiwivDsMqmHiumdos
8kzEyx0YrId5sNrHrNAyt4lKxD/nCO5q/I+6lc7HzkT2SERDBC/x6Ca9idfhKvhqonE0J9TUUHxNqMirvIItoUEPed3POO+rwd1Z5LCib+ROVnLLxqHgxdwH
R1olu2Cuajp89CfNgeFv/tgPmSqrG7PjmuhGuNiKtAb7wV9+/V1//m/q5GPWqTJ1g89a4DPO/8IZHn8i/RAH01uRCkZfuPECn91tS2B8KvtC4+zlQt+sRn8w
49lbE8w7gFxhzCs5uINgeKGHPLqhuw43WXX4NxjeZtrl8NGwHL47RkRrTko8bX4uDgrOWkTX4YoXahxxTw4iXlSJ2M2VAT9wE1MJzaUfO6b8Utb0x555p2r0
amXhtKv0x4KaXcH3rFYB1ScNLsHZJ7nd6L33qepr7//o9cTHijOFp0pJxI25JE/47I677/zT31/3PiD6yX0L+4i6kpAZWQ1P7OvqCg39oDGrNb0VGqtKs0BE
o+kz+MLH8GRpPE96RUPu6FndmvhPt7FkP8F0mPeYRkl86A+5isXup0UyoqXhFU/2W2VbLCbyhEJR9vV4Lo6WWEykrHQVz7tNzf7pL1EqpGsivHTit0YPeVAU
bqLTH/pu2sbF1IqbqQIeh/iD+UAka6qwivZyrTBozvXCb3xu/rgPVfzVid544saJdf/Z2//0D5y95e28GIdx49IprqlLGAcYpa43Hk3cCgTfB44meLoVEf3E
aMBTJfiSXjp61ijdzSyMcmssUWOizImqiXCGQjFR1z2uOkjGWTyqHczv9MDnMsXwqhYcQbzg17qKuceGoA8WObnEkZxjk8i1JpfKxKpo5jBnJ0K5eaOcqggu
/5zvhyo2Kjm7jQSGpy6c2Uj2UBX/fJZJG3dntbMTagXD44ImcfRo6Lqrbv44PlOg2RdiF5Z8jiTJHZx415//W/f/wq8ius4nzNS6nse9YlFj12NErXTe6TaY
nQS7apgDc7Vp+jR/Z0Vf8Yle6VdS+FaNJ7n00I2GPidKw8wZNRhePLoJD/OzfQ7/phPjKU6NalYd/eOsQwNPJ2PXD8F8fVF3xobGZv0SHr677FwZS3TGd0Nq
FB0rvLJK5uB0lgVd9+jOVgiOw2BNlc5usbBUXUvAslUVLBhTMcru8OwHZXdHw+q4kYXeOME84uYbP4p/NXc1LeT6UDTqiRvf+7d//N6f+FnuztuNXBx6/B8G
V1n008TedYfp0fd8I6FP+gnTAi9qnTSLvXT2klX2UnFrfBDiEH2PptdmRj+1yujVtlCZ3dF9cFs82p5n4KWf7vNaZJXJgiGrDn5qwavpAZ6YdNzQt8/xic8E
KdS0kP7wI3NUrQu+0n1V8quQV+URAAAQAElEQVSOfxkTU+gwPXyHF1EPedipO6G990yuxp+uUvfCH4dlU0s6nUo1OFXYT3CDmWZxNqMJpi3pxmc8RThHzlUl
DabHDrOQPPDPf/Gu7/shHz50e6rLu6YeDms0Wz8adtJnvCPDX/IRfHru6dkTlbgmzrXYaOicHbNH8Ln+smbRc+zHH9xxbpHLjjo7Eo+NAVd+PHNzskafWdGD
fKUfpwepOzwRC6KHObCzCl4PZTezI4pkmhrUS1xSNTg1bKJQss8d84Kcqz/deT0xU/LRvaAt+sBNnBz43GdjmmMnRl8xBuuED+Xp+kCDw41Pe2Jjxr2ciPIi
LgZVr3vLnX/mB9w9PiJ676upTk4iPR3OdTDW8Br9EZ3cwZqIBobJ7BiH7bn9FYetOfSO20mfdwKryfKF0vSvbCBTYs5g2k3EQ4F5vvJLdV6Pz0WHu4rTw7yr
M6DTKtZSd9wSN56ID8xq6gGJRre7aWo/hDdDXXZ1JYfvH2Ynp3sU/80FXsr3/7hd+cWN18STJ91wlYiOW/IN17IfUb2WJwb3olbFn4rk1mB1gRuMV1/WB/uR
j2Af3RgbId4HRvz2+972X3+v7rt/58aHKlVIG9HUBWvj63i6xA7NwSfroh9545rc6plP07+4x+D5UP/oW3WupxOy7K603lOL/VinKTUd0BoT88BgPeSxHsz/
H0PrvE/OaLlww6fTz667/ZtJxaEzz27TAwy5xBPPhSV0mnyNQg+Lu6SFu6T9zbQrM6KS0Ber2e3Zm+/RQx7d7G3v87Q3TTed3V577C0Wu8XBVell76cq/2K9
8UUt3s+F8lwfvDXoH3jlr45BquCdsvTWNOQ7//T31RvuwIcXzV62D9W22zuKfIKgOdfTJwXwrCt7p3+q74h/NbtjL+mtm/I+1T1wlH2hKfx1ricLfetRj6Fy
Tk6ZkqTBZImHjQfPV376jjfreh/6NP4+5zk9eboS/uj/NTgXBwqGLR40Ly6ePPFK5ziEVfTNeGDX7NZ9mpTmQQcPvOHugVeCbdL4TeT9IXY414pFfze87yO2
j85Shk5M98WugKPkhMjM4tQFpBFf6sd5j7bu/fv/4ux1b2lM+W9GyLiaJ779f/n/Pvhzv9xVqcfy+KfF8/6R8cPOYADjHz2iS/pmldzzfvYVRm+1+yTygshk
cmWr8DrvM7jpAUmdNONvHf8usPVbU+/zmMyh6SldD25RXXnsEw269HvtbW9V/KmIklkRhTK5lXnyQlTOjnaawwAjPGFeUnM0++JoXm6SzoM7rw4MNL8dvjqI
K50z7p5Dn3jiH3zzw1wcnaTdho9eu7GEtnzzhzx+fOqKP7U769HTdkXPzkfZUbJqqbgQcA6Dsu+9/44/8Zce/IXXsah9ZfS663v+7/tf9o8RWep6qM9MreLD
MrvTJKtPPBSY5JrcwdunwXh201X39FDx6c5eehhVYaDh48leeuuLXeDDao9eHQcibuj7A5+CF2VbMtPmVJ1XCWH0MA/uHJE0CepCif8QU6sVXq1QmsdgEMzD
8avpieWJF3j2AK2H8sduC8Niz0yHaNe8nx54/Z3JuvpLlxDE7JYnyc6dQ+SqH/kJH1x4tkSkLrGlin8TySFmsaKvxOh5kbpCw77IpZ/mBvraN7/1j3/Xnf/F
/3bX9//Q3X/hb93x7X/uvv/rx6LfPtbuEyVZhUP4Fvw498Sa2KxuPpqLul1lGR+L6tw94glWeJjcn8CSGwcp2C7w+FjBHj5zqDhHE2Fwsqyzp3+MlSlZ2ufC
URimyYRJvPLb7bfdIapINZ5dhT+YLFVbgklKN/vdngLDTww2oQ+NxNeXee3QhkZ3wsk/YUQ64dQwOy/0YNuq4hYElvzgQ752xCcdyNlbajMlCyrMzR/++Bse
eXNyx8doqmXnkwJJVXBlb9lnNH2qJQ2/c4nMsiu59//Mq+/9/h++5//5ibNffh3M8GU8q0zSxD71DI8PnjnvaMb/rMKf8fmk1E1XRS5Z8InjI2tjoiZ3ayST
BibK1lnmc+HD/mvv6/CMpqZulfG57ZH95LlzmGtY5n84BmcOUqPR1YfveEufncmmInuhH+ODmyAuaqkzH6JFuMC8SG73ZX61ID3nxwzzIhjfwHfEr9RmXnjx
fbhSu6IP/+Cbrv9koUuJKqIfMJMxuQoDlvSYl36Mvb/tuvCkOp5oDtw2zfeyi7MXu20cNqZb2/Sj0WtjYkcPbyUXTVV5NOMTXNXhz+hd1A1/lu8K4IM3PG8g
6kafWnKh2f5y53uS4VP9rGR1K7lVMPjwosA2OP6Ff/RoOnowEkcj1Sn37DM/p8nHv2WJKTm44fhNpIyuPHzHm73PQqaWM8/sDiF1mYP0Gz9fuqIOftTuNlET
N74cH8qzQ00HUlVzndb5u1C+61/8uq4+mkLK1CT6o0pqT0UR1XrcV/0ePeJGfNjDjvBMnIjzRLKoxWTFzrdmYniy4puuFEytwcltVUVTMMGcsXK6cvXgY3U+
HTbuS5gs4bCVD41x7vE51R2mcp+A4Z2XOA50mx7AfeHD6u48ys4kwzzikQ8+70XsujVuTM1RcT0JhoUwuu5x7ZdeQS5VOj6mFphoa+/0cGN3uFyOeF7H7FVx
1zxQzglfSl9x0Tvg00FOgl1RezHrmSMOb3vZq3X1QX8QxO082FwwU0u21203Pf5rP6HSSXYVvkXM3tJ3psn7DAb/JW2+9pTP9hWD/pRLJ1SqmWw80yf1uufM
0EvdnISZpkGbr6kSXuHFAnoH49ai7qmHVAwfTarsfvq8H6mmbvhWFbWI2398qNVJZkc1+NBPbw983kt18y2sW3TNvqJkaJ2ZmLgx8fLPtZ/8+6grmtSi22r6
V3rGS4ePJV4ldjrvfy2/xFV50m2MnpyN4yJtzNNlvrqVexd7XmD7OJs7fvQX694HdenRKI99OvCiPzk8XfqxX/Zxj/zEp132ISurVUJDmp19ip1Td9fyuX5J
1+thit7Cx6Hig174VE63GCTOE4Ph52wOzXxehI9m9LuHig+1xpPO1UV0bx5sV82pdM9Mml3EMz5gBRt9Hw5Gz9XjeNoPfuQz6rkvnPPjrNvmLIWDpMFt5WHv
5+D83n/fDT/7T7vw0fahB8mVInFGDcQiq8KZxXfOL8zsQ7dxohhtv3OeKZBLRE6ca0UPnL3t7/0SBuc/+LBOf4no1Z7+nJ2DxSzWDddu/5Nf8IinP6njY/Zm
1N1Gz5mxsxpcOW8GnM9RvuWReVmfVeOQXPT8NRtGItqJV3w6DDz+9DqaXH9oYA7+0MQTPp7m2yX+O/foE54+cZBQLrnOGk3w5pNb3vi81rnes99Wf/DTzv69
f7/RKednYst4qh3cIiqPOeOA/XvjT/943/8A3xF2P5qZEM3yniHxhHUJ43OueSi/JoWqLP1mYjXvJNooa3ao4Dt+8FXYnv90jPGH8HSzo6DJYjVRvW6+4cnf
+cW5fzDrjo9bDRYxVcBYdAVXkR0NTBXVg60rESUMEU1i3JLbk3uKm8nfn10nrOsqplZWLxxGyTU0DFVq8KmT6MHU3TG523P08DDJqovOzz7yox/84/9J33ij
lX3bzIdrgih7M8bDBMHo8uPaT/4D6Dq5sVTHHqdPRkzmux75zpCdYKfpJoDf3zgmu5uOazrrlu03/+2fP3vrvdjsH9O44NknyrxwdisezGpwKxPRtUfcdPuf
euljv+jj5hpSrjwUMR2sbFH0VoWXGjdC5tvV+KIndiMxOPJq4oGBFn2Sg//BQ07C1rBEcs8VHyyF7zzgg7VpxSe45dSauu3xN811h6FPynQ0jWcnIfrhu9un
3LPP/tyzb/kP+apBltRmGqwSJfO6yUxdwwQG6/TwHW+54af+Pr3lCurGs6nFKsppBZifdx0v6lE9yU0f/s3hORvuB8c56b6zX/vOH4vn/HY3zwRnb4Oz/5QK
E0zj7RDi3vj+f/S5H/g/fuWtv/spjj6eKj5N4y+yCyX6eU+A+dtizxq89VxPG1dy6W2NxjRx+PBa8cRpz5F/zyC34ql8Ilgbo0fb/KLnu6S74qk6+sGz0bPe
8Kzi6GO/04NqPDfuwbtWo1dX6xkf9+B3/Gf1FV/ba+7iNOmcsulHbYsdg4cGt0Fqe56DddPf+Iu67z6j7/jjaTodrP7Nnym5a3Zy2k+3UoOod43nPJrdmveT
GWP1G7/np+9/3fGvpTacJmRXaE0VKmXnU0ubF4+8tm591pOf/Ge+7IO++2sf+yUf7/e5BX6c4y/yM3F3opr5avWB+eYYDcbNfV4bc0BNRRzIJR44fTJN84kQ
/60/g9EwJ76OfakpMnhrTrwlFrxrPUxvppP4p09TfWO/z6PPnve5/Z//1/Ut367f9RGQ5ldK7HTLHCx3h8F1cLPObyILymO98dev/Z2/AZoeLuag5EbbUeLz
m8GLMyP/PLLTc/yu8RI7J5e4cjj1uv/+uHmkPWni6T3R7J+Tys55ys4VRhom0WTc8rue+H7f9FlP+9t/5AP+7Fc96T97yeO+6XmP+/pPf8zXfOpjv27i1376
o7/q0x7ztZ/xKOLXfMajfu+nPfqrPvN9fi/kZz7yKz7jUV/1nNu+4jPe5yufc9uXf+b7fOVnER/5FZ/1iC97ziO//Lm3fkniLV8C+dmJX/a8m7/4uY9I/OxH
fOnzb/qiz771Sz/npi963q1f8jk3vvR5t3zJC2586fNv/uLPveGlL7j5ixJv+uIXXnvJ5974RZ937cWfe+NLP3+9+IU3fBHx82946Rf4xZ9/7aUv8hd+/rWX
fKFf/AXrpcQXrZe+RF/4heslL+kXv2R97dfVN/5h/0f/af0Pf15f8dX1Qfm/W+PsxW755USPmGnAZwqS973EeZUQRvtx4w/8L0ybmcNPdK4ShMwzp9Dw79o5
Xspa3dTOyY1LKl7HvAs8O6yeXpv23vgD/+L+19yBIw477t0O5ioRmpY8O+c5GAflgVKZ1OZ06zM/8LbP/MhHv+R3n66MT3vM13z6o7+aS4RL4dMe89Wf8ajf
+xmPzpUB4FIgPifXx1cSn/M+X5nr47Yv/6zbvoyXXAS8fO6tX/rc23KVPPcRX8r1Afm8W774ebd+KVcJ8fk3fxHXxOfc9MWfw5Vx00s/5+YvfsFNX0ScK+OL
XnjjSz/3pi964Q0veeGNXB8vJXIpfN41rpKX5PpYL/mCXB8v+YL1khf7xV/ol7xYR3yxX/yS/qzP9id8Yn/Y71IeTCkzsMwrftk1kRl49j4xa5wugm6wiRsT
16+95sZ/8LKqXuirzbnu2CxenGn41o4s9AlvZseH5dfB0lEDx/G3gpv7R3zo2Gf9q//N3+PF7G1fDae9qT1VzK6C2dYwkpWH80xDRkX3ofZvXsCr+V8wLM6N
HCbqEGE815xjLOLQVG87qgkSkMCLDIxS+JAQanqGAWcmPMEYT5TQW0ik/25jlBjlYF4blXiEB4Nwbp72TwfC85RuSQjaOVRRPLMjyHj6TAAADwJJREFUksQi
SjkYXjzsMDd+/1/gE5AjZNqiE64MHDCaiGKq7K4S9S7yOKde+iA1Pem3iumoC1++P7/1b/38W/7vV9jpk19688XOL3abiuGng4T0IE0Ge57daj8wH97EYFj6
Z2wTBcsUwDtyNWxmR4zCiFqBtEMCTMNQciIYvukTCxksJ8KIF55cU1Dhzzs3vKTwOMx580JS+FYeDc7z/BrPlORFW0kzUCDKhulgehtGw2S/OIsHV+oN//jv
XvuJH1kyc05uvvMp/bAs9Pqt44UVLu/m2KJjPIm/9Ef+1l0/8zpwtiZ2S9870j07B08UfFTZp8LkJMSDKRH5Oa2oWeY1P83vnv4RWZODd2xn7DpFHMIwfhik
NsuNFEZZ1CkePGcAk87xbGn3vxfpr1mk/05qJ8YTLjgieO1H88SrPJHHi/nZJ00Mn1/8RX6YtKZ4wpvqYMchQbr2qp+96X/4z6U9Z3rI9+gWWn7fbZF/IaWE
sDRdxfbdhLGqfBbWPQ+++vd9//2vvZNd0b1t6jm75ZmyPRg1E6GDRBZQKpMKr+MBBhGZOyA/8eqeOLlNpP+OZ3imJiPviDlpU7d5EV7hwdHLvJAwgkhswUAQ
D3jyhAk/l1OShmcfOG8+mN+ktU4PPOGUJx1RFHZwTwwa5uDTbSYQHhy2wel8veF1N/3Jb18PnHFpwBPj0IEUeTfiRUEciTkP057ebVi0Xbg98Ka7X/21//vZ
3Q+Y3eZsKMhExFMYgRkzUWzQOvg8kaye44Cdn7xApek2WuEpIYRhMWucU5PFdUY8TlGSTzzOJhVpnsKPCLp5gTVxn8fgLJIN43HQuRA51amld9Q/UtYoRlI0
PO2fzhM8z+mTV6AjUkVtnIkk6XBwcPueu2/6L7/Vd9/JXVlQ1RqeqI6UOby7MH+tNF7sXDz6AoehKsxvhafT4t8GdPcr3vBL3/jXGZUvdi7jnw3x2w5PJbB0
8FYeea/kef+mn/COqIfrjSfCcpYwOybXVG0Zz8mdED65vKDuxBQekSbBJkGDBcQuUW300Hsx8ZzhjMWj+Y2GZ4yk0SiPlmE6UALR1zy355WVR2KHQWeuj84a
Uxzckm/80//x+vVf4e9V8ai893JSeHUj3Zhuz3EYemAVPfGEfyP8oipeO2osN74cf4s8O8Htjh959Su/+C8++Ja7wXRm9hPfPJkpMHfl4QT64JkZ8aL5nR8Y
nonNMojYPO2TOKJgHKyJbWahiR2GYjDZLzYaJvNCxDKLUDseDH1qoPBsiT67Se3WKXKdbSZR4ZNg1nsYzaOJ3tYTeckP1xMLO5K6mR2TO9dEeFNd7bffedN3
/IFrP/NPuli1uDKOKs6OLmFdwr6E31V+0QE5idOB0nvrwNP3gXVJ867zfJe27/wnr3n55/+Fe1/9xtmtnFoa3GLu/A6jxM0k8nJ+wDwTmQUgIhxOc5FxaCJ8
Zse5Hgz9d/RhgnnBiQopjHh0y+NpcqXEYYDDE1jw5BIlGflImInhmU3i8MH8Zrl1euAJpzzpiIpncLrlBWtxAynMYOY8iu71ml+68du+4dovvLy7lJ22UrGF
i/qE0Z9j2HP8m+S5c8QlnTU9gXUJD/Nu4qv4fPF9v/a2V7z4u+/4kVdNFWqlb/N8qQobDnPqxYY4/eRF84LZKRgYB3FaaoRZm6n5iFw8Mgsick20zQtihirg
8COCabHaobp5ggFnkScY4zk8wVRsec6JiMjIh9GOPCmUUQGIpAXkd6BZFg4ocQPNa1FF7eFTRbr2T//RDd/xB9cbX58ZsvNmkhREo95ZvfHEA8u4Hfg3yec7
x4XL9nrPxVwfOnv7vb/073zfr3/XP5idT99qZyLiwW4n8kxfQE6UePrpgzd7D4bvjRMFe5pah+/ezI7NOoyoFcjwIPBvGHUwyTJ8088JywcjFjy53meZGOWk
co1KwwjN2InHgUENz9P+wQG3wW0lzfOCmKswVwYsvemGv/5Xrv2J71j33tdML1cGelp7j0c64a8VOkjf9CR2wvDeo7GKKvy73mv/1A+/8ku/++6fek0KZhbZ
LfOiJ6Zk+YSbl/MDwzOxswhEQaRbTuKIIDl4x3bGDj54MmAY7UR4lnHbkUVp7MVy2tqTQQ4Pluizx5Mk5InwnSR4Qcn8Lziehtk/zROv8hQRr/Iz1xOe6W5+
g8mHb1rQK372hm//Rn/v/4yWe4bYV/dvZ+TfOVKPAdjZD7Xf47jass7qrn/yK6/6ku/+5W/4K/f8PP9KxkRgE5kF7xBlUk3U8QCDiPQJyI8JjZsYrdE3DuD2
zPFgkDc6tnXwGiXSvB8UvYxIMnjHFgyQeMAj10aUxR6ePk2tlE/njg0LvCaG0X4kqaU8naIo5jA9MWiY8OsXX73+8++44Tu+ya/8+YXpvKPYgE2B1kT7PY4X
vVCVeDEpemTrQ01o4ntEw56lO374Fa980Z9/zR/9gQde8xYqmWIt8z8mPJEhwB0/edFgTkXBwDkDBqWGyBqn1WB4YhqHj+7Es78wSPOEDcktQxPB0ijFoyUI
Yq4n3HKf0LmwWQxjnqkIL1CewqjFo2HMs3ju1ukxCJ7n9AkNSnztr63/9k/6j/1B/9Q/5nMEJvcMnib3t/mM5uKg9t5JwHW/u+frSF6+m/guvPir7I6/9c9f
/rw/8wtf+v/59e/8oXt++jWd/5sJZsci0yeefjKj8L6YdW88EZarAWbH5JrDanEZzGTD8CI2WPK0r4MsC540TYLNRQFDsoDwiWqjh96LiecMZywezW80PGMk
jUZ5tAzTgRIo1nlus9mf+5f+K3/R3/ZN177x6/X3fpj/XkJFoaVDPeyDtfc4v04V6PZh673nea4P7gNM4azv/qevecOf/ZFf+PL/6eWf+Cd+5Zv/8pv+5x99
6//xk2//4Z+755/+8gO/9Mazt96tmWaCREzH+ySOmHk6WBM5OZiJHYbzcDYURhqGulCJLELtyJGSwAHtCD9X1b5/IAnNqnzBtMVCGBbMcw8DyU/z6yzf+fb+
1V/Rz/9c/8SP62U/2N//V/Vf/1f9e79E//636q9+r1758n23mOuYFH4mi+frf347+Py1Qt3phv1nE4PZ4Dn+beG5Pmr+Qpv44J333Pl3fvbX/9T/87r/119/
zR/6i//qq/+nV3/+n3r1p/8XL3/mt7/yWd/xio/546/6uG9/1cd+2y/87j/+6o/7Y7/4ewB/7Jc//tt+8fd8yy9/4h/7pY//I6/5JMAf+ZVP/qP/6pO++Vc/
5Y++5pO/6dc+9Zt/5VP+8Gs/7Zt+9VP/0Os+/d/7tU/7Q7/+mX/otZ/+B17/nG/89c/4A2/4rD/4+s/8d9/43H/3Dc/5/W/67N//xs/6t9/8vG9403P/7bc+
/99582f/vjs+5+vf8ryvfdsLft9bn/81d77g6+74nK9+++d+zds+56vueuFX3fmCr7z7hb/37S/48rs/7yvv+twvu/fzv/zuF37JvZ//pfe88Ivv+4Ivuffz
Xnr/53/R/Z/3kgdeBPjCB7/gxQ98xVfWH/zGB7/12/pP/Jdn//2f0fd+T/2Dv+e77+GacHvulwKfTkRzFr8t8+fK7fMTP+rm6w4d8OaBIP7OYuZCD3zK5n3B
VWI+cGpZ8Nzi+BsHDEWEQcO3WnOfQMnedjwrj57V+GxskgqHnQV/OMCf1QWud4C3BmfFB+f4JLePWk6HwaNpvnEj2v0QwThMLrWmZ+299KzST3L71Dn6HueJ
mvg7ci7cOTSdSeyw9TuPSxlOtaSuZppVmRRxY5brrNHAnLA3Rp/+q+EHu8/6Oh/4+OxTPFNwxS28OPuNxZVUlzVnvZ2XhXJ7hjnrqUUYnhni5vigoSs0RJaJ
qXXo2ZfrrNkFbvBE9I2ZRURPJJf4O4hpbLpRYnptmnzvwExZYqZ8a9hzDB4mJ3daBTPZdD4MGD3XxGbYDIxbOICJ8Oc+B2aV3Inkshp9ZRDBUzG5lbPEAbw9
iQeWgjsRz1QfTG/ot9vG6K/37NkjDs1loFwN7zWYO0f2TD/ZlS7hvoR/p3h6aForJtvcgWe0/Ncg/mt1mK7gqrzZiEyZOzNyssTVUHxWaxj07I5DIBb3g3hm
d91nMGjihgP+o++JGp+uM05XME2gFtaJhb5DsRos7az4n+OezifCUwURPc9eJjfKdMIznUARD9y/8/zicqUn8a1bzIxfIvvt9yq+usTMiuiNie4TLk4r2M0F
EJxzstCIfTUMh5LczRO13Vqck5RccSnVodFehQqj6DvL4fvQcM+vJh8+p1hNFeM2fHAVq+nBcuFz6gfl+LREv/1eNed07ItrgH8hVR7sk6fml8U8IeEFg5lI
eO/gmTKt8mnNaRVnIMbP9HMqUhfnxAmd0e6Bz/L/Ng6s0W8+ET56oBvMVJKkE2YCw0cDVhfXBBHs4OipBQPPxYO7kzv6nPn/nx2z21IYBoHwsO//yoX9hiSt
P3u3F9aq50jHKaFhQFpN9lZK6t/+XCdLrM4EGrgp+MwCEyIpjibOoXPvx5PDe43epW2x7XtGzZyLd4WQEcWHZfubd2i+Md/gypoWJqmWaltMr+Ks4Mm6PdV2
rFLzA0871m4d58ZzxUxUwnNaX/HYj9L4XtVn5nQ6+5mDfNy56EW/oFTbantqHsVdg8Ro1hIspTuAe7wTgofA8qFt86KKJJrpcVGZKODJL/ikY3Lx7ZPY2mPu
cXLwGRGOidNgNkdTpjoakdVKvoGeT/v0rxXvniSqSNA5LPxefCVPoMKKWQ4etWHeN6Z+t3wMvihiBv7bXLtjemX3IWaUI4fs7zjLXyMO/Mb9K+wpPtAZNNF7
66kqnp3JxrkLjXjbFkfebTlyln7BTvw3L16HT7wwTnWdinpGgdlJFrdPcFDL4h3p3ymc5f+McB/gA68dN798WMVTJLasV9ABUoAlBORaWPoguJ7gxevAr9RB
/62XJwdZBXmKDHVBXMwGdXVvrNQ9IfPg3ecBj6nD2WrPYUU3OCb9cWXdxOTwN4ZsuzMmZk48MOPshfjsjKh9qcC2685y4M4XH3dD+3+OPp3pj5iEVQrmpNQ4
fLuUGn/5T9aB5qiIbgdGpIw9LReW+0Z8c8Ldw9mJv/zQ5No60BwkWNScA5bOeLBffmjygTr8AgAA///iXwf1AAAABklEQVQDABQGkxrKmve3AAAAAElFTkSu
QmCC
''')


def home_profile():
    """A configuration profile holding only the Home Screen icon. Its link starts "turbograb" in a-Shell."""
    scheme = 'ashellmini' if 'mini' in os.environ.get('APPNAME', '').lower() else 'ashellplus'
    ident = 'local.turbograb.home'

    def uid(name):
        return str(uuid.uuid5(uuid.NAMESPACE_DNS, name)).upper()
    clip = {
        'PayloadType': 'com.apple.webClip.managed', 'PayloadVersion': 1, 'PayloadIdentifier': ident + '.icon',
        'PayloadUUID': uid(ident + '.icon'), 'PayloadDisplayName': 'TurboGrab icon', 'Label': 'TurboGrab',
        'URL': f'{scheme}://turbograb', 'Icon': ICON, 'IsRemovable': True, 'Precomposed': True, 'FullScreen': True,
    }
    return plistlib.dumps({
        'PayloadType': 'Configuration', 'PayloadVersion': 1, 'PayloadIdentifier': ident, 'PayloadUUID': uid(ident),
        'PayloadDisplayName': 'TurboGrab', 'PayloadDescription': 'Adds the TurboGrab icon to your Home Screen. It changes nothing else.',
        'PayloadContent': [clip],
    })


def install_command():
    """Copy this file to where a-Shell looks for commands, so the icon can start it."""
    me, target = os.path.abspath(__file__), os.path.expanduser('~/Documents/bin/turbograb')
    if me == target:
        return
    try:
        os.makedirs(os.path.dirname(target), exist_ok=True)
        with open(me, 'rb') as f:
            code = f.read()
        with open(target + '.new', 'wb') as f:
            f.write(code)
        os.chmod(target + '.new', 0o755)
        os.replace(target + '.new', target)
    except OSError as e:
        print(f'Could not install the turbograb command: {e}')


# ------------------------------------------------------------------- web page

PAGE = r'''<!doctype html>
<html lang="en"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1,viewport-fit=cover">
<title>TurboGrab</title>
<style>
:root{color-scheme:light dark;--bg:#f3f4f1;--card:#fff;--ink:#15201b;--dim:#5d6a63;--line:#dde1db;--go:#0b7a4b;--on:#fff;--bad:#b3261e}
@media(prefers-color-scheme:dark){:root{--bg:#0e1512;--card:#18211d;--ink:#eaf1ed;--dim:#98a69f;--line:#2a3630;--go:#3ddc91;--on:#06281a;--bad:#ff8a80}}
*{box-sizing:border-box}[hidden]{display:none!important}
body{margin:0;background:var(--bg);color:var(--ink);font:17px/1.4 -apple-system,system-ui,sans-serif;-webkit-text-size-adjust:100%}
main{max-width:620px;margin:auto;padding:calc(env(safe-area-inset-top) + 20px) 16px calc(env(safe-area-inset-bottom) + 32px)}
h1{font-size:28px;letter-spacing:-.02em;margin:0 0 16px}
button{font:inherit;font-weight:600;color:inherit;border:1px solid var(--line);background:var(--card);border-radius:12px;min-height:44px;padding:0 14px;touch-action:manipulation}
button:active{opacity:.6}:focus-visible{outline:3px solid var(--go);outline-offset:2px}
.go{background:var(--go);border-color:var(--go);color:var(--on)}
input[type=text]{width:100%;font:inherit;color:inherit;background:var(--card);border:1px solid var(--line);border-radius:12px;height:50px;padding:0 14px}
fieldset{border:0;padding:0;margin:12px 0;display:flex;gap:6px}
fieldset label{flex:1;position:relative}
fieldset input{position:absolute;opacity:0;inset:0;width:100%;height:100%;margin:0}
fieldset span{display:grid;place-items:center;height:44px;border:1px solid var(--line);border-radius:12px;font-size:15px;color:var(--dim)}
fieldset input:checked+span{border-color:var(--go);box-shadow:inset 0 0 0 1px var(--go);color:var(--ink);font-weight:600}
fieldset input:focus-visible+span{outline:3px solid var(--go);outline-offset:2px}
#add{width:100%;height:52px;font-size:18px}#all{width:100%;margin-top:8px}li select{width:100%;margin-top:12px;color:var(--ink);background:var(--bg)}
#msg{color:var(--bad);margin:10px 0 0;min-height:0}
#list{list-style:none;margin:24px 0 0;padding:0;display:grid;gap:12px}
#list li{background:var(--card);border:1px solid var(--line);border-radius:16px;padding:14px}
.t{font-weight:600;overflow-wrap:anywhere;display:-webkit-box;-webkit-line-clamp:2;-webkit-box-orient:vertical;overflow:hidden}
.s{color:var(--dim);font-size:15px;font-variant-numeric:tabular-nums;margin-top:4px;overflow-wrap:anywhere}
.s.bad{color:var(--bad)}
.bar{height:6px;border-radius:3px;background:var(--line);overflow:hidden;margin:12px 0 0}
.bar i{display:block;height:100%;width:0;background:var(--go);transition:width .3s linear}
.acts{display:flex;gap:8px;margin-top:12px}.acts button{flex:1}
video{width:100%;max-height:60vh;border-radius:10px;margin-top:12px;background:#000}
section{margin-top:24px;border-top:1px solid var(--line);padding-top:20px}h2{font-size:19px;margin:0}ol{padding-left:22px;margin:10px 0}section li{all:revert;margin:6px 0}section p{color:var(--dim);font-size:15px}
.q{margin-top:10px}.acts{flex-wrap:wrap}.acts button{min-width:30%}select{font:inherit;color:inherit;background:var(--card);border:1px solid var(--line);border-radius:12px;min-height:44px;padding:0 10px}.set input{width:26px;height:26px;accent-color:var(--go);flex:none}.set{min-height:44px;display:flex;justify-content:space-between;align-items:center;gap:12px;margin-top:24px;color:var(--dim);font-size:15px}
.empty{color:var(--dim);margin-top:24px}
@media(prefers-reduced-motion:reduce){.bar i{transition:none}}
</style></head><body><main>
<h1>TurboGrab</h1>
<form id="f">
<input id="u" type="text" inputmode="url" autocapitalize="off" autocorrect="off" spellcheck="false" placeholder="Copy a link, then tap below" aria-label="Link">
<fieldset aria-label="Quality">
<label><input type="radio" name="q" value="best" checked><span>Best</span></label>
<label><input type="radio" name="q" value="1080"><span>1080</span></label>
<label><input type="radio" name="q" value="720"><span>720</span></label>
<label><input type="radio" name="q" value="480"><span>480</span></label>
<label><input type="radio" name="q" value="audio"><span>Audio</span></label>
</fieldset>
<button class="go" id="add">Paste and download</button>
<button type="button" id="all">Show all qualities</button>
<p id="msg" role="alert"></p>
</form>
<ul id="list"></ul>
<label class="set">Ask before downloads larger than <select id="ask"><option value="0.2">200 MB</option><option value="0.5">500 MB</option><option value="1">1 GB</option><option value="2">2 GB</option><option value="5">5 GB</option><option value="0">Never ask</option></select></label>
<label class="set">Keep a copy of videos in Files <input type="checkbox" id="keep"></label>
<section id="home" hidden><h2>Put TurboGrab on your Home Screen</h2>
<ol><li>Tap the button. Safari opens and asks about a profile: tap <b>Allow</b>.</li>
<li>Open <b>Settings</b>, tap <b>Profile Downloaded</b> at the top, then <b>Install</b>.</li></ol>
<p>The profile holds only this icon. iOS calls it "Not Signed" because it was made on your own iPhone.</p>
<button class="go" id="addhome">Add to Home Screen</button> <button id="nohome">Hide</button></section>
<p class="empty" id="empty">Works with TikTok, Instagram, YouTube, X, Facebook and many more, and with links to files such as ZIP, RAR and PDF. Finished videos go to Photos. Everything else is in Files, under a-Shell › TurboGrab.</p>
</main><script>
const $=s=>document.querySelector(s),rows=new Map();
const size=n=>n>=1e9?(n/1e9).toFixed(2)+' GB':n>=1e6?(n/1e6).toFixed(1)+' MB':Math.round(n/1e3)+' KB';
const time=s=>s>=3600?Math.floor(s/3600)+' h '+Math.floor(s%3600/60)+' min':s>=60?Math.floor(s/60)+' min '+Math.floor(s%60)+' s':Math.ceil(s)+' s';
async function api(path,body){
  let r;
  try{r=await fetch(path,body===undefined?{}:{method:'POST',headers:{'X-TurboGrab':'1','Content-Type':'application/json'},body:JSON.stringify(body)})}
  catch{throw Error('TurboGrab has stopped. Go back to a-Shell and run it again.')}
  const j=await r.json();if(!r.ok)throw Error(j.error);return j}
const say=t=>{$('#msg').textContent=t||''};
function el(tag,cls,text){const e=document.createElement(tag);if(cls)e.className=cls;if(text)e.textContent=text;return e}
const act=(id,a)=>api('/api/jobs/'+id+'/'+a,{}).then(refresh).catch(e=>say(e.message));
function make(j){
  const li=el('li'),o={li,t:el('div','t'),s:el('div','s'),bar:el('div','bar'),i:el('i'),acts:el('div','acts'),state:''};
  o.s.setAttribute('role','status');o.bar.append(o.i);li.append(o.t,o.s,o.bar,o.acts);$('#list').prepend(li);rows.set(j.id,o);return o}
function buttons(o,j){
  const b=(text,fn,cls)=>{const x=el('button',cls,text);x.onclick=fn;o.acts.append(x)};
  o.acts.replaceChildren();
  if(j.state==='downloading')b('Pause',()=>act(j.id,'pause'));
  if(j.state==='paused')b('Resume',()=>act(j.id,'resume'),'go');
  if(j.state==='failed')b(j.kept?'Continue':'Try again',()=>act(j.id,'retry'),'go');
  if(j.state==='asking'&&j.options.length)b('Download',()=>act(j.id,'pick'+o.sel.value),'go');
  if(j.state==='asking')j.choices.forEach((c,i)=>b(c.text,()=>act(j.id,c.do),i?'':'go'));
  if(j.state==='ready'){
    if(j.offer==='convert')b('Convert for Photos',()=>act(j.id,'convert'),'go');
    if(j.offer==='other')b('Get a version for Photos',()=>act(j.id,'other'),'go');
    if(j.name)b('Share',()=>act(j.id,'share'));
    if(j.name&&/\.(mp4|mov|m4v|m4a|mp3)$/i.test(j.name))b('Play',()=>{
      const old=o.li.querySelector('video');if(old)return old.remove();
      const v=el('video');v.controls=v.autoplay=true;v.playsInline=true;v.src='/file/'+j.id;o.li.append(v)});
  }
  b(j.state==='ready'||j.state==='failed'?'Clear':'Cancel',()=>act(j.id,'cancel'))}
function draw(j){
  const o=rows.get(j.id)||make(j);
  if(o.t.textContent!==j.title)o.t.textContent=j.title;
  const of=j.total>j.done?size(j.done)+' of '+size(j.total):size(j.done);
  const left=j.speed&&j.total>j.done?' · '+time((j.total-j.done)/j.speed)+' left':'';
  const text={waiting:'Waiting for other downloads',finding:'Finding the video…'+(j.wait>2?' '+j.wait+' s':'')+(j.step?' · '+j.step:''),downloading:j.step?of+' · '+j.step:of+(j.total>j.done?'':' · total size not known')+(j.speed?' · '+size(j.speed)+'/s':'')+left,asking:j.question,
    paused:'Paused · '+of,finishing:(j.step||'Finishing')+(j.percent!=null?' '+j.percent+'%':'…'),ready:'Done · '+size(j.done)+(j.note?' · '+j.note:''),failed:j.error}[j.state]||'';
  if(o.s.textContent!==text)o.s.textContent=text;
  o.s.classList.toggle('bad',j.state==='failed');
  o.bar.hidden=['ready','failed','asking'].includes(j.state);
  // Never full before the file has been checked.
  o.i.style.width=(j.state==='finishing'?(j.percent==null?99:j.percent):j.total?Math.min(99,100*j.done/j.total):0)+'%';
  if(j.options.length&&!o.sel){o.sel=el('select');o.sel.setAttribute('aria-label','Quality');j.options.forEach((t,i)=>{const x=el('option','',t);x.value=i;o.sel.append(x)});o.li.insertBefore(o.sel,o.acts)}
  if(!j.options.length&&o.sel){o.sel.remove();o.sel=null}
  const key=j.state+(j.offer||'')+(j.kept?1:0);if(o.state!==key){o.state=key;buttons(o,j)}}
async function refresh(){
  const list=await api('/api/jobs'),ids=new Set(list.map(j=>j.id));
  for(const[id,o]of rows)if(!ids.has(id)){o.li.remove();rows.delete(id)}
  list.forEach(draw);$('#empty').hidden=list.length>0}
let lost=false;
(async function loop(){try{await refresh();if(lost)say('');lost=false}catch(e){lost=true;say(e.message)}setTimeout(loop,500)})();
const label=()=>{$('#add').textContent=$('#u').value.trim()?'Download':'Paste and download'};
$('#u').oninput=label;
const send=async all=>{say('');
  let link=$('#u').value.trim();
  if(!link){
    try{link=await navigator.clipboard.readText()}catch{}
    if(!link){$('#u').focus();return say('Paste the link in the box, then tap Download.')}}
  try{await api('/api/jobs',{url:link,quality:all?'choose':document.querySelector('[name=q]:checked').value});$('#u').value='';label();$('#u').blur();await refresh()}
  catch(x){say(x.message)}};
$('#f').onsubmit=e=>{e.preventDefault();send(false)};
$('#all').onclick=()=>send(true);
api('/api/settings').then(s=>{$('#ask').value=String(s.ask_above_gb);$('#keep').checked=s.keep_copy}).catch(()=>{});
$('#keep').onchange=()=>api('/api/settings',{keep_copy:$('#keep').checked}).catch(e=>say(e.message));
$('#ask').onchange=()=>api('/api/settings',{ask_above_gb:+$('#ask').value}).catch(e=>say(e.message));
api('/api/home').then(h=>{$('#home').hidden=!h.offer}).catch(()=>{});
$('#addhome').onclick=()=>api('/api/home/add',{}).catch(e=>say(e.message));
$('#nohome').onclick=()=>{$('#home').hidden=true;api('/api/home/hide',{}).catch(()=>{})};
</script></body></html>'''


def make_server(app, port):
    hidden = os.path.join(app.folder, '.home-hidden-3')

    class Handler(http.server.BaseHTTPRequestHandler):
        protocol_version = 'HTTP/1.1'

        def log_message(self, *args):
            pass

        def send(self, status, body, kind='application/json'):
            data = body if isinstance(body, bytes) else body.encode() if isinstance(body, str) else json.dumps(body).encode()
            self.send_response(status)
            self.send_header('Content-Type', kind)
            self.send_header('Content-Length', str(len(data)))
            self.send_header('Cache-Control', 'no-store')
            self.end_headers()
            self.wfile.write(data)

        def local(self):
            """Other websites must not be able to reach the app through the browser."""
            host = (self.headers.get('Host') or '').rsplit(':', 1)[0]
            if host in ('127.0.0.1', 'localhost'):
                return True
            self.close_connection = True
            self.send(403, {'error': 'Forbidden'})
            return False

        def do_GET(self):
            if not self.local():
                return
            if self.path == '/':
                self.send(200, PAGE, 'text/html; charset=utf-8')
            elif self.path == '/api/jobs':
                with app.lock:
                    jobs = list(app.jobs.values())
                self.send(200, [j.view() for j in jobs])
            elif self.path == '/api/settings':
                self.send(200, app.settings)
            elif self.path == '/api/home':
                self.send(200, {'offer': in_ashell() and not os.path.exists(hidden)})
            elif self.path == '/TurboGrab.mobileconfig':
                self.send(200, home_profile(), 'application/x-apple-aspen-config')
            elif self.path.startswith('/file/'):
                self.file(app.jobs.get(self.path[6:]))
            else:
                self.send(404, {'error': 'Not found'})

        def file(self, job):
            if not job or not job.path or not os.path.exists(job.path):
                return self.send(404, {'error': 'The file is gone.'})
            size = os.path.getsize(job.path)
            start, end = 0, size - 1
            m = re.fullmatch(r'bytes=(\d*)-(\d*)', self.headers.get('Range') or '')
            if m and m[1]:
                start, end = int(m[1]), min(end, int(m[2] or end))
            elif m and m[2]:
                start = max(0, size - int(m[2]))
            if start > end:
                return self.send(416, {'error': 'Bad range'})
            self.send_response(206 if m else 200)
            self.send_header('Content-Type', mimetypes.guess_type(job.path)[0] or 'application/octet-stream')
            self.send_header('Accept-Ranges', 'bytes')
            self.send_header('Content-Length', str(end - start + 1))
            if m:
                self.send_header('Content-Range', f'bytes {start}-{end}/{size}')
            self.end_headers()
            left = end - start + 1
            try:
                with open(job.path, 'rb') as f:
                    f.seek(start)
                    while left:
                        data = f.read(min(MIB, left))
                        if not data:
                            break
                        self.wfile.write(data)
                        left -= len(data)
            except OSError:
                self.close_connection = True  # the player closed the connection

        def do_POST(self):
            if not self.local():
                return
            length = int(self.headers.get('Content-Length') or 0)
            # Browsers do not let other sites send this header without asking us first.
            if self.headers.get('X-TurboGrab') != '1' or not 0 <= length <= 20000:
                self.close_connection = True
                return self.send(403, {'error': 'Forbidden'})
            try:
                body = json.loads(self.rfile.read(length) or b'{}')
                m = re.fullmatch(r'/api/jobs/(\w+)/(\w+)', self.path)
                if self.path == '/api/jobs':
                    self.send(200, app.add(str(body.get('url') or ''), str(body.get('quality') or 'best')).view())
                elif self.path == '/api/settings':
                    app.change_settings(body)
                    self.send(200, app.settings)
                elif self.path == '/api/home/add':
                    app.phone.stay_awake(25)  # Safari fetches the profile while a-Shell is behind it
                    url = f'http://127.0.0.1:{self.server.server_address[1]}/TurboGrab.mobileconfig'
                    app.work.put((None, lambda _: os.system(f'openurl {url}')))
                    self.send(200, {})
                elif self.path == '/api/home/hide':
                    open(hidden, 'w').close()
                    self.send(200, {})
                elif m:
                    job = app.jobs.get(m[1])
                    if not job:
                        raise UserError('This download is gone.')
                    app.act(job, m[2])
                    self.send(200, {})
                else:
                    self.send(404, {'error': 'Not found'})
            except UserError as e:
                self.send(422, {'error': str(e)})
            except (ValueError, AttributeError):
                self.send(400, {'error': 'Bad request'})

    class Server(http.server.ThreadingHTTPServer):
        daemon_threads = True
        allow_reuse_address = sys.platform != 'win32'  # needed to open the page again right after a sleep

        def handle_error(self, request, client_address):
            pass  # browsers drop connections all the time

    for p in range(port, port + 10):
        try:
            return Server(('127.0.0.1', p), Handler)
        except OSError:
            if p == port + 9:
                raise


class Page:
    """Serves the web page, and opens its door again if iOS closed it while a-Shell was asleep."""

    def __init__(self, app, port):
        self.app = app
        self.lock = threading.Lock()
        self._open(port)
        app.on_wake.append(self.check)

    def _open(self, port):
        self.server = make_server(self.app, port)
        self.port = self.server.server_address[1]
        threading.Thread(target=self.server.serve_forever, daemon=True).start()

    def check(self):
        with self.lock:
            conn = http.client.HTTPConnection('127.0.0.1', self.port, timeout=2)
            try:
                conn.request('GET', '/api/settings')
                conn.getresponse().read()
            except (OSError, http.client.HTTPException):
                try:
                    self.server.server_close()
                except OSError:
                    pass
                self._open(self.port)
            finally:
                conn.close()


# --------------------------------------------------------------- command line

def update(folder, force=False):
    """Sites change often and yt-dlp follows, so refresh it once a week."""
    stamp = os.path.join(folder, '.updated')
    try:
        import yt_dlp  # noqa: F401
        installed = True
    except ImportError:
        installed = False
    if installed and not force:
        try:
            if time.time() - os.path.getmtime(stamp) < 7 * 86400:
                return
        except OSError:
            pass
    print('Updating site support, this takes a minute...' if installed else 'First start: installing site support...', flush=True)
    failed = os.system(f'python3 -m pip install -q --upgrade {PACKAGES}')
    if failed:
        print('The update did not work.' + ('' if installed else f' Run this yourself:\n  pip install -U {PACKAGES}'))
    os.makedirs(folder, exist_ok=True)
    with open(stamp, 'w'):  # even after a failure, so being offline does not slow every start
        pass
    if not installed or force:
        for name in [m for m in sys.modules if m.split('.')[0] == 'yt_dlp']:
            del sys.modules[name]
        import importlib
        importlib.invalidate_caches()


def human(n):
    return f'{n / 1e9:.2f} GB' if n >= 1e9 else f'{n / 1e6:.0f} MB' if n >= 1e8 else f'{n / 1e6:.1f} MB'


def ask_in_terminal(app, job, yes):
    choices = job.choices or [{'do': f'pick{i}', 'text': o[0]} for i, o in enumerate(job.options)]
    if yes or not sys.stdin.isatty():
        pick_ = next((c for c in choices if c['do'] == 'go'), choices[0])
    else:
        print(f'\r{job.question}')
        for i, c in enumerate(choices, 1):
            print(f'  {i}. {c["text"]}')
        answer = input('Type a number, or just Enter to cancel: ').strip()
        if not answer.isdigit() or not 0 < int(answer) <= len(choices):
            return app.act(job, 'cancel')
        pick_ = choices[int(answer) - 1]
    app.act(job, pick_['do'])


def run_once(app, text, quality, yes=False):
    app.add(text, quality)
    failed, seen, told = False, set(), {}
    while True:
        app.step(0.2)
        jobs = list(app.jobs.values())
        for j in jobs:
            v = j.view()
            if v['state'] == 'asking':
                ask_in_terminal(app, j, yes)
            elif v['state'] == 'finishing' and told.get(j.id) != v['step']:
                told[j.id] = v['step']
                print(f"\r{v['step']}...            ", flush=True)
            elif v['state'] == 'downloading':
                pct = f"{min(99, 100 * v['done'] // v['total']):3d}%" if v['total'] else ''
                print(f"\r{pct} {human(v['done'])}  {human(v['speed'])}/s   ", end='', flush=True)
            elif v['state'] in ('ready', 'failed') and j.id not in seen:
                seen.add(j.id)
                failed |= v['state'] == 'failed'
                print(f"\r{j.error}" if v['state'] == 'failed' else (f'\rSaved: {j.path}' if j.path else '\rDone') + (f'\n{j.note}' if j.note else ''), flush=True)
        if len(seen) >= len(app.jobs) and app.work.empty() and app.long_work.empty():
            return jobs, failed


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('link', nargs='*')
    ap.add_argument('-q', '--quality', choices=QUALITIES, default='best')
    ap.add_argument('-c', '--connections', type=int, default=16)
    ap.add_argument('-o', '--folder', default=default_folder())
    ap.add_argument('--port', type=int, default=8765)
    ap.add_argument('-y', '--yes', action='store_true', help='do not ask before large downloads')
    ap.add_argument('--update', action='store_true')
    ap.add_argument('--no-update', action='store_true')
    a = ap.parse_args(argv)
    folder = os.path.abspath(a.folder)
    socket.getaddrinfo = fast_getaddrinfo
    if in_ashell():
        install_command()
    if a.update or not a.no_update:
        update(folder, a.update)
        if a.update and not a.link:
            return 0
    try:
        app = App(folder, max(1, min(32, a.connections)), restore=not a.link)
    except ImportError:
        print(f'yt-dlp is missing. Run:  pip install -U {PACKAGES}')
        return 1
    try:
        if a.link:
            jobs, failed = run_once(app, ' '.join(a.link), a.quality, a.yes)
            for j in jobs:
                if j.path and j.photos != 'saved':
                    app.share(j)
            return int(failed)
        url = f'http://127.0.0.1:{Page(app, a.port).port}/'
        print(f'TurboGrab is running at {url}\nKeep a-Shell open while it downloads. Press Ctrl-C to stop.', flush=True)
        if in_ashell():
            os.system(f'internalbrowser {url}')
        while True:
            app.step()
    except UserError as e:
        print(e)
        return 1
    except KeyboardInterrupt:
        print('\nStopped.')
        return 0


if __name__ == '__main__':
    sys.exit(main())