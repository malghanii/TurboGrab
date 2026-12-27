# TurboGrab
A fast video downloader that runs entirely on your iPhone, inside the free app a-Shell. No server, no account, no computer.

• Works with TikTok, Instagram, YouTube, X, Facebook, Vimeo, Dailymotion, Pinterest, LinkedIn, Twitch, Bluesky and the many other sites yt-dlp supports, and with direct links to files: ZIP, RAR, 7Z, PDF, EPUB, Office documents, images, text and so on.
• Downloads over up to 16 connections at once. When a connection finishes early it takes over part of the slowest one's work.
• Continues after the phone was locked, the connection was lost or a-Shell was closed. Finished parts are kept and checked first.
• Every file is checked before it is called done. What Photos cannot play is converted to H.264.
• Up to 3 downloads at a time, none of them waits for another.

Install (once)

1. Install a-Shell from the App Store. The smaller a-Shell mini may work too, but it is untested.
2. Save turbograb.py in the Files app, go to that folder in a-Shell (pickFolder lets you choose it) and type:

python3 turbograb.py

The first start installs yt-dlp, which takes about a minute. Then the TurboGrab page opens.
3. On that page tap Add to Home Screen, then Allow in Safari. Open Settings › Profile Downloaded › Install.

The profile contains one thing: the icon, whose link starts TurboGrab in a-Shell. iOS shows "Not Signed" because it was made on your own iPhone. To remove it, delete the icon, or the profile in Settings › General › VPN & Device Management.

Use

1. Copy the link of a video (Share › Copy Link).
2. Tap TurboGrab on the Home Screen.
3. Tap Paste and download. For a list of everything the site offers, with sizes, tap Show all qualities instead.

The video goes to Photos by itself; allow it the first time iOS asks. Once Photos has confirmed it, nothing stays behind in Files. If you want a copy there as well, turn on Keep a copy of videos in Files at the bottom of the page.

Sound, ZIP, PDF and other files are in Files under a-Shell › TurboGrab, and so is any video that Photos did not take.

Before unusually large downloads TurboGrab asks first and offers smaller versions. At the bottom of the page you choose from which size on.

What iOS does not allow

• Downloads only run while a-Shell is on the screen. iOS puts it to sleep a few seconds after you lock the phone or switch apps. The download continues by itself when you come back to a-Shell.
• If iOS closes a-Shell completely, open TurboGrab again. Unfinished downloads are in the list and continue. They are kept for 7 days.
• A conversion that has already started cannot be stopped half way on an iPhone. After Cancel its result is thrown away, but another conversion or merge waits until it is over.
• Some sites cannot continue a download in the middle. TurboGrab says so and starts that file again.

In the terminal

turbograb LINK              download one video
turbograb -q 720 LINK       best, 1080, 720, 480, audio, or choose for a list
turbograb -y LINK           do not ask before large downloads
turbograb -c 32             use more connections (1-32)
turbograb --update          update yt-dlp now

When something does not work

• A site suddenly fails: sites change often. Run turbograb --update. It also updates itself weekly.
• "Your internet connection could not reach this site": check that the site opens in Safari. If it needs a VPN there, it needs one here too.
• "This link opens a web page instead of the file": some download pages have their own button, or want a login. Copy the link of the download button itself.
• "The site is limiting your connection": Instagram allows only a few downloads without a login. Wait, or switch between Wi-Fi and mobile data.
• "Login required": common on Instagram and Facebook, and for private or age-limited videos. Export your cookies for that site from a computer browser in "Netscape cookies.txt" format, and put cookies.txt in a-Shell › TurboGrab. That file gives access to your account, so never share it.
• YouTube above 1080p: "Best" takes the best version Photos can play as it is, which is 1080p on YouTube. 1440p and 2160p are under Show all qualities. They are converted, which takes a while; videos over 30 minutes are only converted when you ask for it.
• Not supported: Threads, Kwai, photo posts, live streams, and copy-protected services such as Netflix.

Download only what you have the right to. Many of these sites' terms do not allow downloading.

Requirements

a-Shell with Python 3.11 or newer and its built-in ffmpeg. The first start installs yt-dlp, yt-dlp-ejs and certifi. Nothing else is needed.

Tests

python3 -m unittest test.test_turbograb test.test_hardening (on a computer with Python, yt-dlp and ffmpeg)
