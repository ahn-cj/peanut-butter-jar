{
const $ = id => document.getElementById(id);
const T = window.THREE, V3 = T && T.Vector3;
const calm = matchMedia('(prefers-reduced-motion: reduce)').matches;
/* Settings, remembered on this device. licks: 'every' scoop, only when the tool is 'full', or 'off' */
const opt = { sound: true, vol: .5, evie: true, monster: true, buzz: true, licks: 'full', who: 'me', v: 2 }; try { const o = JSON.parse(localStorage.pbOpt || '{}'); if (o.v !== 2) { if (o.licks === 'every') delete o.licks; o.v = 2; } Object.assign(opt, o); } catch (_) {} // before v2 'every' was just the default, so it moves to the new one
function keepOpt() { try { localStorage.pbOpt = JSON.stringify(opt); } catch (_) {} }
function buzz(ms) { if (opt.buzz) try { navigator.vibrate && navigator.vibrate(ms); } catch (_) {} }
let paused = false; // while settings are open
const clamp = (x, a, b) => x < a ? a : x > b ? b : x;
const smooth = (a, b, x) => { x = clamp((x - a) / (b - a), 0, 1); return x * x * (3 - 2 * x); };
const TAU = Math.PI * 2;

/* ---------- Jar shape ----------
   The inside of the jar is one curve spun around the y axis. It runs from the
   mouth (row 0), over the shoulder, down the wall, round the corner and across
   the floor to the centre (last row). Peanut butter is a thickness H stored on
   a grid of W columns (angle) by N rows (distance along that curve). */
const HMAX = 0.17, W = 512, N = 288;
const SHAPES = { // height, mouth radius, shoulder height, corner radius
  classic: [2.55, .8, .36, .2], wide: [2.4, .88, .22, .16], squat: [2.05, .8, .3, .26], tall: [2.85, .78, .42, .2] };
let TOP, RN, SH, RC, LEN, dS, raw;
function resample(pts, n) {
  const d = [0]; for (let i = 1; i < pts.length; i++) d.push(d[i - 1] + Math.hypot(pts[i][0] - pts[i - 1][0], pts[i][1] - pts[i - 1][1]));
  const L = d[d.length - 1], out = []; let k = 1;
  for (let i = 0; i < n; i++) {
    const s = L * i / (n - 1); while (k < d.length - 1 && d[k] < s) k++;
    const t = (s - d[k - 1]) / (d[k] - d[k - 1] || 1);
    out.push([pts[k - 1][0] + (pts[k][0] - pts[k - 1][0]) * t, pts[k - 1][1] + (pts[k][1] - pts[k - 1][1]) * t]);
  }
  return { p: out, L };
}
const PR = new Float32Array(N), PY = new Float32Array(N), NR = new Float32Array(N), NY = new Float32Array(N), AREA = new Float32Array(N);
const CO = new Float32Array(W), SI = new Float32Array(W), ZONE = new Uint8Array(N), RW = new Float32Array(257); // RW: wall radius by height, for picking
for (let i = 0; i < W; i++) { CO[i] = Math.cos(i / W * TAU); SI[i] = Math.sin(i / W * TAU); }
function setShape(name) {
  [TOP, RN, SH, RC] = SHAPES[name]; raw = []; const y1 = TOP - .3, y2 = y1 - SH, rf = 1 - RC;
  for (let i = 0; i <= 10; i++) raw.push([RN, TOP - .3 * i / 10]);
  for (let i = 1; i <= 30; i++) { const t = i / 30; raw.push([RN + (1 - RN) * (t * t * (3 - 2 * t)), y1 - SH * t]); }
  for (let i = 1; i <= 60; i++) raw.push([1, y2 - (y2 - RC) * i / 60]);
  for (let i = 1; i <= 24; i++) { const a = i / 24 * Math.PI / 2; raw.push([rf + RC * Math.cos(a), RC - RC * Math.sin(a)]); }
  for (let i = 1; i <= 30; i++) raw.push([rf * (1 - i / 30) + .002, 0]);
  const { p, L } = resample(raw, N); LEN = L; dS = L / (N - 1);
  for (let j = 0; j < N; j++) {
    const a = p[Math.max(0, j - 1)], b = p[Math.min(N - 1, j + 1)]; let tr = b[0] - a[0], ty = b[1] - a[1]; const l = Math.hypot(tr, ty); tr /= l; ty /= l;
    PR[j] = p[j][0]; PY[j] = p[j][1]; NR[j] = ty; NY[j] = -tr; AREA[j] = PR[j] * TAU / W * dS;
    ZONE[j] = PY[j] > y1 ? 0 : PY[j] > y2 - .03 ? 1 : PY[j] > RC ? 2 : PY[j] > .002 ? 3 : 4; // neck, shoulder, wall, corner, floor
  }
  for (let i = 0; i <= 256; i++) { const y = TOP * i / 256; let b = 0, bd = 9; for (let j = 0; j < N && ZONE[j] < 4; j++) { const d = Math.abs(PY[j] - y); if (d < bd) { bd = d; b = j; } } RW[i] = PR[b]; }
}
/* ---------- Peanut butter field ---------- */
const H = new Float32Array(W * N), D = new Float32Array(W * N); // thickness, dryness
let mass0 = 1, dirty0 = 1, massNow = 1, dirtyNow = 1, nuts = [], jar = JARS[0];
let seed = 1; const rnd = () => (seed = (seed * 16807) % 2147483647) / 2147483647;
const perm = new Uint8Array(512);
function reseed(s) { seed = s; const p = [...Array(256).keys()]; for (let i = 255; i > 0; i--) { const j = Math.floor(rnd() * (i + 1)); [p[i], p[j]] = [p[j], p[i]]; } for (let i = 0; i < 512; i++) perm[i] = p[i & 255]; }
function noise(x, y, z) {
  const X = Math.floor(x), Y = Math.floor(y), Z = Math.floor(z), f = t => t * t * (3 - 2 * t), u = f(x - X), v = f(y - Y), w = f(z - Z);
  const h = (a, b, c) => perm[perm[perm[(X + a) & 255] + ((Y + b) & 255)] + ((Z + c) & 255)] / 255, m = (a, b, t) => a + (b - a) * t;
  return m(m(m(h(0, 0, 0), h(1, 0, 0), u), m(h(0, 1, 0), h(1, 1, 0), u), v), m(m(h(0, 0, 1), h(1, 0, 1), u), m(h(0, 1, 1), h(1, 1, 1), u), v), w);
}
function fillJar() {
  reseed(1 + Math.floor(Math.random() * 1e9));
  // old knife swipes left by whoever had it last
  const sw = Array.from({ length: 9 }, () => ({ t: rnd() * TAU, y: 0.4 + rnd() * (TOP - 1.15), k: (rnd() - 0.5) * 0.7, w: 0.09 + rnd() * 0.1, l: 0.6 + rnd() * 1.1 }));
  for (let j = 0; j < N; j++) {
    const R = PR[j], y = PY[j], z = ZONE[j];
    const base = [.02, .36, .1, .6, .36][z];
    for (let i = 0; i < W; i++) {
      const x = CO[i] * R, q = SI[i] * R;
      const big = noise(x * 1.7 + 9, y * 1.5 + 5, q * 1.7 + 9), mid = noise(x * 5 + 40, y * 3.2 + 7, q * 5 + 40), fine = noise(x * 17 + 80, y * 11, q * 17 + 80);
      let h = base + (big - 0.5) * 1.05 + (mid - 0.5) * 0.42 + (fine - 0.5) * 0.09;
      if (z === 2) h += smooth(0.75, 0.2, y) * 0.3 + smooth(TOP - .95, TOP - .66, y) * 0.14;
      if (z < 4 && y < TOP - .35) for (const s of sw) {
        let a = i / W * TAU - s.t; a -= Math.round(a / TAU) * TAU;
        if (a > 0 && a < s.l) { const d = Math.abs(y - s.y - a * s.k) / s.w; if (d < 1.35) h = d < 1 ? Math.min(h, 0.03 + 0.05 * fine) : h + (h > 0.05 ? 0.12 * (1 - Math.abs(d - 1.15) / 0.2) : 0); }
      }
      const k = j * W + i;
      H[k] = h < 0.02 ? 0 : Math.min(h, 1);
      D[k] = H[k] > 0 ? smooth(.84 - .15 * jar.dry, .92 - .15 * jar.dry, noise(x * 2.6 + 120, y * 2.6 + 60, q * 2.6 + 120)) * smooth(TOP - .05, TOP - .25, y) : 0;
    }
  }
  nuts = [];
  while (nuts.length < jar.nuts) { const j = 20 + Math.floor(rnd() * (N - 50)), i = Math.floor(rnd() * W); if (H[j * W + i] > 0.12) nuts.push({ i, j, r: rnd() * 6, z: (0.7 + rnd() * 0.6) * (jar.big || 1), hp: 1 }); }
  measure(); mass0 = massNow; dirty0 = dirtyNow;
}
function measure() {
  let m = 0, d = 0;
  for (let j = 0, k = 0; j < N; j++) { let a = 0, b = 0; for (let i = 0; i < W; i++, k++) { const h = H[k]; if (h > 0) { a += h; if (h > 0.018) b += Math.min(1, .25 + h * 5); } } m += a * AREA[j]; d += b * AREA[j]; }
  massNow = m; dirtyNow = d;
}
function cleanPct() {
  const left = 0.55 * massNow / mass0 + 0.45 * dirtyNow / dirty0, n = nuts.length ? 0.06 * nuts.filter(n => n.hp > 0).length / nuts.length : 0;
  return clamp(100 * (1 - left * (nuts.length ? 0.94 : 1) - n), 0, 100);
}

/* ---------- Tools ----------
   ra/rb: half-size of the contact patch along and across the handle.
   leave: film left behind in each zone (neck, shoulder, wall, corner, floor). */
const TOOLS = [
  { id: 'finger', name: 'Finger', ra: .13, rb: .115, oa: 0, bite: .6, cap: .5, leave: [0, 0, 0, 0, 0], dry: .1, nut: .15, q: .3, reach: 1.42, tone: 500,
    tip: 'Leaves nothing behind, but only reaches the top half.', svg: '<path d="M15 38V8a5 5 0 0 1 10 0v13c6-1 10 2 10 8l-2 9z" fill="#c98a62"/><path d="M17 8a3 3 0 0 1 6 0v3h-6z" fill="#f5cdb4"/>' },
  { id: 'knife', name: 'Knife', ra: .3, rb: .055, oa: .25, bite: .62, cap: .85, leave: [.12, .26, .035, .4, .16], dry: .16, nut: .5, q: .72, tone: 2300,
    tip: 'Long edge. Sweep it sideways around the wall.', svg: '<path d="M16 24V6c0-4 9-3 9 5v13z" fill="#a9b6c6"/><rect x="16" y="24" width="8" height="14" rx="3" fill="#3a1f0b"/>' },
  { id: 'spoon', name: 'Spoon', ra: .27, rb: .2, oa: .14, bite: .55, cap: 1.05, leave: [.16, .1, .13, .03, .035], dry: .16, nut: .12, q: .3, tone: 1700,
    tip: 'Carries the most. Best on the floor and corner.', svg: '<ellipse cx="20" cy="13" rx="10" ry="12" fill="#a9b6c6"/><ellipse cx="20" cy="13" rx="6.5" ry="8.5" fill="#7f8ea3"/><rect x="17" y="23" width="6" height="15" rx="3" fill="#a9b6c6"/>' },
  { id: 'fork', name: 'Fork', ra: .13, rb: .2, oa: .07, bite: .5, cap: .65, leave: [.1, .08, .08, .08, .08], dry: 1, nut: .04, q: .4, tone: 3000,
    tip: 'Breaks up dark, dried crust and stuck nuts.', svg: '<path d="M10 2v14c0 8 20 8 20 0V2h-3.500v12h-3V2h-3.500v0h-3.500v12h-3V2z" fill="#a9b6c6"/><rect x="17" y="20" width="6" height="18" rx="3" fill="#a9b6c6"/>' },
  { id: 'spatula', name: 'Spatula', ra: .06, rb: .2, oa: .02, bite: .75, cap: .7, leave: [0, 0, 0, 0, 0], dry: .08, nut: .8, q: .45, tone: 800,
    tip: 'Pull it along the wall to wipe off thin smears.', svg: '<path d="M10 21V8c0-5 20-7 20 0v13c0 3-20 3-20 0z" fill="#e0382b"/><rect x="17.5" y="22" width="5" height="16" rx="2" fill="#b98247"/>' }
];
let tool = TOOLS[1], load = 0;


/* ---------- Scene ---------- */
let labelIn, inner, outer, far, near, rim, lidMats, ren, scene, cam, tex, texData, pbU, toolG = {}, blob, nutMesh, lid, label, glassU, dirtyTex = true, wake = 0;
const view = { az: 0, el: .42, d: 1, taz: 0, tel: .42, td: 1 };
const f32 = new Float32Array(1), u32 = new Uint32Array(f32.buffer);
const half = v => { f32[0] = v; const x = u32[0], e = ((x >> 23) & 255) - 112; return e <= 0 ? 0 : (e << 10) | ((x >> 13) & 1023); };
function pushTex(j0 = 0, j1 = N - 1) { for (let k = j0 * W; k < (j1 + 1) * W; k++) { texData[2 * k] = half(H[k]); texData[2 * k + 1] = half(D[k]); } dirtyTex = true; }

function spin(pts, seg) { // surface of revolution with base normal and uv
  const n = pts.length, pos = [], nor = [], uv = [], idx = [];
  for (let j = 0; j < n; j++) {
    const a = pts[Math.max(0, j - 1)], b = pts[Math.min(n - 1, j + 1)]; let tr = b[0] - a[0], ty = b[1] - a[1]; const l = Math.hypot(tr, ty) || 1; tr /= l; ty /= l;
    for (let i = 0; i <= seg; i++) { const t = i / seg * TAU, c = Math.cos(t), s = Math.sin(t); pos.push(pts[j][0] * c, pts[j][1], pts[j][0] * s); nor.push(ty * c, -tr, ty * s); uv.push(i / seg, (j / (n - 1) * (N - 1) + .5) / N); }
  }
  for (let j = 0; j < n - 1; j++) for (let i = 0; i < seg; i++) { const a = j * (seg + 1) + i, b = a + seg + 1; idx.push(a, b, a + 1, b, b + 1, a + 1); }
  const g = new T.BufferGeometry(); g.setAttribute('position', new T.Float32BufferAttribute(pos, 3)); g.setAttribute('normal', new T.Float32BufferAttribute(nor, 3)); g.setAttribute('uv', new T.Float32BufferAttribute(uv, 2)); g.setIndex(idx); return g;
}
function pbMaterial(inner) {
  return new T.ShaderMaterial({
    uniforms: pbU, transparent: true, side: T.DoubleSide, depthWrite: inner, defines: inner ? { INNER: 1 } : {},
    vertexShader: `uniform sampler2D map; varying vec2 vU; varying vec3 vN,vP; varying float vR;
      void main(){ vU=uv; vN=normal; vR=length(position.xz); vec3 p=position;
      #ifdef INNER
        p+=normal*texture2D(map,uv).r*${HMAX};
      #endif
        vP=p; gl_Position=projectionMatrix*viewMatrix*vec4(p,1.); }`,
    fragmentShader: `uniform sampler2D map; uniform float pulse,len,gloss,fleck; uniform vec3 hi,md,lo; varying vec2 vU; varying vec3 vN,vP; varying float vR;
      float hs(vec2 p){ return fract(sin(dot(p,vec2(41.3,289.1)))*43758.5); }
      float ns(vec2 p){ vec2 i=floor(p),f=fract(p); f=f*f*(3.-2.*f); return mix(mix(hs(i),hs(i+vec2(1,0)),f.x),mix(hs(i+vec2(0,1)),hs(i+vec2(1,1)),f.x),f.y); }
      float n2(vec2 p){ return .55*ns(p)+.45*ns(mat2(.8,.6,-.6,.8)*p*1.7+5.); }
      void main(){
        vec2 t=texture2D(map,vU).rg; float h=t.r, dry=t.g; if(h<.01) discard;
        vec3 V=normalize(cameraPosition-vP), n=normalize(vN); float f=dot(n,V);
      #ifdef INNER
        if(f<-.02) discard;
      #else
        if(f>0.) discard;
      #endif
        vec2 e=vec2(1.3/${W}.,1.3/${N}.); vec2 g=abs(n.y)>.6?vP.xz*60.:vec2(vU.x*377.,vP.y*60.);
        float hx=texture2D(map,vU+vec2(e.x,0)).r-texture2D(map,vU-vec2(e.x,0)).r, hy=texture2D(map,vU+vec2(0,e.y)).r-texture2D(map,vU-vec2(0,e.y)).r;
        vec3 Tt=normalize(vec3(-vP.z,0.,vP.x)+1e-5), Ts=normalize(cross(Tt,n)); // Ts points along increasing row
        if(Ts.y>.01) Ts=-Ts; if(abs(n.y)>.9) Ts=-normalize(vec3(vP.x,0.,vP.z)+1e-5);
        float gr=ns(g)-.5, g2=ns(g*2.3)-.5; float thick=smoothstep(.02,.3,h);
        vec3 L=normalize(vec3(.35,.9,.25)), L2=normalize(V+vec3(0,.6,0)); vec3 c; float a;
        
      #ifdef INNER
        vec3 M=normalize(n-Tt*hx*${HMAX}/(2.*e.x*6.2832*max(vR,.05))-Ts*hy*${HMAX}/(2.*e.y*len)+(Tt*gr+Ts*g2)*.22*(.3+thick+dry));
        float d=.5+.5*dot(M,L), d2=max(dot(M,L2),0.); float s=d*.45+d2*.62;
        c=mix(lo,md,smoothstep(.25,.68,s)); c=mix(c,hi,smoothstep(.66,1.,s));
        float sp=pow(max(dot(M,normalize(L2+V)),0.),38.)*.38+pow(max(dot(M,normalize(L+V)),0.),60.)*.4;
        c+=vec3(1.,.93,.8)*sp*gloss*(1.-dry*.85);
      #else
        c=mix(md,mix(md,hi,.55),.4+.6*n2(g*.16)); c*=.82+.22*dot(-n,normalize(V+L)); c-=.09*smoothstep(.5,.85,n2(g*.35)); c=mix(mix(md,hi,.75),c,smoothstep(.0,.35,h));
      #endif
        float fk=ns(g*1.1+7.); c=mix(c,lo,fleck*.6*smoothstep(.76,.84,fk)); c=mix(c,hi,fleck*.45*smoothstep(.24,.17,fk));
        c=mix(c,c*vec3(.56,.47,.42)+gr*.10,dry*.8);
        a=mix(.34,1.,smoothstep(.015,.16,h))*smoothstep(.008,.03,h);
        c=mix(c,vec3(1.,.16,.1),pulse*.85); a=mix(a,1.,pulse);
        gl_FragColor=vec4(c,a); }`
  });
}
function glassMaterial(near) {
  return new T.ShaderMaterial({ uniforms: glassU, transparent: true, depthWrite: false, side: T.DoubleSide,
    vertexShader: 'varying vec3 vN,vP; void main(){ vN=normal; vP=position; gl_Position=projectionMatrix*viewMatrix*vec4(position,1.); }',
    fragmentShader: `uniform float shine,wt; varying vec3 vN,vP; void main(){ vec3 V=normalize(cameraPosition-vP), n=-normalize(vN); float f=dot(n,V); if(${near ? 'f<0.' : 'f>=0.'}) discard; f=abs(f);
      vec3 vr=normalize(cross(vec3(0,1,0),V)); float side=dot(n,vr);
      float e=pow(1.-f,2.6); float win=smoothstep(-.80,-.77,side)*smoothstep(-.60,-.63,side)*smoothstep(.35,.45,vP.y)*smoothstep(wt,wt-.06,vP.y)*(1.-smoothstep(.012,.0,abs(vP.y-1.2)));
      win+=.5*smoothstep(.84,.86,side)*smoothstep(.92,.90,side)*smoothstep(.3,.5,vP.y)*smoothstep(wt-.06,wt-.26,vP.y);
      float a=${near ? '.05+e*.55+win*(.42+shine*.3)' : '.05+e*.25'}; gl_FragColor=vec4(mix(vec3(.80,.92,1.),vec3(1.),win),a); }` });
}
const std = (color, o = {}) => new T.MeshStandardMaterial({ fog: false, color: new T.Color(color).convertSRGBToLinear(), roughness: .6, metalness: 0, envMapIntensity: o.metalness ? 1 : .3, ...o });
function mesh(g, m, x = 0, y = 0, z = 0, p) { const o = new T.Mesh(g, m); o.position.set(x, y, z); if (p) p.add(o); return o; }
function pill(r, len, r2 = r) { const p = []; for (let i = 0; i <= 8; i++) { const a = i / 8 * Math.PI / 2; p.push(new T.Vector2(r * Math.sin(a), r - r * Math.cos(a))); } for (let i = 0; i <= 8; i++) { const a = i / 8 * Math.PI / 2; p.push(new T.Vector2(r2 * Math.cos(a), len - r2 + r2 * Math.sin(a))); } return new T.LatheGeometry(p, 20); }

function buildTools() {
  const steel = std(0xf3f5f7, { metalness: .45, roughness: .28 }), G = n => { const g = new T.Group(); g.visible = false; scene.add(g); return toolG[n] = g; };
  const bev = d => ({ depth: d, bevelEnabled: true, bevelSize: .012, bevelThickness: .008, bevelSegments: 2, curveSegments: 16 });
  // Every tool points down -Y with its working point at the origin, +Z facing the glass.
  let g = G('finger'); const skin = std(0xc98a62, { roughness: .55 }), hand = new T.Group(); hand.position.set(0, -.6, -.455); g.add(hand);
  // the pointing finger: three bones with a bend at each joint, pad toward the glass, nail toward you
  { const path = new T.CatmullRomCurve3([[0, -.005, -.075], [0, .13, -.165], [0, .3, -.27], [0, .47, -.35], [0, .66, -.42], [0, .88, -.46], [.02, 1.12, -.475], [.13, 1.42, -.475]].map(q => new V3(...q)));
    const prof = [[0, .02], [.012, .046], [.035, .072], [.075, .093], [.13, .106], [.2, .113], [.35, .12], [.5, .127], [.68, .138], [.82, .155], [1, .2]];
    const rad = t => { let k = 1; while (k < prof.length - 1 && prof[k][0] < t) k++; const [a, p] = prof[k - 1], [b, q] = prof[k], x = clamp((t - a) / (b - a), 0, 1); return p + (q - p) * x; };
    const N = 110, M = 28, pos = [], col = [], idx = [], X = new V3(1, 0, 0);
    for (let i = 0; i <= N; i++) { const t = (i / N) ** 1.25, c = path.getPointAt(t), tan = path.getTangentAt(t), nz = new V3().crossVectors(X, tan), q = rad(t), pad = .1 * Math.exp(-(((t - .15) / .09) ** 2)), pink = .1 * Math.exp(-t / .12);
      for (let j = 0; j < M; j++) { const a = j / M * TAU, x = Math.cos(a), z = Math.sin(a); pos.push(c.x + x * q * 1.03, c.y + nz.y * z * q * (.9 + (z > 0 ? pad : -.04)), c.z + nz.z * z * q * (.9 + (z > 0 ? pad : -.04))); const d = 1; col.push(d, d * (1 - pink), d * (1 - pink)); if (i < N) { const A = i * M + j, B = i * M + (j + 1) % M; idx.push(A, A + M, B, B, A + M, B + M); } } }
    const fg = new T.BufferGeometry(); fg.setAttribute('position', new T.Float32BufferAttribute(pos, 3)); fg.setAttribute('color', new T.Float32BufferAttribute(col, 3)); fg.setIndex(idx); fg.computeVertexNormals();
    mesh(fg, std(0xc98a62, { roughness: .55, vertexColors: true, side: T.DoubleSide }), 0, 0, 0, g); 
    const nt = new T.Group(); nt.position.set(0, .165, -.262); nt.rotation.x = -.62; g.add(nt); mesh(new T.SphereGeometry(1, 24, 16), std(0xe9ae98, { roughness: .4 }), 0, 0, 0, nt).scale.set(.07, .088, .026); mesh(new T.SphereGeometry(1, 24, 16), std(0xf7e3d6, { roughness: .45 }), 0, -.03, .004, nt).scale.set(.06, .07, .024); }
  const tube = (r, ...p) => { const c = new T.CatmullRomCurve3(p.map(q => new V3(...q))); mesh(new T.TubeGeometry(c, 28, r, 16), skin, 0, 0, 0, hand); for (const q of [p[0], p[p.length - 1]]) mesh(new T.SphereGeometry(r, 16, 12), skin, ...q, hand); };
  // back of the hand: a sphere squared off into a rounded slab
  const pg = new T.SphereGeometry(1, 40, 28), pp = pg.attributes.position, sq = v => Math.sign(v) * Math.abs(v) ** .62; for (let i = 0; i < pp.count; i++) { const x = sq(pp.getX(i)), y = sq(pp.getY(i)), z = sq(pp.getZ(i)); pp.setXYZ(i, x * (.47 - .07 * y * (y > 0 ? 1 : 0)), y * .46, z * .19); } pg.computeVertexNormals();
  mesh(pg, skin, .33, 2.02, -.02, hand);
  [[.265, .125, 0], [.51, .12, .03], [.735, .105, .09]].forEach(([x, r, y]) => tube(r, [x, 1.72 + y, -.04], [x, 1.5 + y, .04], [x, 1.43 + y, .2], [x, 1.56 + y, .3], [x, 1.76 + y, .27])); // curled fingers
  tube(.115, [-.06, 2.15, .1], [-.08, 1.92, .26], [.06, 1.74, .38], [.3, 1.66, .43]); // thumb over the top
  const wr = mesh(new T.CylinderGeometry(.27, .33, .6, 28), skin, .33, 2.6, -.02, hand); wr.scale.z = .68; const sl = mesh(new T.CylinderGeometry(.42, .38, 1.4, 32), std(0xe0382b, { roughness: .85 }), .33, 3.5, -.02, hand); sl.scale.z = .8; const cf = mesh(new T.TorusGeometry(.38, .06, 12, 36), std(0xfff3dc, { roughness: .85 }), .33, 2.82, -.02, hand); cf.rotation.x = Math.PI / 2; cf.scale.y = .8;

  g = G('knife'); let s = new T.Shape(); s.moveTo(0, 0); s.quadraticCurveTo(-.02, -.01, -.02, .12); s.lineTo(-.02, .82); s.lineTo(-.06, .95); s.lineTo(-.15, .95); s.lineTo(-.18, .8); s.lineTo(-.2, .2); s.quadraticCurveTo(-.18, .0, 0, 0);
  let m = mesh(new T.ExtrudeGeometry(s, bev(.012)), steel, 0, 0, 0, g); m.rotation.y = -Math.PI / 2; m.position.x = .006;
  m = mesh(pill(.075, 1.55, .09), std(0x3a1f0b, { roughness: .4 }), 0, .9, -.105, g); m.scale.x = .7;
  for (const y of [1.2, 1.65, 2.1]) { const r = mesh(new T.CylinderGeometry(.022, .022, .125, 12), steel, 0, y, -.105, g); r.rotation.z = Math.PI / 2; }

  g = G('spoon'); const bowl = new T.SphereGeometry(1, 28, 14, 0, TAU, 0, Math.PI / 2); bowl.rotateX(Math.PI / 2);
  m = mesh(bowl, std(0xf3f5f7, { metalness: .45, roughness: .28, side: T.DoubleSide }), 0, .32, -.105, g); m.scale.set(.25, .34, .115);
  const curve = new T.CatmullRomCurve3([new V3(0, .63, -.105), new V3(0, .8, -.06), new V3(0, 1.3, -.02), new V3(0, 1.8, -.04), new V3(0, 2.2, -.1)]);
  m = mesh(new T.TubeGeometry(curve, 40, .056, 12), steel, 0, 0, 0, g); m.scale.x = 1.4; m = mesh(pill(.075, 1.05, .15), steel, 0, 1.4, -.015, g); m.scale.z = .42; m.rotation.x = -.1;

  g = G('fork'); for (let i = 0; i < 4; i++) { const x = (i - 1.5) * .115, c = new T.CatmullRomCurve3([new V3(x, 0, 0), new V3(x * 1.02, .26, -.07), new V3(x, .52, -.07)]); mesh(new T.TubeGeometry(c, 14, .029, 10), steel, 0, 0, 0, g); mesh(new T.SphereGeometry(.029, 10, 8), steel, x, 0, 0, g); }
  m = mesh(new T.SphereGeometry(.215, 24, 16), steel, 0, .6, -.065, g); m.scale.set(1, .8, .2);
  const c2 = new T.CatmullRomCurve3([new V3(0, .7, -.065), new V3(0, .95, -.03), new V3(0, 1.5, -.02), new V3(0, 2.2, -.1)]); m = mesh(new T.TubeGeometry(c2, 40, .054, 12), steel, 0, 0, 0, g); m.scale.x = 1.4;
  m = mesh(pill(.075, 1.05, .15), steel, 0, 1.4, -.015, g); m.scale.z = .42; m.rotation.x = -.1;

  g = G('spatula'); s = new T.Shape(); s.moveTo(-.2, .02); s.lineTo(.16, 0); s.quadraticCurveTo(.2, 0, .2, .06); s.lineTo(.2, .42); s.quadraticCurveTo(.18, .55, .06, .56); s.lineTo(-.06, .56); s.quadraticCurveTo(-.2, .55, -.2, .42);
  mesh(new T.ExtrudeGeometry(s, bev(.035)), std(0xe0382b, { roughness: .45 }), 0, 0, -.045, g); mesh(pill(.055, 2.3, .07), std(0xb98247), 0, .5, -.03, g);

  blob = mesh(new T.SphereGeometry(1, 44, 32), std(0xc98540, { roughness: .35 })); const p = blob.geometry.attributes.position; reseed(7);
  for (let i = 0; i < p.count; i++) { const v = new V3().fromBufferAttribute(p, i), k = .72 + .5 * noise(v.x * 1.6 + 9, v.y * 1.6 + 9, v.z * 1.6 + 9); p.setXYZ(i, v.x * k, v.y * k, v.z * k); }
  blob.geometry.computeVertexNormals(); blob.visible = false; scene.add(blob);
}
const BLOB = { finger: [0, .06, -.06, .15, .15, .11], knife: [0, .3, -.07, .06, .32, .12], spoon: [0, .33, -.12, .185, .25, .16], fork: [0, .25, -.075, .22, .25, .14], spatula: [0, .12, -.03, .2, .13, .1] };

function canvasTex(w, h, f) { const c = document.createElement('canvas'); c.width = w; c.height = h; f(c.getContext('2d'), w, h); const t = new T.CanvasTexture(c); t.encoding = T.sRGBEncoding; t.anisotropy = 8; return t; }
function fitText(g, t, font, size, max) { g.font = size + 'px ' + font; const w = g.measureText(t).width; if (w > max) g.font = size * max / w + 'px ' + font; }
const logos = {};
function drawLabel(g, w, h) {
  const J = jar, [b1, b2] = J.bands, light = J.style !== 'swoosh' && J.style !== 'arc', sub = J.fg;
  g.fillStyle = J.bg; g.fillRect(0, 0, w, h); g.textAlign = 'center'; g.textBaseline = 'middle';
  for (let k = 0; k < 2; k++) {
    const x = w * (.25 + .5 * k), hw = w * .25; g.save(); g.beginPath(); g.rect(x - hw, 0, hw * 2, h); g.clip();
    if (J.style === 'swoosh') { [[b1, .30], [b2, .40]].forEach(([c, y], i) => { g.strokeStyle = c; g.lineWidth = h * .1; g.beginPath(); for (let q = 0; q <= 40; q++) g.lineTo(x - hw + hw * q / 20, h * (y + .33 + .07 * Math.sin(q / 40 * TAU))); g.stroke(); }); }
    else if (J.style === 'arc') { g.fillStyle = b1; g.beginPath(); g.ellipse(x, h * .36, hw * .84, h * .27, -.06, 0, 7); g.fill(); g.strokeStyle = b2; g.lineWidth = h * .025; g.stroke(); }
    else { g.fillStyle = b1; g.fillRect(x - hw, 0, hw * 2, h * .07); g.fillRect(x - hw, h * .93, hw * 2, h * .07); g.fillStyle = b2; g.fillRect(x - hw, h * .07, hw * 2, h * .02); }
    const im = logos[J.id];
    if (im) { const s = Math.min(hw * 1.6 / im.width, h * .46 / im.height); g.drawImage(im, x - im.width * s / 2, h * .36 - im.height * s / 2, im.width * s, im.height * s); }
    else {
      g.save(); g.translate(x, h * (J.style === 'swoosh' ? .4 : .36)); if (J.style !== 'plain') g.rotate(-.06);
      const face = J.style === 'script' ? '"Lobster","Titan One",cursive' : '"Titan One",sans-serif';
      fitText(g, J.brand, face, h * (J.style === 'swoosh' ? .5 : .36), hw * 1.15); g.fillStyle = J.fg; g.fillText(J.brand, 0, 0);
      if (J.first) { const tw = g.measureText(J.brand).width; g.textAlign = 'left'; g.fillStyle = J.first; g.fillText(J.brand[0], -tw / 2, 0); g.textAlign = 'center'; } g.restore();
    }
    g.fillStyle = sub; fitText(g, J.kind, '"Titan One",sans-serif', h * .105, hw * 1.2); g.fillText(J.kind, x, h * (J.style === 'swoosh' ? .11 : .7));
    fitText(g, J.what, 'Nunito,sans-serif', h * .085, hw * 1.2); g.font = '800 ' + g.font; g.fillText(J.what, x, h * .84); g.restore();
  }
}
/* Put a different jar on the table: shape, lid, label and the colour of what's inside */
let dressed = '';
function dress() {
  const c = jar.col.map(x => new T.Color(x)); ['hi', 'md', 'lo'].forEach((k, i) => pbU[k].value.set(c[i].r, c[i].g, c[i].b));
  setFeel(); pbU.len.value = LEN; pbU.gloss.value = jar.gloss || 1; pbU.fleck.value = jar.fleck; glassU.wt.value = TOP - .69;
  document.documentElement.style.setProperty('--pb', jar.col[1]);
  blob.material.color.set(jar.col[1]).convertSRGBToLinear(); nutMesh.material.color.set(jar.nut || '#f0c481').convertSRGBToLinear(); tintMess();
  if (dressed !== jar.shape) { dressed = jar.shape;
    inner.geometry.dispose(); far.geometry.dispose(); inner.geometry = outer.geometry = spin(resample(raw, 150).p, 192);
    const op = [], ro = RN + .06, y1 = TOP - .32, wt = y1 - SH; for (let i = 0; i <= 40; i++) { const y = TOP - .32 * i / 40; op.push([ro + .03 * Math.max(0, Math.sin((y - TOP + .28) * 44)) ** 2, y]); }
    for (let i = 1; i <= 24; i++) { const t = i / 24; op.push([ro + (1.06 - ro) * (t * t * (3 - 2 * t)), y1 - SH * t]); } for (let i = 1; i < 5; i++) op.push([1.06, wt + (RC - wt) * i / 4]);
    for (let i = 1; i <= 12; i++) { const a = i / 12 * Math.PI / 2; op.push([1.04 - RC + (RC + .02) * Math.cos(a), RC - .04 - (RC + .02) * Math.sin(a) - (i > 11 ? .02 : 0)]); } op.push([.4, -.08], [.01, -.08]);
    far.geometry = near.geometry = spin(op, 128); rim.scale.set(RN + .03, RN + .03, 1); rim.position.y = TOP; lid.scale.set((RN + .06) / .86, 1, (RN + .06) / .86);
    const lh = TOP - .3 - SH - RC - .12; label.geometry.dispose(); label.geometry = new T.CylinderGeometry(1.075, 1.075, lh, 96, 1, true); labelIn.geometry = label.geometry; label.userData.y = RC + .06 + lh / 2; label.position.y = label.userData.y; label.userData.a = 1.075 * TAU / lh;
  }
  if (lidMats.map) lidMats.map.dispose(); lidMats.map = null;
  if (jar.lid === 'gingham') { lidMats.color.set(0xffffff); lidMats.map = canvasTex(64, 64, (g, w) => { g.fillStyle = '#fff'; g.fillRect(0, 0, w, w); g.fillStyle = 'rgba(200,28,44,.55)'; g.fillRect(0, 0, w / 2, w); g.fillRect(0, 0, w, w / 2); }); lidMats.map.wrapS = lidMats.map.wrapT = T.RepeatWrapping; lidMats.map.repeat.set(5, 5); } else lidMats.color.set(jar.lid).convertSRGBToLinear();
  lidMats.needsUpdate = true;
  if (label.material.map) label.material.map.dispose(); label.material.map = canvasTex(2048, Math.round(2048 / label.userData.a), drawLabel); label.material.needsUpdate = true;
  if (jar.logo && !(jar.id in logos)) { logos[jar.id] = null; const im = new Image(), J = jar; im.onload = () => { logos[J.id] = im; if (jar === J) dress(); }; im.src = jar.logo; }
  if (!playing) lid.position.y = TOP; poke();
}
function init() {
  ren = new T.WebGLRenderer({ canvas: $('c'), antialias: true, powerPreference: 'high-performance' });
  if (!ren.capabilities.isWebGL2) throw new Error('WebGL 2 is missing');
  ren.outputEncoding = T.sRGBEncoding; ren.setPixelRatio(Math.min(devicePixelRatio || 1, 2));
  scene = new T.Scene(); scene.background = new T.Color(0x2459c4); scene.fog = new T.Fog(0x2459c4, 9, 17);
  cam = new T.PerspectiveCamera(30, 1, .1, 60);
  // small studio for metal reflections
  const st = new T.Scene(); st.background = new T.Color(0x5b84d6); const wb = c => new T.MeshBasicMaterial({ color: c, side: T.DoubleSide });
  for (const [x, y, z, w, h, c] of [[-4, 3, 3, 3, 5, 0xffffff], [4, 2, -3, 2, 6, 0xffffff], [0, 6, 0, 5, 5, 0xffffff], [3, -1, 5, 4, 2, 0x16305f], [-3, 0, -5, 5, 3, 0x1d3f86]]) { const m = mesh(new T.PlaneGeometry(w, h), wb(c), x, y, z, st); m.lookAt(0, 0, 0); }
  scene.environment = new T.PMREMGenerator(ren).fromScene(st, .03).texture;
  const sun = new T.DirectionalLight(0xfff1d8, 1.1); sun.position.set(2.5, 6, 2); scene.add(sun, new T.AmbientLight(0xffffff, .55));

  const cloth = canvasTex(256, 256, (g, w) => { g.fillStyle = '#2a62d0'; g.fillRect(0, 0, w, w); g.fillStyle = 'rgba(150,190,255,.36)'; g.fillRect(0, 0, w / 2, w); g.fillRect(0, 0, w, w / 2); });
  cloth.wrapS = cloth.wrapT = T.RepeatWrapping; cloth.repeat.set(38, 38); cloth.anisotropy = 8;
  const fl = mesh(new T.PlaneGeometry(50, 50), new T.MeshBasicMaterial({ map: cloth }), 0, -.09, 0, scene); fl.rotation.x = -Math.PI / 2;
  const sh = mesh(new T.PlaneGeometry(4.6, 4.6), new T.MeshBasicMaterial({ transparent: true, depthWrite: false, map: canvasTex(256, 256, (g, w) => { const r = g.createRadialGradient(128, 128, 40, 128, 128, 126); r.addColorStop(0, 'rgba(8,24,70,.62)'); r.addColorStop(.4, 'rgba(8,24,70,.42)'); r.addColorStop(1, 'rgba(8,24,70,0)'); g.fillStyle = r; g.fillRect(0, 0, w, w); }) }), -.18, -.085, -.12, scene); sh.rotation.x = -Math.PI / 2;

  texData = new Uint16Array(W * N * 2); tex = new T.DataTexture(texData, W, N, T.RGFormat, T.HalfFloatType); tex.internalFormat = 'RG16F'; tex.wrapS = T.RepeatWrapping; tex.magFilter = tex.minFilter = T.LinearFilter;
  pbU = { map: { value: tex }, pulse: { value: 0 }, len: { value: 1 }, gloss: { value: 1 }, fleck: { value: 0 }, hi: { value: new V3() }, md: { value: new V3() }, lo: { value: new V3() } }; glassU = { shine: { value: 0 }, wt: { value: 1.86 } };
  const e0 = new T.BufferGeometry(); inner = mesh(e0, pbMaterial(true), 0, 0, 0, scene); outer = mesh(e0, pbMaterial(false), 0, 0, 0, scene); far = mesh(e0, glassMaterial(false), 0, 0, 0, scene); near = mesh(e0, glassMaterial(true), 0, 0, 0, scene);
  rim = mesh(new T.TorusGeometry(1, .04, 12, 96), std(0xe6f4ff, { transparent: true, opacity: .5, roughness: .08, depthWrite: false }), 0, 1, 0, scene); rim.rotation.x = Math.PI / 2;
  far.renderOrder = 1; inner.renderOrder = 2; outer.renderOrder = 4; near.renderOrder = 5; rim.renderOrder = 6;
  for (const o of [inner, outer, far, near]) o.frustumCulled = false;

  nutMesh = new T.InstancedMesh(new T.IcosahedronGeometry(.06, 1), std(0xf0c481, { roughness: .5, flatShading: true }), 40); nutMesh.frustumCulled = false; nutMesh.count = 0; scene.add(nutMesh);

  lid = new T.Group(); const lp = []; for (let i = 0; i <= 240; i++) { const a = i / 240 * TAU, r = .955 + (i % 4 < 2 ? .018 : 0); lp.push(new T.Vector2(Math.cos(a) * r, Math.sin(a) * r)); }
  const red = std(0xe0382b, { roughness: .35 }), side = red; lidMats = red; const lm = mesh(new T.ExtrudeGeometry(new T.Shape(lp), { depth: .34, bevelEnabled: true, bevelSize: .03, bevelThickness: .03, bevelSegments: 3 }), red, 0, -.28, 0, lid); lm.rotation.x = -Math.PI / 2;
  const ring = mesh(new T.TorusGeometry(.8, .02, 8, 72), red, 0, .09, 0, lid); ring.rotation.x = Math.PI / 2; scene.add(lid);
  label = mesh(new T.CylinderGeometry(1.075, 1.075, 1.3, 96, 1, true), std(0xffffff, { transparent: true, roughness: .7 }), 0, 1.02, 0, scene); label.renderOrder = 7; labelIn = mesh(label.geometry, std(0xe9e4d8, { side: T.BackSide, transparent: true, roughness: .9 }), 0, 0, 0, label);
  document.fonts && Promise.all(['40px "Titan One"', '40px Lobster', '800 40px Nunito'].map(f => document.fonts.load(f))).then(() => dress()).catch(() => {});
  buildTools(); buildMess(); buildPets(); dress(); placeNuts(); addEventListener('resize', size);
}
const M4 = new (T ? T.Matrix4 : Object)();
function placeNuts() {
  let c = 0; const o = new T.Object3D();
  for (const n of nuts) if (n.hp > 0) { const h = H[n.j * W + n.i] * HMAX * .75 + .02, r = PR[n.j] + NR[n.j] * h; o.position.set(CO[n.i] * r, PY[n.j] + NY[n.j] * h, SI[n.i] * r); o.rotation.set(n.r, n.r * 2, n.r * 3); o.scale.set(n.z, n.z * .75, n.z * 1.1); o.updateMatrix(); nutMesh.setMatrixAt(c++, o.matrix); }
  nutMesh.count = c; nutMesh.instanceMatrix.needsUpdate = true;
}
let vw = 1, vh = 1, fit = 7, rail = 0; // rail: width taken by the tools when they stand down the side
function size() {
  vw = innerWidth; vh = innerHeight; ren.setSize(vw, vh, false); cam.aspect = vw / vh;
  const playing = !$('hud').hidden; rail = playing && matchMedia('(min-aspect-ratio: 4/7)').matches ? 66 : 0; const t = playing ? (rail ? Math.max(104, vh * .27) : 96 + vh * .13) : $('start').hidden ? 20 : $('start').firstElementChild.offsetHeight + 50, b = playing ? $('bot').offsetHeight - 12 : $('end').hidden ? $('start').lastElementChild.offsetHeight + 12 : $('card').offsetHeight + 20;
  const room = Math.max(120, vh - t - b), k = 2 * Math.tan(cam.fov * Math.PI / 360) / vh; // world units per px at distance 1
  fit = Math.max((playing ? 3.15 : 3.8) / (k * room), (playing ? rail ? 2.7 : 3.05 : 2.6) / (k * (Math.min(vw, 620) - rail))) + .5;
  cam.setViewOffset(vw, vh, rail / 2, (b - t) / 2, vw, vh); scene.fog.near = fit + 3; scene.fog.far = fit + 22; poke(); tutPlace(); // the haze starts well behind the jar however far back the camera sits
}
function poke(ms = 700) { wake = Math.max(wake, performance.now() + ms); }

/* ---------- Picking: which bit of the inside is under this pixel? ---------- */
const O = T && new V3(), R = T && new V3();
const inside = (x, y, z) => y > 0 && y < TOP && Math.hypot(x, z) < RW[Math.round(y / TOP * 256)];
function hits(px, py) {
  O.copy(cam.position); R.set(px / vw * 2 - 1, 1 - py / vh * 2, .5).unproject(cam).sub(O).normalize();
  const mid = -(O.x * R.x + (O.y - TOP / 2) * R.y + O.z * R.z), out = []; let was = false;
  for (let t = Math.max(.1, mid - 2); t < mid + 2; t += .03) {
    const now = inside(O.x + R.x * t, O.y + R.y * t, O.z + R.z * t);
    if (now !== was) { let a = t - .03, b = t; for (let i = 0; i < 9; i++) { const m = (a + b) / 2; inside(O.x + R.x * m, O.y + R.y * m, O.z + R.z * m) === was ? a = m : b = m; }
      const p = new V3(O.x + R.x * b, O.y + R.y * b, O.z + R.z * b); if (p.y < TOP - .004) out.push(contact(p)); was = now; }
  }
  return out;
}
function contact(p) {
  const r = Math.hypot(p.x, p.z); let j = 0, bd = 9; for (let k = 0; k < N; k++) { const d = (PR[k] - r) ** 2 + (PY[k] - p.y) ** 2; if (d < bd) { bd = d; j = k; } }
  return at(Math.atan2(p.z, p.x), j);
}
function at(th, j) { const c = Math.cos(th), s = Math.sin(th); return { th, j, i: ((Math.round(th / TAU * W) % W) + W) % W, p: new V3(PR[j] * c, PY[j], PR[j] * s), n: new V3(NR[j] * c, NY[j], NR[j] * s) }; }
function amount(c, r = 6) { let m = 0, n = 0; for (let j = Math.max(0, c.j - r); j <= Math.min(N - 1, c.j + r); j += 2) for (let i = -r; i <= r; i += 2) { m += H[j * W + ((c.i + i + W) % W)]; n++; } return m / n; }

/* ---------- Tool pose ---------- */
const UP = T && new V3(0, 1, 0);
function handle(c) { // direction from the contact point out through the mouth
  const r = Math.hypot(c.p.x, c.p.z) || 1e-3, fl = smooth(.35, .02, c.p.y) * smooth(1.02, .75, r), q = tool.q * (1 - fl), ca = Math.cos(view.az), sa = Math.sin(view.az);
  return new V3(c.p.x / r * q * Math.min(1, r) + ca * .42 * fl, Math.max(TOP + .1, c.p.y + 1.3), c.p.z / r * q * Math.min(1, r) + sa * .42 * fl).sub(c.p).normalize();
}
const pose = { on: false, lift: 1, p: T && new V3(), q: T && new T.Quaternion(), tp: T && new V3(), tq: T && new T.Quaternion() };
function setPose(c, u) {
  const z = c.n.clone().negate().addScaledVector(u, c.n.dot(u)); if (z.lengthSq() < 1e-4) z.set(1, 0, 0); z.normalize();
  const x = new V3().crossVectors(u, z); M4.makeBasis(x, u, z); pose.tq.setFromRotationMatrix(M4);
  pose.tp.copy(c.p).addScaledVector(c.n, Math.min(H[c.j * W + c.i], .5) * HMAX * .6 + .006);
  if (!pose.on && !pose.rest) { pose.p.copy(pose.tp); pose.q.copy(pose.tq); pose.lift = calm ? 0 : .6; } pose.on = true; poke();
}

/* ---------- Scraping ---------- */
const STREAK = Float32Array.from({ length: 64 }, () => .35 + Math.random() * 1.3);
function eachCell(c, center, reach, fn) {
  const jr = Math.ceil(reach * 1.35 / dS), j0 = Math.max(0, c.j - jr), j1 = Math.min(N - 1, c.j + jr);
  for (let j = j0; j <= j1; j++) {
    const Rj = PR[j], span = Rj <= reach * 1.05 ? W / 2 : Math.min(W / 2, Math.ceil(Math.asin(Math.min(1, reach / Rj)) / TAU * W * 1.1) + 1), y = PY[j] - center.y;
    if (Math.abs(y) > reach) continue;
    for (let d = -span; d < span; d++) { const i = (c.i + d + W) % W; fn(j * W + i, j, Rj * CO[i] - center.x, y, Rj * SI[i] - center.z); }
  }
  return [j0, j1];
}
let row0 = N, row1 = 0, scraped = 0;
function scrape(c, dir, dist, u) {
  const n = c.n, a = u.clone().addScaledVector(n, -u.dot(n)).normalize(), b = new V3().crossVectors(n, a), cr = new V3().crossVectors(n, dir);
  const { ra, rb, oa, id } = tool, box = id === 'knife' || id === 'spatula', steps = Math.min(dist, .08) / .035, keep = Math.pow(1 - Math.min(.9, tool.bite * jar.bite), steps);
  let got = 0, pushed = 0; const reach = Math.max(ra + Math.abs(oa), rb) + .02;
  const [j0, j1] = eachCell(c, c.p, reach, (k, j, x, y, z) => {
    const h = H[k]; if (h <= 0) return;
    const la = (x * a.x + y * a.y + z * a.z - oa) / ra, lb = x * b.x + y * b.y + z * b.z, q = (box ? la ** 4 : la * la) + (lb / rb) ** 2; if (q > 1) return;
    let w = 1 - smooth(.62, 1, q);
    if (id === 'fork' && Math.abs(Math.cos(lb * Math.PI / .075 + Math.PI / 2)) < .5) w *= .12;
    if (id === 'spatula' && h > .3) w *= .22;
    const dry = D[k]; if (dry > .01) { D[k] = Math.max(0, dry - w * steps * (id === 'fork' ? .4 : .012)); w *= 1 - dry * (1 - tool.dry); }
    const st = STREAK[(Math.floor((x * cr.x + y * cr.y + z * cr.z) / .011) + 640) & 63], left = tool.leave[ZONE[j]] * jar.film * st;
    if (h <= left) return;
    let cut = (h - left) * (1 - keep) * w; 
    let nh = h - cut; if (nh < .016) { cut = h; nh = 0; }
    H[k] = nh; const m = cut * AREA[j], ridge = .16 * smooth(.15, .55, h); got += m * (1 - ridge); pushed += m * ridge;
  });
  row0 = Math.min(row0, j0); row1 = Math.max(row1, j1);
  if (pushed > 1e-6) { // the wave that builds up in front of the tool
    const ext = Math.abs(dir.dot(a)) * ra + Math.abs(dir.dot(b)) * rb, f = c.p.clone().addScaledVector(dir, ext + .05).addScaledVector(a, oa * .8), rr = .1, cells = []; let sum = 0;
    const [k0, k1] = eachCell(c, f, rr + ext, (k, j, x, y, z) => { const d = Math.sqrt(x * x + y * y + z * z) / rr; if (d < 1) { const w = (1 - d * d) * (H[k] > .02 ? 1 : .08); cells.push(k, w); sum += w * AREA[j]; } });
    if (sum > 0) for (let i = 0; i < cells.length; i += 2) H[cells[i]] = Math.min(1, H[cells[i]] + cells[i + 1] * pushed / sum);
    row0 = Math.min(row0, k0); row1 = Math.max(row1, k1);
  }
  addLoad(got); scraped = got + pushed;
  for (const t of nuts) if (t.hp > 0) { const q = Math.hypot(PR[t.j] * CO[t.i] - c.p.x, PY[t.j] - c.p.y, PR[t.j] * SI[t.i] - c.p.z); if (q < Math.max(rb, .1) + .06) { if (t.hit !== feel.n) { t.hit = feel.n; bump(.95); } t.hp -= dist / tool.nut; if (t.hp <= 0) { addLoad(.012); stats.nuts++; ting(1400, .05); } } }
}

/* ---------- Input ---------- */
const ptr = new Map(); let stroke = null, orbit = null, playing = false, slow = 0;
const stats = { loads: 0, licks: 0, nuts: 0, time: 0, mine: 0, fed: 0, timed: false, clock: 0, splits: {} };
const cv = $('c');
const hand = e => e.pointerType === 'touch' ? 34 : 0; // the tool works just above your fingertip so you can see it
function choose(hs) { return hs.find(h => amount(h) > .008) || hs[hs.length - 1]; }
function limit(c) { // fingers are short
  const low = TOP - tool.reach; if (!tool.reach || c.p.y >= low) return c;
  if (performance.now() > slow) { suggest('spoon', 'Your finger can’t reach down there.'); slow = performance.now() + 4000; }
  let j = c.j; while (j > 0 && PY[j] < low) j--; return at(c.th, j);
}
cv.addEventListener('pointerdown', e => {
  e.preventDefault(); try { cv.setPointerCapture(e.pointerId); } catch (_) {} ptr.set(e.pointerId, { x: e.clientX, y: e.clientY, x0: e.clientX, y0: e.clientY, t0: performance.now() }); poke();
  if (!playing) return;

  if (ptr.size > 1) { for (const q of ptr.values()) q.spent = true; orbit = null; if (stroke && performance.now() - stroke.t0 < 250) load = stroke.had; endStroke(); return; } // a finger that landed just before its partner wasn't a scrape
  const m = e.pointerType === 'mouse'; if ((m && e.button === 2) || !startStroke(e.clientX, e.clientY - hand(e))) orbit = m ? 1 : null; // one finger never moves the jar; a mouse can still drag the background
});
function startStroke(x, y) {
  const hs = hits(x, y); if (!hs.length) return false; const c = limit(choose(hs)); stroke = { x, y, c, t0: performance.now(), had: load }; feel.n = Math.random(); feel.got = 0; setPose(c, handle(c));
  if (['knife', 'fork', 'spoon'].includes(tool.id) && amount(c) < .1) ting(tool.tone * 1.3, .06); return true;
}
let hinted = -1e9;
cv.addEventListener('contextmenu', e => e.preventDefault());
cv.addEventListener('pointermove', e => {
  const p = ptr.get(e.pointerId); if (!p) return; const ox = p.x, oy = p.y;
  if (ptr.size === 2) {
    const [a, b] = [...ptr.values()], d0 = Math.hypot(a.x - b.x, a.y - b.y); p.x = e.clientX; p.y = e.clientY;
    view.td = clamp(view.td * d0 / Math.max(20, Math.hypot(a.x - b.x, a.y - b.y)), .4, 1.3); turn((p.x - ox) / 2, (p.y - oy) / 2); return;
  }
  p.x = e.clientX; p.y = e.clientY; poke();
  if (orbit) return turn(p.x - ox, p.y - oy);
  if (stroke) return moveStroke(e.clientX, e.clientY - hand(e));
  if (!playing || p.spent) return; if (startStroke(e.clientX, e.clientY - hand(e))) return; // slid onto the jar from beside it
  if ((p.far = (p.far || 0) + Math.hypot(p.x - ox, p.y - oy)) > 60 && tutN < 0 && performance.now() - hinted > 20000) { hinted = performance.now(); say('Use two fingers to look around, or slide Turn jar.', 3500); }
});
const lift = e => {
  const p = ptr.get(e.pointerId), tap = e.type === 'pointerup' && playing && !act && p && !p.spent && ptr.size === 1 && performance.now() - p.t0 < 400 && Math.hypot(e.clientX - p.x0, e.clientY - p.y0) < 12 && onEvie(e.clientX, e.clientY);
  if (tap && stroke) { load = stroke.had; stroke = null; pose.on = false; fill(); } ptr.delete(e.pointerId); if (!ptr.size) orbit = null; endStroke(); if (tap) tapEvie();
};
const evieRay = new T.Raycaster();
function onEvie(x, y) { // a tap on her, not on the jar in front of her
  const P = pets.cat; if (!(beg.show > .5) || P.g.parent !== scene || hits(x, y).length) return false;
  return [[0, 0], [0, 16], [-16, 0], [16, 0], [0, -16]].some(([dx, dy]) => { evieRay.setFromCamera(new T.Vector2((x + dx) / vw * 2 - 1, 1 - (y + dy) / vh * 2), cam); return evieRay.intersectObject(P.g, true).some(q => q.object.isMesh); }); // fingers aren't exact
}
function tapEvie() {
  audio(); tutDid('dest'); if (held()) { if (!petOK()) return refuse(); if (load > tool.cap) dribble(); return feed('pet', load); }
  if (!beg.mode) { beg.mode = 'mew'; beg.t = 0; poke(1500); }
}
cv.addEventListener('pointerup', lift); cv.addEventListener('pointercancel', lift);
cv.addEventListener('wheel', e => { e.preventDefault(); view.td = clamp(view.td * Math.exp(e.deltaY * .001), .4, 1.3); poke(); }, { passive: false });
for (const t of ['touchstart', 'touchmove', 'gesturestart']) document.addEventListener(t, e => { if (e.target === cv || e.touches && e.touches.length > 1) e.preventDefault(); }, { passive: false });
function turn(dx, dy) { tutDid('turn', dx); view.taz += dx * .009; view.tel = clamp(view.tel + dy * .007, -.02, 1.4); $('turn').style.setProperty('--x', (tx += dx) + 'px'); viewLabel(); poke(); }
let tx = 0;
/* Notice when a tool is getting nowhere on what's in front of it, and point at a better one */
const advice = { len: 0, at: -1e9, dry: 0, amt: 0, nut: 0, n: 0, zone: [0, 0, 0, 0, 0] };
function resetAdvice() { advice.len = advice.dry = advice.amt = advice.nut = advice.n = 0; advice.zone.fill(0); }
function dryness(c) { let m = 0, n = 0; for (let j = Math.max(0, c.j - 4); j <= Math.min(N - 1, c.j + 4); j += 2) for (let i = -4; i <= 4; i += 2) { const k = j * W + ((c.i + i + W) % W); if (H[k] > .01) { m += D[k]; n++; } } return n ? m / n : 0; }
function judge(c, a, d, step) { // a, d: how much was there and how dried on, before this bit of the scrape
  const nut = tool.nut >= .5 && nuts.some(t => t.hp > 0 && Math.hypot(PR[t.j] * CO[t.i] - c.p.x, PY[t.j] - c.p.y, PR[t.j] * SI[t.i] - c.p.z) < .16);
  if (a < .012 && !nut) return; const lifts = Math.max(0, 1 - tool.leave[ZONE[c.j]] * jar.film / Math.max(a, .001)) * (1 - d * (1 - tool.dry)) * (tool.id === 'spatula' && a > .3 ? .22 : 1); // the share of it this tool can take off here
  if (lifts > .42 && !nut) { advice.len = Math.max(0, advice.len - step * .6); return; } advice.len += step; advice.dry += d; advice.amt += a; advice.nut += nut; advice.n++; advice.zone[ZONE[c.j]]++;
  if (advice.len < 2.4 || tutN >= 0 || performance.now() - advice.at < 20000) return;
  const dry = advice.dry / advice.n, amt = advice.amt / advice.n, stuck = advice.nut / advice.n > .5, z = advice.zone.indexOf(Math.max(...advice.zone)); resetAdvice();
  const [id, why] = stuck ? ['fork', 'That nut’s stuck fast.'] : dry > .4 ? ['fork', 'That bit’s dried on.'] : amt > .3 ? [z === 2 ? 'knife' : 'spoon', 'That’s a thick patch.'] : z < 2 ? ['finger', 'Tricky curve.'] : z > 2 && amt > .06 ? ['spoon', 'Hard to get into that corner.'] : ['spatula', 'Only a thin smear left.'];
  suggest(id, why);
}
function suggest(id, why) {
  const now = performance.now(); if (id === tool.id || (id === advice.last && now - advice.at < 75000)) return; advice.at = now; advice.last = id; // ignored once, leave it a while
  const t = TOOLS.find(o => o.id === id); say(why + ' Try ' + (id === 'finger' ? 'your finger.' : 'the ' + t.name.toLowerCase() + '.'), 4500);
  const b = $('t-' + id); b.classList.add('hint'); setTimeout(() => b.classList.remove('hint'), 6000);
}
function moveStroke(x, y) {
  const s = stroke, d = Math.hypot(x - s.x, y - s.y), n = clamp(Math.ceil(d / 5), 1, 30), sx = s.x, sy = s.y; let moved = 0; scraped = 0; let sum = 0;
  for (let i = 1; i <= n; i++) {
    const hs = hits(sx + (x - sx) * i / n, sy + (y - sy) * i / n); if (!hs.length) continue;
    let c = hs[0], bd = 9; for (const h of hs) { const q = h.p.distanceTo(s.c.p); if (q < bd) { bd = q; c = h; } }
    c = limit(c); const dir = c.p.clone().sub(s.c.p), l = dir.length(); if (l < .012) continue;
    const u = handle(c); if (l < .55) { const parts = Math.ceil(l / .06); dir.normalize();
      for (let k = 1; k <= parts; k++) { const m = k === parts ? c : contact(s.c.p.clone().lerp(c.p, k / parts)); if (rough(l / parts, feel.got)) continue; const a0 = amount(m, 4), d0 = dryness(m); scrape(m, dir, l / parts, u); judge(m, a0, d0, l / parts); sum += feel.got = scraped; } moved += l; }
    s.c = c; setPose(c, u);
  }
  s.x = x; s.y = y; if (row1 >= row0) { pushTex(row0, row1); row0 = N; row1 = 0; }
  if (nuts.length) placeNuts();
  noiseLevel(moved, sum); fill(); ooze();
  if (load >= tool.cap && !s.full) { s.full = true; say(tool.name + (opt.licks === 'off' ? '’s full. Empty it, or keep piling it on.' : goesTo() === 'me' ? '’s full. Lift off to eat it, or keep piling it on.' : '’s full. Lift off for ' + petName() + ', or keep piling it on.'), 3600); buzz(18); }
}
function endStroke() {
  if (!stroke) return; const c = stroke.c; stroke = null; pose.on = false; measure();
  if (stats.timed && !stats.clock) stats.clock = .001; // even a quick first flick starts the clock
  if (load > tool.cap) dribble();
  if (load > .004) { tutDid('feed'); if (opt.licks === 'every' || (opt.licks === 'full' && load >= tool.cap * .98)) feed(goesTo(), load); }
  if (opt.licks !== 'full') load = 0; fill(); if (held() && !handed && tutN < 0) { handed = true; try { localStorage.pbHand = '1'; } catch (_) {} say(petOK() ? 'No need to fill it. Tap Evie to feed her, or tap Eat.' : 'No need to fill it. Tap Eat any time.', 4500); } hud(); save(); poke(900);
  if (cleanPct() >= 99.3 && !won) { won = true; finish(); }
}
/* How a spread feels. grit: 0 silky to 1 crunchy, from its nuts and crumbs. cling: 0 loose to 1 sticky. Gritty jars make the tool catch, hop and crackle; sticky ones make it lag behind your finger */
const feel = { grit: 0, cling: 0, next: .3, skip: 0, jolt: 0, side: 1, at: 0, bumps: 0, got: 0, n: 0 };
function setFeel() { feel.grit = clamp(jar.nuts / 40 + (jar.fleck || 0) * .5, 0, 1); feel.cling = clamp((1.14 - jar.bite) / .32, 0, 1); feel.next = .3; feel.skip = 0; }
function bump(v) { const now = performance.now(); if (now - feel.at < 50) return; feel.at = now; feel.bumps++; feel.jolt = Math.min(1, v * (tool.id === 'finger' || tool.id === 'spatula' ? .55 : 1)); feel.side = Math.random() < .5 ? -1 : 1; feel.skip = .05 * v; crackle(v); buzz(Math.round(5 + 11 * v)); poke(300); }
function rough(l, got) { // called for every bit of travel; true while the tool is riding over something
  if (got > 1e-5 && feel.grit > .04 && (feel.next -= l * feel.grit) < 0) { feel.next = span(.1, .42); bump(span(.25, .6) * (.5 + .5 * feel.grit)); }
  if (feel.skip > 0) { feel.skip -= l; return true; } return false;
}
let won = false;
function held() { return opt.licks === 'full' && load > .004 && !stroke; } // a part-full tool waiting: tapping a face hands it over
function goesTo() { return petOK() ? opt.who : 'me'; } // who gets a full scoop; tapping Evie or Eat overrides it


$('eat').onclick = () => { audio(); if (act || !playing) return; tutDid('dest'); if (held()) return feed('me', load); say('Scrape some up first.'); };


/* ---------- Sound ---------- */
let ac, gain, band, muted = !opt.sound;
function audio() { try { if (!ac) { ac = new (window.AudioContext || window.webkitAudioContext)(); const b = ac.createBuffer(1, ac.sampleRate * 2, ac.sampleRate), d = b.getChannelData(0); let l = 0; for (let i = 0; i < d.length; i++) { l = l * .6 + (Math.random() * 2 - 1) * .4; d[i] = l * (.7 + .3 * Math.sin(i / 900)); } const s = ac.createBufferSource(); s.buffer = b; s.loop = true; band = ac.createBiquadFilter(); band.type = 'bandpass'; band.Q.value = 1.1; gain = ac.createGain(); gain.gain.value = 0; s.connect(band).connect(gain).connect(speaker()); s.start(); loadClips(); } if (navigator.audioSession) navigator.audioSession.type = 'playback'; ac.resume(); } catch (_) { ac = null; } }
let crackB;
function crackle(v) { // a few tiny snaps, like a tool going over nut bits
  if (!ac || muted) return; if (!crackB) { crackB = ac.createBuffer(1, Math.round(ac.sampleRate * .03), ac.sampleRate); const d = crackB.getChannelData(0); for (let i = 0; i < d.length; i++) d[i] = (Math.random() * 2 - 1) * Math.exp(-i / d.length * 7); }
  for (let i = 0, n = 1 + Math.round(v * 3 * Math.random() + v); i < n; i++) { const s = ac.createBufferSource(), f = ac.createBiquadFilter(), q = ac.createGain(); s.buffer = crackB; s.playbackRate.value = span(.55, 1.3); f.type = 'bandpass'; f.frequency.value = span(900, 3400); f.Q.value = 1.1; q.gain.value = v * span(.25, .6) / (1 + i * .4); s.connect(f).connect(q).connect(speaker()); s.start(ac.currentTime + i * span(.012, .03)); }
}
function noiseLevel(m, got) { if (!ac || muted) return; const t = ac.currentTime, wet = clamp(got * 60, 0, 1); band.frequency.setTargetAtTime(tool.tone * (1 - wet * .62) * (.85 + Math.min(m, .5)) * (1 + wet * (.55 * feel.grit * span(.4, 1.6) - .3 * feel.cling)), t, .03); gain.gain.cancelScheduledValues(t); gain.gain.setTargetAtTime(clamp(m * 2, 0, .32) * (1 - wet * .35 * (1 - feel.grit) + wet * feel.grit * span(-.35, .3)), t, .02); gain.gain.setTargetAtTime(0, t + .07, .05); }
function beep(f0, f1, len, v, type = 'sine') { if (!ac || muted) return; const o = ac.createOscillator(), g = ac.createGain(), t = ac.currentTime; o.type = type; o.frequency.setValueAtTime(f0, t); o.frequency.exponentialRampToValueAtTime(f1, t + len); g.gain.setValueAtTime(v, t); g.gain.exponentialRampToValueAtTime(.0001, t + len); o.connect(g).connect(speaker()); o.start(t); o.stop(t + len); }
const ting = (f, v) => { beep(f, f * .995, .35, v); beep(f * 2.76, f * 2.75, .2, v * .4); };
/* Recorded sounds, unpacked the first time audio starts */
let vol; const LOUD = .72; // everything goes through here
function speaker() { if (!vol) { vol = ac.createGain(); vol.gain.value = LOUD * opt.vol; vol.connect(ac.destination); } return vol; }
const clips = {};
function loadClips() { for (const k in SOUNDS) { const s = atob(SOUNDS[k]), u = new Uint8Array(s.length); for (let i = 0; i < s.length; i++) u[i] = s.charCodeAt(i); ac.decodeAudioData(u.buffer, b => { clips[k] = b; }, () => {}); } }
function clip(k, v, vary = .06, soft) { if (!ac || muted || !clips[k]) return; const s = ac.createBufferSource(), q = ac.createGain(); s.buffer = clips[k]; s.playbackRate.value = 1 + (Math.random() * 2 - 1) * vary; q.gain.value = v; let o = s.connect(q); if (soft) { const f = ac.createBiquadFilter(); f.type = 'lowpass'; f.frequency.value = soft; f.Q.value = .5; o = q.connect(f); q.gain.setValueAtTime(0, ac.currentTime); q.gain.linearRampToValueAtTime(v, ac.currentTime + .09); } o.connect(speaker()); s.start(); }
/* Her purr: a loop that is always running, with only the volume moving. At first it comes in short faint bursts at random; the more she eats, the longer, louder and steadier it gets */
let purrG;
function purr(level) { if (!ac || !clips.purr) return; if (!purrG) { const s = ac.createBufferSource(); s.buffer = clips.purr; s.loop = true; s.loopStart = .15; s.loopEnd = 13.65; purrG = ac.createGain(); purrG.gain.value = 0; s.connect(purrG).connect(speaker()); s.start(); } purrG.gain.setTargetAtTime(muted || !opt.evie ? 0 : level, ac.currentTime, muted ? .02 : .35); }
document.addEventListener('visibilitychange', () => { if (ac) document.hidden ? ac.suspend() : ac.resume(); });
const joy = () => stats.licks ? clamp(.12 + .88 * (stats.fed || 0) / (mass0 * .3), 0, 1) : 0; // a third of the jar makes her as happy as she gets
const span = (a, b) => a + (b - a) * Math.random(), mixN = (a, b, k) => a + (b - a) * k, pr = { on: false, left: 0, wob: 1, goal: 1, at: 0 };
function purrTick(now, quiet) {
  const dt = Math.min(1, (now - pr.at) / 1000); if (dt < .15) return; pr.at = now; const J = joy(), hungry = (now - beg.fedAt) / 1000;
  if (!J || quiet) { pr.on = false; pr.left = span(.4, 1.2); return purr(0); }
  if (act && act.mode === 'lick' && act.lap >= 0 && !act.pr) { act.pr = true; pr.on = true; pr.left = mixN(1.6, 9, J) * span(.7, 1.3); } // a lick always sets her off
  if ((pr.left -= dt) < 0) { pr.on = !pr.on; pr.left = pr.on ? mixN(1, 12, J) * span(.5, 1.6) : mixN(15, .7, J ** .6) * span(.25, 1) * span(.6, 2.2) * (1 + Math.min(2, hungry / 45)); }
  if (Math.random() < dt * 2.5) pr.goal = 1 + span(-1, 1) * mixN(.6, .15, J); pr.wob += (pr.goal - pr.wob) * Math.min(1, dt * 3);
  purr(pr.on ? (.016 + .6 * J ** 1.5) * (.7 + .3 * beg.glow) * pr.wob : 0);
}
const lap = () => clip('lick', .6), slurp = () => clip('slurp', .7), meow = urge => { if (opt.evie) clip('meow', .1 + .06 * urge, .08, 2000); }; // rounded off so it isn't shrill

/* ---------- Interface ---------- */
let msgT; function say(t, ms = 3200) { const m = $('msg'), w = $('row'), b = $('bot'); m.textContent = t; m.style.bottom = $('hud').offsetHeight - (w.offsetTop + (w.offsetParent === b ? b.offsetTop : 0)) + 12 + 'px'; m.style.right = 12 + (rail ? rail + 4 : 0) + 'px'; $('msg').classList.remove('off'); clearTimeout(msgT); msgT = setTimeout(() => $('msg').classList.add('off'), ms); }
$('tools').innerHTML = TOOLS.map(t => `<button id="t-${t.id}" aria-pressed="false"><i></i><svg viewBox="0 0 40 40" aria-hidden="true">${t.svg}</svg><b>${t.name}</b></button>`).join('');
function pick(t, quiet) { endStroke(); resetAdvice(); for (const o of TOOLS) $('t-' + o.id).classList.remove('hint'); tool.held = opt.licks === 'full' ? load : 0; tool = t; for (const o of TOOLS) $('t-' + o.id).setAttribute('aria-pressed', o === t); load = t.held || 0; poke(1200); if (!quiet) say(t.tip); fill(); }
function emptyAll() { load = 0; for (const o of TOOLS) o.held = 0; }
TOOLS.forEach(t => $('t-' + t.id).onclick = () => { audio(); pick(t); tutDid('tool'); });
let handed = false; try { handed = localStorage.pbHand === '1'; } catch (_) {}
function offer() { $('eat').hidden = opt.licks !== 'full'; $('eat').classList.toggle('none', load <= .004); }
function fill() { offer(); for (const o of TOOLS) $('t-' + o.id).firstElementChild.style.transform = `scaleY(${Math.min(1, (o === tool ? load : o.held || 0) / o.cap).toFixed(2)})`; }

/* Racing the clock: starts on your first scrape, pauses when you leave the page, and keeps your best time to each mark for every jar */
const MARKS = [50, 75, 90, 100], mark = m => m === 100 ? 'spotless' : m + '%', clockT = (s, d) => { s = d ? Math.floor(s * 10) / 10 : Math.floor(s); return Math.floor(s / 60) + ':' + (s % 60).toFixed(d ? 1 : 0).padStart(d ? 4 : 2, '0'); };
let timing = false, times = {}, tick = 0; try { timing = localStorage.pbTimed === '1'; times = JSON.parse(localStorage.pbTimes || '{}') || {}; } catch (_) {}
function timerUI() {
  const b = times[jar.id] || {}, far = [...MARKS].reverse().find(m => b[m]); $('timed').setAttribute('aria-checked', timing);
  $('timed').innerHTML = `<span>Timer<small>${!timing ? 'Race the clock while you scrape' : far ? `Your best to ${mark(far)}: ${clockT(b[far])}` : 'No times on this jar yet'}</small></span><i></i>`;
}
$('timed').onclick = () => { timing = !timing; try { localStorage.pbTimed = timing ? '1' : '0'; } catch (_) {} timerUI(); };
function clockTick(now) {
  const dt = Math.min(1, Math.max(0, (now - tick) / 1000)); tick = now; if (!stats.timed || !playing || paused || document.hidden) return;
  if ((stats.clock || stroke) && (tutN < 0 || tutSolo)) stats.clock += dt; // the clock waits for the walkthrough
  const s = clockT(stats.clock, true); if ($('clock').textContent !== s) $('clock').textContent = s;
}
function splits(p) {
  $('timer').hidden = !stats.timed; if (!stats.timed) return; const b = times[jar.id] = times[jar.id] || {}; let note = '';
  for (const m of MARKS) if (p >= (m === 100 ? 99.3 : m) && !stats.splits[m]) {
    const t = stats.clock, was = b[m]; stats.splits[m] = { t, was: was || 0 }; if (!was || t < was) { b[m] = t; try { localStorage.pbTimes = JSON.stringify(times); } catch (_) {} }
    note = `${cap(mark(m))} in ${clockT(t)}. ` + (!was ? 'First time on the board.' : t < was ? 'New best!' : `Your best is ${clockT(was)}.`);
  }
  if (note) { say(note, 3500); ting(1320, .1); } const next = MARKS.find(m => !stats.splits[m]); $('split').textContent = !next ? '' : b[next] ? `${mark(next)} best ${clockT(b[next])}` : 'Next: ' + mark(next);
}
function hud() {
  const p = cleanPct(); $('pct').textContent = (p >= 99.3 ? 100 : Math.floor(p)) + '%';

  offer();
  $('find').hidden = p < 75 || p >= 99.3; $('snd').hidden = !$('find').hidden && vw < 420; // sound is in Settings too; Done has to stay
  if (playing) splits(p);
}
function viewLabel() { $('view').textContent = view.tel > .8 ? 'Side on' : 'Look in'; }
$('view').onclick = () => { tutDid('view'); view.tel = view.tel > .8 ? .2 : 1.2; viewLabel(); poke(1500); };
function setSound(on) { opt.sound = on; muted = !on; $('snd').setAttribute('aria-pressed', on); $('on').style.display = on ? '' : 'none'; $('offx').style.display = on ? 'none' : ''; keepOpt(); setUI(); }
$('snd').onclick = () => { audio(); setSound(muted); };

/* ---------- Settings ---------- */
let sure = 0;
function setUI() {
  for (const [id, on] of [['o-sound', opt.sound], ['o-evie', opt.evie], ['o-monster', opt.monster], ['o-buzz', opt.buzz]]) $(id).setAttribute('aria-checked', on);
  $('o-vol').value = Math.round(opt.vol * 100); $('o-vol').disabled = $('o-evie').disabled = !opt.sound;
  $('whorow').hidden = opt.licks === 'off'; for (const b of $('o-who').children) b.setAttribute('aria-pressed', b.dataset.v === opt.who);
  for (const b of $('o-licks').children) b.setAttribute('aria-pressed', b.dataset.v === opt.licks);
  $('lickway').textContent = { every: 'You or Evie licks the tool after each scrape.', full: 'The tool fills up as you go. Tap Evie or Eat to empty it sooner.', off: 'Just scrape. The tool empties itself when you lift it.' }[opt.licks];
}
function openSet() { audio(); endStroke(); sure = 0; $('o-over').textContent = 'Start this jar over'; paused = true; for (const id of ['o-how', 'o-over', 'o-shelf']) $(id).hidden = !playing; setUI(); $('set').hidden = false; $('o-close').focus({ preventScroll: true }); }
function closeSet() { $('set').hidden = true; paused = false; poke(); }
$('gear').onclick = $('gear2').onclick = openSet; $('o-close').onclick = closeSet; $('set').onclick = e => { if (e.target === $('set')) closeSet(); };
$('o-sound').onclick = () => { setSound(!opt.sound); if (opt.sound) lap(); };
$('o-vol').oninput = e => { opt.vol = e.target.value / 100; if (vol) vol.gain.setTargetAtTime(LOUD * opt.vol, ac.currentTime, .02); keepOpt(); }; $('o-vol').onchange = () => lap();
$('o-monster').onclick = () => { opt.monster = !opt.monster; if (opt.monster) chase.next = 1; else { chase.t = -1; rawr(false); } keepOpt(); setUI(); }; // switching it on calls it over
$('o-evie').onclick = () => { opt.evie = !opt.evie; keepOpt(); setUI(); meow(0); };
$('o-buzz').onclick = () => { opt.buzz = !opt.buzz; keepOpt(); setUI(); buzz(18); };
for (const b of $('o-who').children) b.onclick = () => { opt.who = b.dataset.v; keepOpt(); setUI(); };
for (const b of $('o-licks').children) b.onclick = () => { opt.licks = b.dataset.v; if (opt.licks !== 'full') { emptyAll(); } fill(); keepOpt(); setUI(); };
$('o-how').onclick = () => { closeSet(); tutStart(); };
$('o-over').onclick = () => { if (!sure) { sure = 1; $('o-over').textContent = 'Tap again to start over'; return; } closeSet(); play(null); begin(true); };
$('o-shelf').onclick = () => { closeSet(); if (tutN >= 0) tutEnd(); saveNow(); const p = cleanPct(); toShelf(jar); if (p > .5) { $('resume').hidden = false; $('resume').textContent = `Keep scraping ${jar.brand} (${Math.floor(p)}% clean)`; $('open').classList.remove('go'); size(); } };
if (!navigator.vibrate) $('buzzrow').hidden = true;
addEventListener('keydown', e => { if (e.key === 'Escape' && !$('set').hidden) closeSet(); });
let pulseT = 0;
$('find').onclick = () => { // swing round to wherever the most is left
  const bin = new Float32Array(16); let floor = 0, wall = 0;
  for (let j = 0; j < N; j++) for (let i = 0; i < W; i++) if (H[j * W + i] > .018) { if (ZONE[j] > 2) floor += AREA[j]; else { bin[i >> 5] += AREA[j]; wall += AREA[j]; } }
  const best = bin.indexOf(Math.max(...bin)); if (floor > wall) view.tel = 1.2; else { let d = (best + .5) / 16 * TAU - view.taz; d -= Math.round(d / TAU) * TAU; view.taz += d; view.tel = .25; } viewLabel();
  pulseT = performance.now() + 3200; poke(3400); const left = nuts.filter(n => n.hp > 0).length; say(left && dirtyNow / dirty0 < .02 ? `${left} stuck nuts to go` : 'Leftover bits are glowing red.');
};
const tb = $('turn'); let td = null;
tb.addEventListener('pointerdown', e => { td = e.clientX; tb.setPointerCapture(e.pointerId); }); tb.addEventListener('pointermove', e => { if (td !== null) { turn(e.clientX - td, 0); td = e.clientX; } }); tb.addEventListener('pointerup', () => td = null); tb.addEventListener('pointercancel', () => td = null);
addEventListener('keydown', e => { if (!playing || paused) return; if (e.key === 'ArrowLeft') turn(-22, 0); else if (e.key === 'ArrowRight') turn(22, 0); else if (e.key === 'ArrowUp') turn(0, 18); else if (e.key === 'ArrowDown') turn(0, -18); else if (TOOLS[e.key - 1]) pick(TOOLS[e.key - 1]); });

/* ---------- First-time walkthrough: a floating tip that waits for you to try each thing ---------- */
const TUT = [
  { on: 'jar', do: 'feed', say: () => 'Drag one finger to scrape' + (opt.licks === 'off' ? ', then lift off.' : opt.licks === 'full' ? `. When the ${tool.name.toLowerCase()} is full, lift off and ${goesTo() === 'me' ? 'you eat it' : 'Evie licks it clean'}.` : `. Lift off and ${goesTo() === 'me' ? 'you eat it' : 'Evie licks it clean'}.`) + (!tutSolo ? '' : (petOK() && opt.licks === 'full' && goesTo() === 'me' ? ' Tap Evie to share.' : '') + ' Use two fingers to look around.') },
  { on: 'dest', do: 'dest', say: () => petOK() ? 'You don’t have to fill it up. Tap Evie to feed her what’s on the tool, or tap Eat to have it yourself.' : 'You don’t have to fill it up. Tap Eat any time.' },
  { on: 'turn', do: 'turn', say: () => 'Slide here to turn the jar. Or use two fingers to look around and zoom.' },
  { on: 'view', do: 'view', say: () => 'Tap Look in to see down to the bottom.' },
  { on: 'tools', do: 'tool', say: () => 'Try another tool. Each one scrapes differently' + (opt.licks === 'full' ? ', and keeps its scoop when you switch.' : '.') },
  { on: '', do: 'end', say: () => 'You’re all set. Scrape the jar as clean as you can!' } ];
let tutN = -1, tutAt = 0, tutMove = 0, tutShown = null, tutHide = null;
let tutSolo = false; // first game: just the scraping tip, gone after one scrape. How to play runs the whole set
function tutStart(solo = false) { tutSolo = solo; tutN = 0; tutMove = tutAt = 0; tutShown = null; }
function tutEnd() { tutN = -1; try { localStorage.pbTut = '1'; } catch (_) {} }
function tutDid(what, n = 1) {
  const s = TUT[tutN]; if (!s || s.do !== what || tutAt) return; if (what === 'turn' && (tutMove += Math.abs(n)) < 70) return;
  if (tutSolo) { tutEnd(); setTimeout(() => { if (playing && !paused && tutN < 0) say('Use two fingers to look around, or slide Turn jar.', 5000); }, 6500); return; }
  tutMove = 0; tutAt = performance.now() + (what === 'turn' || what === 'view' ? 1100 : 350); if (what !== 'feed') beep(660, 990, .1, .05);
}
function tutTick(now) {
  if (tutAt && now > tutAt && !act && !stroke) { tutAt = 0; tutN++; if (opt.licks !== 'full' && TUT[tutN] && TUT[tutN].do === 'dest') tutN++; }
  const s = playing ? TUT[tutN] : null, hide = !s || paused || !!tutAt || !!act || !!stroke || !!openT; if (s === tutShown && hide === tutHide) return; tutShown = s; tutHide = hide;
  for (const e of document.querySelectorAll('.tutring')) e.classList.remove('tutring'); $('tut').hidden = $('swipe').hidden = true; if (hide) return;
  $('tutsay').textContent = s.say(); $('tutn').textContent = tutSolo ? '' : `${tutN + 1} of ${TUT.length}`; $('tutskip').textContent = tutSolo ? 'Got it' : tutN === TUT.length - 1 ? 'Start scraping' : 'Skip'; $('tut').hidden = false; tutPlace();
}
function tutPlace() {
  const s = TUT[tutN]; if (!s || !playing || $('tut').hidden) return; const el = $('tut'), jarX = vw / 2 - rail / 2, row = $('row').getBoundingClientRect(), wide = Math.min(320, vw - 24 - (rail ? rail + 8 : 0)); el.style.width = wide + 'px';
  const q = !s.on || s.on === 'jar' ? null : $(s.on), b = q && q.getBoundingClientRect(), tall = el.offsetHeight, mid = b ? b.left + b.width / 2 : jarX; if (q) q.classList.add('tutring');
  const side = s.on === 'tools' && rail > 0, x = side ? b.left - wide - 14 : clamp((!q || rail ? jarX : mid) - wide / 2, 12, vw - wide - 12), y = side ? row.top - tall - 40 : row.top - tall - 14;
  el.style.transform = `translate(${x}px,${y}px)`; el.dataset.tip = !q || s.on === 'tools' && !side ? '' : side ? 'right' : s.on === 'dest' ? '' : 'down'; el.style.setProperty('--tip', clamp(mid - x, 24, wide - 24) + 'px');
  if (s.on === 'jar') { const v = new V3(0, TOP * .55, 0).project(cam); $('swipe').hidden = false; $('swipe').style.transform = `translate(${jarX}px,${(1 - v.y) / 2 * vh}px)`; }
}
$('tutskip').onclick = tutEnd;
$('how').onclick = () => { begin(true); $('msg').classList.add('off'); tutStart(); };

let openT = 0;
function begin(fresh) {
  audio(); if (fresh) { clearMess(); fillJar(); Object.assign(stats, { spilt: 0, loads: 0, licks: 0, nuts: 0, time: 0, mine: 0, fed: 0, timed: timing, clock: 0, splits: {} }); won = false; } emptyAll(); pushTex(); placeNuts();
  $('start').hidden = $('end').hidden = true; $('hud').hidden = false; playing = true; openT = performance.now(); view.tel = .45; view.td = 1; viewLabel(); size(); pick(tool, true); hud(); poke(2500);
  beep(500, 900, .12, .08); let seen = false; try { seen = localStorage.pbTut === '1'; } catch (_) {} if (!seen) tutStart(true); else say('One finger to scrape, two fingers to look around.', 5000); if (fresh) save();
}
$('shelf').innerHTML = JARS.map(j => `<button id="j-${j.id}" style="background:${j.bg};color:${j.fg}"><b>${j.brand}</b><small>${j.kind}</small></button>`).join('');
function choosejar(j, quiet) {
  jar = j; setShape(j.shape); for (const o of JARS) $('j-' + o.id).setAttribute('aria-pressed', o === j); $('about').textContent = j.about; timerUI();
  clearMess(); if (!quiet) { fillJar(); dress(); pushTex(); placeNuts(); poke(); }
}
JARS.forEach(j => $('j-' + j.id).onclick = () => { choosejar(j); $('j-' + j.id).scrollIntoView({ inline: 'center', block: 'nearest', behavior: calm ? 'auto' : 'smooth' }); });
$('open').onclick = () => begin(true); $('resume').onclick = () => { if (restore()) { dress(); begin(false); } else begin(true); };
$('done').onclick = () => { if (tutN >= 0) tutEnd(); finish(); }; $('back').onclick = () => { $('end').hidden = true; $('hud').hidden = false; playing = true; size(); hud(); };
function toShelf(j) { playing = false; play(null); mew(false); $('hud').hidden = $('end').hidden = true; $('start').hidden = false; $('resume').hidden = true; $('open').classList.add('go'); openT = 0; lid.visible = label.visible = true; won = false; choosejar(j); lid.position.y = TOP; lid.rotation.y = 0; label.material.opacity = labelIn.material.opacity = 1; label.position.x = label.position.z = 0; view.az = view.taz = 0; view.tel = .2; view.td = 1; size(); }
$('again').onclick = () => toShelf(JARS[(JARS.indexOf(jar) + 1) % JARS.length]);
function finish() {
  measure();
  const p = cleanPct(), full = p >= 99.3; playing = false; play(null); if (full) { H.fill(0); for (const n of nuts) n.hp = 0; pushTex(); placeNuts(); } $('hud').hidden = true; $('end').hidden = false;
  const [r, n] = full ? ['Spotless', 'You could put flowers in it.'] : p >= 95 ? ['Nearly spotless', 'One stubborn smear away from perfect.'] : p >= 80 ? ['Ready to recycle', 'A quick rinse and it can go in the bin.'] : p >= 50 ? ['Good for one more sandwich', 'There’s still plenty stuck in there.'] : ['Back in the cupboard', 'Somebody else can deal with it.'];
  let best = 0; try { best = +localStorage.pbBest || 0; if (p > best) localStorage.pbBest = p; } catch (_) {}
  $('rank').textContent = r; $('note').textContent = n + (best && best < 99.3 && p < best ? ` Your best is ${Math.floor(best)}%.` : '') + (stats.spilt > .001 ? ` The tablecloth got ${grams(stats.spilt).replace('Under', 'under')}.` : '');
  const t = Math.round(stats.timed ? stats.clock : stats.time), cells = [[(full ? 100 : Math.floor(p)) + '%', 'clean'], [stats.licks, stats.licks === 1 ? 'Evie lick' : 'Evie licks'], [stats.mine || 0, stats.mine === 1 ? 'lick for you' : 'licks for you'], [Math.floor(t / 60) + ':' + String(t % 60).padStart(2, '0'), 'time']];
  $('times').hidden = !stats.timed; $('times').innerHTML = MARKS.map(m => { const s = stats.splits[m], b = (times[jar.id] || {})[m]; return `<div class="${s && (!s.was || s.t < s.was) ? 'new' : ''}"><small>${cap(mark(m))}</small><b>${s ? clockT(s.t) : '–'}</b><small>${s && !s.was ? 'first time' : s && s.t < s.was ? 'new best' : b ? 'best ' + clockT(b) : ''}</small></div>`; }).join('');
  $('stats').innerHTML = cells.map(c => `<div><b>${c[0]}</b>${c[1]}</div>`).join(''); $('back').hidden = full; $('again').classList.toggle('full', full);
  if (full) { [660, 880, 1320].forEach((f, i) => setTimeout(() => ting(f, .12), i * 140)); try { localStorage.removeItem('pbJar'); } catch (_) {} }
  view.tel = .3; view.td = 1; size();
}
/* Save the jar so a phone call or a closed tab doesn't lose it */
let saveT; const enc = a => { let s = ''; for (let i = 0; i < a.length; i++) s += String.fromCharCode(Math.round(a[i] * 255)); return btoa(s); }, dec = (s, a) => { s = atob(s); for (let i = 0; i < a.length; i++) a[i] = s.charCodeAt(i) / 255; };
function saveNow() { clearTimeout(saveT); if (won || stroke) return; try { localStorage.pbJar = JSON.stringify({ v: 2, id: jar.id, h: enc(H), d: enc(D), mass0, dirty0, nuts, stats, mess }); } catch (_) {} }
function save() { clearTimeout(saveT); saveT = setTimeout(() => { if (playing) saveNow(); }, 700); }
function restore() { try { const s = JSON.parse(localStorage.pbJar || 'null'); if (!s || s.v !== 2) return false; choosejar(JARS.find(j => j.id === s.id), true); dec(s.h, H); dec(s.d, D); ({ mass0, dirty0, nuts } = s); stats.spilt = 0; Object.assign(stats, s.stats); mess = s.mess || []; drawMess(); measure(); return true; } catch (_) { return false; } }

/* ---------- Evie ----------
   Drawn in their own little scene on top of the jar. They pop up from behind the
   toolbar, lick the utensil clean, smack their lips and duck away again. */
const PETS = {
  // Evie, a seal bicolor Ragdoll
  cat: { name: 'Evie', svg: '<path d="M9 5l19 11-17 16zM55 5L36 16l17 16z" fill="#4e3a30"/><path d="M14 12l8 6-8 7zM50 12l-8 6 8 7z" fill="#b58a7c"/><path d="M32 11c13 0 21 9 28 24-5 14-15 26-28 26S9 49 4 35c7-15 15-24 28-24z" fill="#dcc6ad"/><path d="M32 11c12 0 20 8 25 21l-6 8H13l-6-8c5-13 13-21 25-21z" fill="#8d7566"/><ellipse cx="19" cy="35" rx="12" ry="9" fill="#5f493d"/><ellipse cx="45" cy="35" rx="12" ry="9" fill="#5f493d"/><path d="M32 18l4.5 8v12c6 2 14.500 3 19.500 5-6 12-14 18-24 18S14 55 8 43c5-2 13.500-3 19.500-5v-12z" fill="#fff9ef"/><circle cx="19" cy="35" r="5.6" fill="#a9d3e8"/><circle cx="45" cy="35" r="5.6" fill="#a9d3e8"/><circle cx="19" cy="35" r="3.8" fill="#1c1210"/><circle cx="45" cy="35" r="3.8" fill="#1c1210"/><circle cx="20.5" cy="33.4" r="1.4" fill="#fff"/><circle cx="46.5" cy="33.4" r="1.4" fill="#fff"/><path d="M29 43h6l-3 3.6z" fill="#1b1311"/><path d="M26 49c2 3 5 2 6-1 1 3 4 4 6 1" fill="none" stroke="#33231d" stroke-width="1.6" stroke-linecap="round"/>' }
};
const ME = {}; // your own hand, for holding the utensil
const petKind = 'cat'; let ps, pcam, pets = {}, act = null, petTools = {}, petBlob;
const petName = () => 'Evie', cap = s => s[0].toUpperCase() + s.slice(1);
const petOK = () => jar.pet !== false;
function ball(m, x, y, z, sx, sy, sz, p) { const o = mesh(ball.g = ball.g || new T.SphereGeometry(1, 24, 18), m, x, y, z, p); o.scale.set(sx, sy, sz); return o; }
/* Fur is only paint: fine strands that pick up the colour at their root and carry it along the lie of the coat, which also feathers the markings */
const PAINT_FUR = false; // she reads as a cartoon: clean shapes of colour, no hairs
function strands(c, w, h, n, len, dir, lo, hi, thick = 1.6) { if (!PAINT_FUR) return;
  const px = c.getImageData(0, 0, w, h).data; c.lineCap = 'round';
  for (let q = 0; q < n; q++) { const x = Math.random() * w, y = Math.random() * h, i = 4 * (Math.floor(y) * w + Math.floor(x)), k = lo + (hi - lo) * Math.random(), [dx, dy] = dir(x, y), L = len * (.6 + .8 * Math.random()), b = (Math.random() - .5) * .5, ex = (dx - dy * b) * L, ey = (dy + dx * b) * L;
    c.strokeStyle = `rgba(${[0, 1, 2].map(j => Math.min(255, Math.round(px[i + j] * (k + (k < 1 ? (2 - j) * .012 : 0))))).join()},${.25 + .4 * Math.random()})`; c.lineWidth = thick * (.5 + Math.random());
    for (const o of x < len * 2 ? [0, w] : x > w - len * 2 ? [0, -w] : [0]) { c.beginPath(); c.moveTo(x + o, y); c.quadraticCurveTo(x + o + dx * L * .5, y + dy * L * .5, x + o + ex, y + ey); c.stroke(); } }
}
function furTex(w, h, base, ...s) { return canvasTex(w, h, c => { const im = c.createImageData(w, h); for (let j = 0; j < h; j++) for (let i = 0; i < w; i++) { const q = base(i / w * TAU, 1 - j / h), k = 4 * (j * w + i); im.data[k] = q[0]; im.data[k + 1] = q[1]; im.data[k + 2] = q[2]; im.data[k + 3] = 255; } c.putImageData(im, 0, 0); strands(c, w, h, ...s); }); }
/* Big simple cartoon eyes: icy blue, large round pupil, two highlights, and a thick upper lid that flicks out at the corner like eyeliner. Head units, x toward the outer corner */
const gaze = { x: 0, y: 0, nod: 0, jar: false, next: 2, set: 0 }; // where she is looking: at you, or down at the jar
function lookTo(P, x, y) { for (const t of P.pupils) t.offset.set(-x / .62, y / .54); }
function gazeTick(dt, busy) { // quick glances with rests between, so nothing has to redraw while she holds still
  if ((gaze.next -= dt) < 0) { gaze.jar = !gaze.jar; gaze.next = gaze.jar ? busy ? span(2, 4) : span(1, 2.4) : busy ? span(.7, 1.3) : span(1.6, 3.6); gaze.set = .8; }
  if (beg.mode === 'mew' && gaze.jar) { gaze.jar = false; gaze.next = span(1.6, 3); gaze.set = .8; } // she asks you, not the jar
  if (gaze.set > 0) { gaze.set -= dt; poke(120); const j = gaze.jar ? 1 : 0, e = 1 - Math.exp(-dt * 16), h = 1 - Math.exp(-dt * 8); gaze.x += (.028 * j - gaze.x) * e; gaze.y += (.05 * j - gaze.y) * e; gaze.nod += (j - gaze.nod) * h; }
}
function eyeTex(s, shut, part) {
  return canvasTex(620, 540, c => {
    const ink = '#1c1210'; c.translate(310, 270); c.scale(1000 * s, -1000); c.lineCap = c.lineJoin = 'round'; c.strokeStyle = c.fillStyle = ink;
    if (shut) { c.lineWidth = .036; c.beginPath(); c.moveTo(-.15, -.05); c.quadraticCurveTo(0, .13, .15, -.05); c.stroke(); return; }
    const lid = () => { c.moveTo(-.18, -.02); c.bezierCurveTo(-.15, .14, -.06, .19, .02, .185); c.bezierCurveTo(.11, .18, .17, .11, .195, .02); };
    const eye = () => { c.beginPath(); lid(); c.bezierCurveTo(.19, -.1, .1, -.175, .0, -.175); c.bezierCurveTo(-.1, -.175, -.17, -.12, -.18, -.02); c.closePath(); };
    if (part === 'pupil') { c.beginPath(); c.ellipse(-.005, .01, .115, .13, 0, 0, TAU); c.fill(); // on its own layer so she can look around
      c.fillStyle = '#fff'; c.beginPath(); c.arc(s * .045, .07, .042, 0, TAU); c.fill(); c.beginPath(); c.arc(s * -.045, -.055, .02, 0, TAU); c.fill(); return; }
    eye(); c.lineWidth = .026; c.stroke(); c.fillStyle = '#a9d3e8'; c.fill(); c.save(); eye(); c.clip();
    c.fillStyle = '#cfeaf6'; c.beginPath(); c.ellipse(0, -.16, .17, .11, 0, 0, TAU); c.fill(); c.restore();
    c.lineWidth = .036; c.beginPath(); lid(); c.stroke(); c.fillStyle = ink; c.beginPath(); c.moveTo(.13, .13); c.quadraticCurveTo(.19, .08, .25, .1); c.quadraticCurveTo(.23, .04, .185, .0); c.fill();
  });
}
/* Fuse the still pieces directly inside a group into one mesh per colour, so the phone draws a handful of things instead of a hundred */
function fuse(group) {
  const sets = {}; for (const o of [...group.children]) if (o.isMesh && !o.material.transparent) { const m = o.material, k = [m.color.getHex(), m.roughness, m.map ? m.map.uuid : ''].join(); (sets[k] = sets[k] || []).push(o); }
  for (const k in sets) { const list = sets[k]; if (list.length < 2) continue; const pos = [], nor = [], uv = [], idx = [], v = new V3(), nm = new T.Matrix3(); let base = 0;
    for (const o of list) { o.updateMatrix(); nm.getNormalMatrix(o.matrix); const a = o.geometry.attributes, n = a.position.count; for (let i = 0; i < n; i++) { v.fromBufferAttribute(a.position, i).applyMatrix4(o.matrix); pos.push(v.x, v.y, v.z); v.fromBufferAttribute(a.normal, i).applyMatrix3(nm).normalize(); nor.push(v.x, v.y, v.z); uv.push(a.uv ? a.uv.getX(i) : 0, a.uv ? a.uv.getY(i) : 0); }
      const I = o.geometry.index; if (I) for (let i = 0; i < I.count; i++) idx.push(I.getX(i) + base); else for (let i = 0; i < n; i++) idx.push(i + base); base += n; group.remove(o); }
    const G = new T.BufferGeometry(); G.setAttribute('position', new T.Float32BufferAttribute(pos, 3)); G.setAttribute('normal', new T.Float32BufferAttribute(nor, 3)); G.setAttribute('uv', new T.Float32BufferAttribute(uv, 2)); G.setIndex(idx); mesh(G, list[0].material, 0, 0, 0, group); }
}
function buildPets() {
  ps = new T.Scene(); ps.environment = scene.environment; pcam = new T.PerspectiveCamera(30, 1, .1, 40); pcam.position.set(0, 0, 10);
  const sun = new T.DirectionalLight(0xfff1d8, .95); sun.position.set(-3, 5, 6); ps.add(sun, new T.AmbientLight(0xffffff, .6));
  const black = std(0x2a1710, { roughness: .2 }), white = std(0xfff6e6, { roughness: .8 }), pink = std(0xff8089, { roughness: .35 }), inside = std(0x5a0f14);
  const squat = P => { const B = new T.Group(); B.scale.set(.93, .8, .93); B.position.y = -.06; P.body = B; for (const o of [...P.g.children]) if (o !== P.head && o !== P.paw) B.add(o); P.g.add(B); };
  const make = (kind, f) => {
    const g = new T.Group(), head = new T.Group(); g.add(head); g.visible = false; ps.add(g);
    const P = pets[kind] = { g, head, eyes: new T.Group(), shut: new T.Group(), ears: [], pupils: [] }; head.add(P.eyes, P.shut); f(g, head, P); squat(P); for (const q of [head, P.body, P.tail, P.paw, ...P.body.children.filter(o => o.isGroup), ...P.ears]) fuse(q);
    // closed, happy eyes
    if (!P.almond) for (const s of [-1, 1]) { const e = mesh(new T.TorusGeometry(.13, .032, 8, 18, Math.PI), P.sc || black, s * P.ex, P.ey - .04, P.ez + .03, P.shut); e.rotation.y = s * .4; }
    P.shut.visible = false; makeMouth(P, head);
    P.tongue = mesh(new T.BoxGeometry(1, 1, 1, 8, 2, 18), pink, 0, P.my - .02, P.mz - .22, head); P.base = P.tongue.geometry.attributes.position.array.slice(); P.tw = P.tw || .17; P.tongue.frustumCulled = false;
  };
  make('cat', (g, h, P) => { // one smooth blob with the markings painted on
    const white = std(0xfff8ec, { roughness: .8 }), seal = std(0x4e3a30, { roughness: .8 }), nose = std(0x1b1311, { roughness: .3 }), shine = std(0xffffff, { roughness: .1 });
    Object.assign(P, { ex: .43, ey: .02, ez: .87, my: -.4, mz: 1.03, jm: white, jw: .17, tw: .13, sc: white, blob: 1, almond: 1, tall: 2.82 });
    const tan = std(0xd6b896, { roughness: .9 }), creamy = std(0xdcc6ad, { roughness: .9 }), LK = new T.LatheGeometry(new T.SplineCurve([[0, -.1], [.38, .02], [.5, .28], [.36, .6], [.13, .88], [0, 1]].map(q => new T.Vector2(...q))).getPoints(12).map(q => new T.Vector2(Math.max(0, q.x), q.y)), 12);
    const lock = (m, x, y, z, d, len, w, par, flat = .55) => { const o = mesh(LK, m, x, y, z, par), u = new V3(...d).normalize(), f = new V3(x, 0, z + .3).normalize(); f.addScaledVector(u, -f.dot(u)).normalize(); M4.makeBasis(new V3().crossVectors(u, f), u, f); o.quaternion.setFromRotationMatrix(M4); o.scale.set(w, len, w * flat); return o; }; // one chunky tuft of fur, pointing along d
    const prof = new T.SplineCurve([[0, -.88], [.42, -.82], [.8, -.58], [1.02, -.22], [1.05, .12], [.92, .48], [.58, .76], [0, .87]].map(q => new T.Vector2(Math.max(0, q[0]), q[1]))).getPoints(90);
    // seen from the front she is a diamond: widest at the cheeks, narrow at chin and crown. side(y) is the half width, deep(y) the depth
    const table = (P, sx) => { const q = new T.SplineCurve(P.map(q => new T.Vector2(...q))).getPoints(120); return y => { let k = 1; while (k < 120 && q[k].y < y) k++; const f = clamp((y - q[k - 1].y) / (q[k].y - q[k - 1].y || 1), 0, 1); return Math.max(0, q[k - 1].x + (q[k].x - q[k - 1].x) * f) * sx; }; };
    const side = table([[0, -.88], [.34, -.8], [.68, -.62], [1.02, -.36], [1.16, -.1], [1.08, .18], [.9, .46], [.58, .72], [0, .87]], .98), deep = table([[0, -.88], [.42, -.82], [.8, -.58], [1.02, -.22], [1.05, .12], [.92, .48], [.58, .76], [0, .87]], .88);
    const face = (x, y) => { const Y = y / 1.04; return deep(Y) * Math.sqrt(Math.max(.02, 1 - (x / (side(Y) || 1)) ** 2)); }; // how far forward her face is at x, y
    const tw = 1024, th = 640, C = x => { const q = new T.Color(x); return [q.r * 255, q.g * 255, q.b * 255]; }, cream = C('#dcc6ad'), taupe = C('#8d7566'), seal_ = C('#6b5447'), dark = C('#5f493d'), wht = C('#fff9ef'), blush = C('#f0d9cf');
    const coat = canvasTex(tw, th, c => { const im = c.createImageData(tw, th), mixC = (a, b, k) => a.map((v, i) => v + (b[i] - v) * k);
      for (let j = 0; j < th; j++) { const q = (1 - j / (th - 1)) * 90, k0 = Math.floor(q), Y = prof[k0].y + (prof[Math.min(90, k0 + 1)].y - prof[k0].y) * (q - k0), S = side(Y);
        for (let i = 0; i < tw; i++) { const a = i / tw * TAU, front = smooth(-.15, .15, Math.cos(a)), x = Math.abs(S * Math.sin(a));
          let v = mixC(cream, taupe, (1 - smooth(.68, 1.0, x - Y * .1)) * smooth(-.4, -.2, Y));
          v = mixC(v, dark, .45 * smooth(.2, .75, Y) * (1 - smooth(.6, 1.0, x))); // crown a shade deeper, up into the ears
          v = mixC(v, dark, .95 * (1 - smooth(.25, 1.3, Math.hypot((x - .46) / .56, (Y - .02 + Math.max(0, x - .4) * .2) / (Y > .02 ? .56 : .42))))); // deepest at the eyes, melting out into the brow and cheeks
          const blaze = Y > .45 ? -1 : Y > .2 ? .155 * (.45 - Y) / .25 : .155 + .05 * smooth(0, -.14, Y), // straight up her nose, then a triangle tip
            edge = -.13 - Math.max(0, x - .2) * .2, lo = smooth(edge + .022, edge - .022, Y), up = 1 - smooth(blaze - .015, blaze + .018, x);
          v = mixC(v, wht, Math.max(lo * (1 - .5 * smooth(.85, 1.05, x)), up));
          v = mixC(mixC(cream, taupe, smooth(.2, .6, Y)), v, front); const k = 4 * (j * tw + i); im.data[k] = v[0]; im.data[k + 1] = v[1]; im.data[k + 2] = v[2]; im.data[k + 3] = 255; } }
      c.putImageData(im, 0, 0);
      strands(c, tw, th, 15000, 26, (x, y) => { const dx = x > tw / 2 ? x - tw : x, dy = y - th * .62, m = Math.hypot(dx, dy) || 1; return [dx / m, dy / m]; }, .84, 1.14, 1.3); });
    const hg = new T.LatheGeometry(prof, 120), hp = hg.attributes.position; // cheeks end in soft tufts
    for (let i = 0; i < hp.count; i++) { const Y = hp.getY(i), a = Math.atan2(hp.getX(i), hp.getZ(i)), t = Math.pow(Math.abs(Math.sin(a)), 6) * smooth(-.62, -.3, Y) * (1 - smooth(.1, .34, Y)); hp.setXYZ(i, side(Y) * Math.sin(a) * (1 + .03 * t), Y * 1.04 - .05 * t, deep(Y) * Math.cos(a)); }
    hg.computeVertexNormals(); mesh(hg, std(0xffffff, { map: coat, roughness: .85 }), 0, 0, 0, h);
    // sitting up: tan haunches, a big white ruff wider than her head, slim white front legs
    const form = (pts, map, sz, x, z, fluff) => { const L = new T.LatheGeometry(new T.SplineCurve(pts.reverse().map(q => new T.Vector2(...q))).getPoints(60).map(q => new T.Vector2(Math.max(0, q.x), q.y)), 96), p = L.attributes.position;
      if (fluff) { for (let i = 0; i < p.count; i++) { const X = p.getX(i), Y = p.getY(i), Z = p.getZ(i), f = fluff(Y, Math.atan2(X, Z)); p.setXYZ(i, X * (1 + f), Y - f * 1.4, Z * (1 + f)); } L.computeVertexNormals(); }
      const m = mesh(L, std(0xffffff, { roughness: .9, map }), x, 0, z, g); m.scale.z = sz; return m; };
    const W_ = [255, 248, 236], T_ = [214, 184, 150], mix = k => W_.map((q, i) => T_[i] + (q - T_[i]) * k), down = (x, y) => [Math.sin(x * .021) * .22, 1];
    // soft brush marks for fur: little curved flicks, in rows that follow the shape
    const flicks = (w, h, base, rows, col, near) => canvasTex(w, h, c => { const im = c.createImageData(w, h); for (let j = 0; j < h; j++) for (let i = 0; i < w; i++) { const q = base(i / w * TAU, 1 - j / h), k = 4 * (j * w + i); im.data[k] = q[0]; im.data[k + 1] = q[1]; im.data[k + 2] = q[2]; im.data[k + 3] = 255; } c.putImageData(im, 0, 0); c.lineCap = 'round';
      for (let q = 0; q < rows; q++) { const x = Math.random() * w, y = (.2 + .52 * Math.random()) * h, d = x < w / 2 ? x : x - w, a = Math.abs(d) / w * TAU; if (a > near) continue; const L = span(.05, .1) * h, lean = d / w * L * 2.2 + span(-.1, .1) * L, k = 1 - smooth(near * .7, near, a);
        for (const o of [-w, 0, w]) for (const [u, f] of [[.011, .35], [.006, .6], [.003, .8]]) { c.strokeStyle = `rgba(${col},${f * .3 * k})`; c.lineWidth = w * u; c.beginPath(); c.moveTo(x + o, y); c.quadraticCurveTo(x + o + lean * .2, y + L * .6, x + o + lean, y + L); c.stroke(); } } });
    form([[.5, -.7], [.9, -1.3], [1.22, -2.0], [1.42, -2.65], [1.38, -3.1], [1.0, -3.36], [0, -3.4]], flicks(768, 384, (a, v) => mix(smooth(.52, .3, v) * (Math.cos(a) > 0 ? .7 : .2)), 130, '176,138,100', 3.3), .72, -.16, -.42);
    form([[.55, -.3], [.94, -.62], [1.16, -1.05], [1.2, -1.45], [1.02, -1.88], [.62, -2.2], [0, -2.32]], flicks(768, 384, (a, v) => { const q = mix(smooth(-.5, .1, Math.cos(a))), k = 1 - .07 * smooth(.42, .12, v); return [q[0] * k, q[1] * k * .99, q[2] * k * .97]; }, 170, '206,180,150', 1.7), .74, 0, 0, (y, a) => { const f = smooth(.1, .8, Math.cos(a)); return .1 * f * Math.exp(-(((y + 1.35) / .42) ** 2)) + .035 * smooth(-1.1, -1.8, y) * Math.cos(a * 6) + .16 * smooth(-1.5, -2.05, y) * Math.exp(-((a / .42) ** 2)); }); // full at the chest, softly scalloped, down to a rounded point
    const pawGeo = (sx, sy, sz) => { const G = new T.SphereGeometry(1, 56, 36), p = G.attributes.position;
      for (let i = 0; i < p.count; i++) { let x = p.getX(i), y = p.getY(i), z = p.getZ(i); const f = smooth(.25, .8, z), toe = Math.max(0, 1 - Math.abs(x) / .95), dent = [-.42, 0, .42].reduce((q, k) => q + Math.exp(-(((x - k * (.75 + .25 * z)) / .085) ** 2)), 0), k = 1 + f * (.07 - .15 * dent * smooth(.75, .1, y)); 
        z = z * k + .06 * f * toe; x *= 1 + .1 * f; y = y < -.55 ? -.55 - (y < -.55 ? (-.55 - y) * .35 : 0) : y * (1 - .16 * f * smooth(0, .8, y)); p.setXYZ(i, x * sx, y * sy, z * sz); }
      G.computeVertexNormals(); return G; };
    const pawM = std(0xffffff, { roughness: .9, map: canvasTex(512, 256, c => { c.fillStyle = 'rgb(255,248,236)'; c.fillRect(0, 0, 512, 256); c.lineCap = 'round'; // front of the paw is a quarter of the way round
      for (const k of [-.42, 0, .42]) { const x = 128 + Math.asin(k) / TAU * 512; for (const [w, a] of [[9, .16], [5, .3], [2.5, .5]]) { c.strokeStyle = `rgba(176,142,112,${a})`; c.lineWidth = w; c.beginPath(); c.moveTo(x, 104); c.quadraticCurveTo(x + k * 6, 128, x, 160); c.stroke(); } }
      c.strokeStyle = 'rgba(196,166,132,.42)'; c.lineWidth = 2.6; for (const [x, y] of [[84, 66], [110, 58], [146, 58], [172, 66], [40, 100], [216, 100]]) for (const d of [-7, 0, 7]) { c.beginPath(); c.moveTo(x + d, y - 8); c.quadraticCurveTo(x + d, y, x + d * .5, y + (d ? 5 : 9)); c.stroke(); } }) });
    const legFur = furTex(256, 256, () => W_, 1100, 15, () => [.25, 1], .88, 1.04, 1.6);
    for (const s of [-1, 1]) { const foot = new T.Group(); g.add(foot); const leg = mesh(new T.LatheGeometry(new T.SplineCurve([[.2, 0], [.255, .15], [.265, .5], [.33, 1.1], [.36, 1.7]].map(q => new T.Vector2(...q))).getPoints(30), 32), std(0xffffff, { roughness: .9, map: legFur }), s * .42, -3.36, .6, foot); leg.rotation.z = s * .03; if (s > 0) P.leg = foot;
mesh(pawGeo(.33, .23, .43), pawM, s * .43, -3.2, .74, foot); }
    const paw = P.paw = new T.Group(); paw.position.set(.72, -1.35, .55); paw.visible = false; g.add(paw); // the one she begs with, pink beans toward you
    mesh(new T.LatheGeometry(new T.SplineCurve([[.33, -.2], [.28, .5], [.25, 1.1], [.27, 1.4], [.2, 1.62], [0, 1.7]].map(q => new T.Vector2(...q))).getPoints(30), 28), std(0xffffff, { roughness: .9, map: legFur }), 0, 0, 0, paw); { const G = pawGeo(.33, .22, .36); G.rotateX(-Math.PI / 2); mesh(G, pawM, 0, 1.46, .02, paw); }
    const bean = std(0xe79a98, { roughness: .6 }); ball(bean, 0, 1.4, .15, .13, .1, .045, paw); for (const [x, y] of [[-.2, 1.58], [-.07, 1.67], [.07, 1.67], [.2, 1.58]]) ball(bean, x, y, .13, .05, .06, .04, paw);
    for (const q of [-1, 1]) ball(white, q * PAD[0], PAD[1], PAD[2], PAD[3], PAD[4], PAD[5], h); P.face = face;
    { const t = new T.Shape(); t.moveTo(-.075, .035); t.quadraticCurveTo(0, .05, .075, .035); t.quadraticCurveTo(.1, .028, .078, .0); t.lineTo(.018, -.072); t.quadraticCurveTo(0, -.09, -.018, -.072); t.lineTo(-.078, .0); t.quadraticCurveTo(-.1, .028, -.075, .035); // a little upside-down triangle
      const n = mesh(new T.ExtrudeGeometry(t, { depth: .05, bevelEnabled: true, bevelSize: .014, bevelThickness: .022, bevelSegments: 5, curveSegments: 10 }), nose, 0, -.165, .985, h); n.rotation.x = -.16; n.scale.set(.95, .9, 1); }
    const creamyE = std(0xcfae9e, { roughness: .9 });
    const earShape = k => new T.LatheGeometry(new T.SplineCurve([[.44, -.2], [.38, .1], [.25, .46], [.1, .76], [.035, .85], [0, .865]].map(q => new T.Vector2(Math.max(0, q[0]) * k, q[1] * k))).getPoints(30), 32);
    for (const s of [-1, 1]) {
      for (const shut of [0, 1]) { // eyes are painted on a patch that hugs her face and bulges a little
        const pg = new T.PlaneGeometry(.62, .54, 36, 30), pp = pg.attributes.position;
        for (let i = 0; i < pp.count; i++) { const x = pp.getX(i) + s * .47, y = pp.getY(i) + .03; pp.setXYZ(i, x, y, face(x, y) + .014 + (shut ? .008 : .035) * Math.max(0, 1 - ((x - s * .47) / .24) ** 2 - ((y - .03) / .22) ** 2)); }
        pg.computeVertexNormals(); mesh(pg, std(0xffffff, { map: eyeTex(s, shut), transparent: true, depthWrite: false, roughness: shut ? .8 : .25 }), 0, 0, 0, shut ? P.shut : P.eyes);
        if (!shut) { const t = eyeTex(s, 0, 'pupil'); P.pupils.push(t); mesh(pg, std(0xffffff, { map: t, transparent: true, depthWrite: false, roughness: .25, polygonOffset: true, polygonOffsetFactor: -1, polygonOffsetUnits: -1 }), 0, 0, 0, P.eyes).renderOrder = 1; } }
      for (const [x, y, dx, dy, dz] of [[.46, .4, .1, .36, .2], [.58, .37, .26, .34, .16]]) { const z = face(x, y) - .02, c = new T.CatmullRomCurve3([new V3(s * x, y, z), new V3(s * (x + dx * .3), y + dy * .5, z + dz * .75), new V3(s * (x + dx), y + dy, z + dz * .7)]); mesh(new T.TubeGeometry(c, 16, .007, 6), shine, 0, 0, 0, h); }
      const e = new T.Group(); e.position.set(s * .62, .54, 0); h.add(e); e.userData.s = s; e.userData.r = -s * .24; e.rotation.z = e.userData.r; P.ears.push(e);
      const o = mesh(earShape(1), seal, 0, 0, 0, e), n = mesh(earShape(.62), std(0xb58a7c, { roughness: .85 }), 0, .1, .12, e); o.scale.z = .48; n.scale.z = .36; for (const [a, l] of [[-.55, .3], [-.15, .4], [.2, .3]]) lock(creamyE, s * -.08 + a * .26, -.06, .15, [a * .45, 1, -.05], l, .13, e, .35);
      for (const k of [-.6, .6]) { const c = new T.CatmullRomCurve3([new V3(s * .33, -.29 + k * .06, .9), new V3(s * .8, -.25 + k * .12, 1.0), new V3(s * 1.24, -.3 + k * .22, .9)]); mesh(new T.TubeGeometry(c, 14, .012, 6), shine, 0, 0, 0, h); }
    }
    // (her bib is part of the ruff, above)
    for (const s of [-1, 1]) {
      ball(tan, s * .98, -2.72, .12, .5, .66, .66, g); mesh(pawGeo(.31, .22, .42), pawM, s * 1.02, -3.21, .64, g); // thigh and hind paw
      lock(creamy, s * .98, -.12, .1, [s * 1, -.55, .1], .3, .34, h, .8); lock(creamy, s * .9, -.32, .16, [s * .8, -.85, .1], .3, .34, h, .8); // cheek fluff
    }
    for (const [x, l] of [[-.07, .17], [.06, .22]]) lock(std(0x8d7566, { roughness: .9 }), x, .82, .16, [x * 3 + .15, 1, .5], l, .16, h); // little cowlick
    const tail = P.tail = new T.Group(); tail.position.set(-1.15, -3.0, -.55); g.add(tail); // big dark plume, curling round from behind
    const tc = new T.CatmullRomCurve3([[.3, 0, 0], [-.25, -.08, .1], [-.66, .14, .16], [-.82, .62, .14], [-.7, 1.12, .1]].map(q => new V3(...q))), tg = new T.TubeGeometry(tc, 60, 1, 24), tp = tg.attributes.position;
    for (let i = 0; i <= 60; i++) { const u = i / 60, c = tc.getPointAt(u), q = (.2 + .16 * Math.sin(Math.PI * Math.min(1, u * .95 + .1))) * Math.sqrt(Math.max(0, 1 - Math.max(0, (u - .72) / .28) ** 2)); for (let k = 0; k <= 24; k++) { const n = i * 25 + k; tp.setXYZ(n, c.x + (tp.getX(n) - c.x) * q, c.y + (tp.getY(n) - c.y) * q, c.z + (tp.getZ(n) - c.z) * q); } }
    tg.computeVertexNormals(); mesh(tg, std(0xffffff, { roughness: .9, map: furTex(512, 256, () => [78, 58, 48], 2600, 26, () => [1, .12], .72, 1.4, 1.8) }), 0, 0, 0, tail);
  });
  for (const k in toolG) { petTools[k] = toolG[k].clone(); petTools[k].visible = false; ps.add(petTools[k]); }
  { const c = canvasTex(128, 128, q => { const v = q.createRadialGradient(64, 64, 24, 64, 64, 63); v.addColorStop(0, 'rgba(8,24,70,.6)'); v.addColorStop(1, 'rgba(8,24,70,0)'); q.fillStyle = v; q.fillRect(0, 0, 128, 128); }), m = pets.cat.sh = mesh(new T.PlaneGeometry(4.2, 4.2), new T.MeshBasicMaterial({ map: c, transparent: true, depthWrite: false }), 0, -.08, 0, scene); m.rotation.x = -Math.PI / 2; m.visible = false; }
  buildMonster();
  petBlob = mesh(blob.geometry, blob.material, 0, 0, 0, ps); petBlob.visible = false;
  ps.dim = mesh(new T.PlaneGeometry(40, 40), new T.MeshBasicMaterial({ color: 0x030d2b, transparent: true, depthWrite: false }), 0, 0, -8, ps); ps.dim.renderOrder = -1; ps.dim.visible = false;
  // a right hand gripping the handle, built along the tool's own axis (+Y runs away from the food, -Z faces you)
  ME.g = new T.Group(); const hg = new T.Group(), skin = std(0xc98a62, { roughness: .6 }), G0 = 1.05; hg.scale.setScalar(.76); hg.position.set(-.01, G0 * .2, 0); ME.g.add(hg); ME.g.visible = false; ps.add(ME.g);
  const tube = (r, ...p) => { const c = new T.CatmullRomCurve3(p.map(q => new V3(...q))); mesh(new T.TubeGeometry(c, 30, r, 16), skin, 0, 0, 0, hg); for (const q of [p[0], p[p.length - 1]]) mesh(new T.SphereGeometry(r, 18, 14), skin, ...q, hg); };
  const palm = new T.SphereGeometry(1, 40, 28), pv = palm.attributes.position, sq = v => Math.sign(v) * Math.abs(v) ** .65; for (let i = 0; i < pv.count; i++) pv.setXYZ(i, sq(pv.getX(i)) * .24, sq(pv.getY(i)) * .43, sq(pv.getZ(i)) * .2); palm.computeVertexNormals(); mesh(palm, skin, .3, G0 + .36, .06, hg);
  [[0, .115], [.225, .12], [.45, .115], [.66, .1]].forEach(([y, r], i) => { const q = G0 + y, d = i * .012; tube(r, [.4, q + .03, -.02], [.3, q, -.2], [.06, q - .02, -.25 + d], [-.17, q - .01, -.14 + d], [-.2, q + .01, .05], [-.06, q + .02, .14]); }); // fingers wrapped round the handle
  tube(.112, [.38, G0 + .3, -.1], [.27, G0 + .02, -.2], [.12, G0 - .2, -.18], [.02, G0 - .38, -.13]); // thumb along the top
  { const n = mesh(new T.SphereGeometry(1, 18, 12), std(0xf0bfa6, { roughness: .55 }), .035, G0 - .36, -.205, hg); n.scale.set(.062, .085, .035); n.rotation.z = -.25; }
  const arm = ME.arm = new T.Group(); arm.visible = false; ps.add(arm); const lm = (y0, y1, r0, r1, m) => mesh(new T.CylinderGeometry(r1, r0, y1 - y0, 30), m, 0, (y0 + y1) / 2, 0, arm);
  mesh(new T.SphereGeometry(.23, 24, 18), skin, 0, 0, 0, arm); lm(0, .85, .23, .235, skin); lm(.72, 4.6, .31, .46, std(0xe0382b, { roughness: .85 })); lm(.64, .84, .335, .335, std(0xfff3dc, { roughness: .85 })); ME.wrist = new V3(.33, G0 + .47, .07);
}
/* Her tongue is a flat strip that slides out along a path (up, forward) in front of her face, so it can never cut through it.
   curl 0: straight out and down, to reach under the utensil. curl 1: over the lip and up round her nose. out: how much of the path is showing. */
const TDOWN = [[-.44, .72], [-.45, .95], [-.47, 1.1], [-.52, 1.25], [-.6, 1.38], [-.66, 1.48], [-.7, 1.56]], TNOSE = [[-.44, .72], [-.45, .95], [-.46, 1.11], [-.39, 1.2], [-.28, 1.205], [-.17, 1.17], [-.09, 1.1]];
const tongueC = new T.CatmullRomCurve3(TDOWN.map(() => new V3()));
function bendTongue(P, out, curl, sway) {
  const g = P.tongue.geometry, p = g.attributes.position, b = P.base; P.tongue.visible = out > .02; if (!P.tongue.visible) return;
  P.tongue.position.set(0, 0, 0); tongueC.points.forEach((q, i) => q.set(sway * (i / 6) ** 2, mixN(TDOWN[i][0], TNOSE[i][0], curl), mixN(TDOWN[i][1], TNOSE[i][1], curl))); tongueC.updateArcLengths();
  const cap = clamp(.2 / out, .26, .7), tip = i => 1 - (1 - i / 18) ** 1.8, C = [], A = []; for (let i = 0; i <= 18; i++) { const u = tip(i) * Math.min(1, out), d = tongueC.getTangentAt(u); C.push(tongueC.getPointAt(u)); A.push(Math.atan2(d.y, d.z)); }
  for (let i = 0; i < p.count; i++) { const x = b[3 * i], y = b[3 * i + 1], k = Math.round((b[3 * i + 2] + .5) * 18), t = tip(k), w = P.tw * 2 * (.8 + .16 * Math.sin(t * 2.6)) * Math.sqrt(Math.max(.004, 1 - Math.max(0, (t - 1 + cap) / cap) ** 2.4)), th = y * .07 * (1 - .4 * t) - .035 * (1 - (2 * x) ** 2); p.setXYZ(i, C[k].x + x * w, C[k].y + Math.cos(A[k]) * th, C[k].z - Math.sin(A[k]) * th); }
  p.needsUpdate = true; g.computeVertexNormals();
}
/* Her mouth. The upper lip is the w-shaped underside of the two cheek pads. Closed, the lower lip lies along the same curve, so all you see is a little w.
   As she opens, the lower lip and chin drop away from it and the space between fills with mouth and tongue. o: 0 closed to 1 wide */
const PAD = [.135, -.3, .83, .2, .15, .2], MW = .185, MY = -.325, MN = 32;
const upperLip = (x, o) => MY - (.075 - .02 * o) * Math.sqrt(Math.max(0, 1 - ((Math.abs(x) - MW / 2) / (MW / 2)) ** 2));
const lowerLip = (x, o) => { const u = Math.sqrt(Math.max(0, 1 - (x / MW) ** 2)), t = upperLip(x, o), k = smooth(0, .22, o); return t + (Math.min(t, MY - (.06 + .27 * o) * u) - t) * k; };
const MX = Array.from({ length: MN + 1 }, (_, i) => { const h = MN / 2, q = i <= h ? i / h : (MN - i) / h, x = -MW / 2 - MW / 2 * Math.cos(q * Math.PI); return i <= h ? x : -x; });
function makeMouth(P, head) {
  const sheet = (rows, col, z) => { const G = new T.PlaneGeometry(1, 1, MN, rows), m = mesh(G, new T.MeshBasicMaterial({ color: new T.Color(col).convertSRGBToLinear(), side: T.DoubleSide, fog: false }), 0, 0, 0, head); m.frustumCulled = false; m.userData = { rows, z }; return m; };
  P.in = sheet(6, '#7d2a35', .016); P.tip = sheet(4, '#f58a94', .021); P.up = sheet(1, '#33231d', .03); P.lo = sheet(1, '#33231d', .028); P.phil = sheet(1, '#33231d', .03); P.chin = ball(P.sc, 0, -.42, .8, .16, .1, .16, head); mouth(P, 0);
}
function mouth(P, o) {
  if (o < .004) o = 0; if (P.mo !== undefined && Math.abs(P.mo - o) < .004) return; P.mo = o; // nothing to do while it holds still
  P.chin.position.set(0, -.425 - .2 * o, .8 - .03 * o); P.chin.scale.set(.17, .1, .16);
  const bulge = (x, y, X, Y, Z, a, b, c) => { const q = 1 - ((x - X) / a) ** 2 - ((y - Y) / b) ** 2; return q > 0 ? Z + c * Math.sqrt(q) : 0; }, cp = P.chin.position;
  const skin = (x, y) => Math.max(P.face(x, y), bulge(Math.abs(x), y, ...PAD), bulge(x, y, 0, cp.y, cp.z, .17, .1, .16));
  const U = MX.map(x => upperLip(x, o)), B = MX.map(x => lowerLip(x, o)), ZU = MX.map((x, i) => skin(x, U[i])), ZB = MX.map((x, i) => skin(x, B[i]));
  const put = (m, r, i, x, y, z) => m.geometry.attributes.position.setXYZ(r * (MN + 1) + i, x, y, z + m.userData.z), done = m => { m.geometry.attributes.position.needsUpdate = true; };
  const line = (m, Y, Z) => { for (let i = 0; i <= MN; i++) { const a = Math.max(0, i - 1), b = Math.min(MN, i + 1); let dx = MX[b] - MX[a], dy = Y[b] - Y[a]; const l = Math.hypot(dx, dy) || 1, w = .0125 * (.45 + .55 * Math.sqrt(Math.max(0, 1 - (MX[i] / MW) ** 2))); dx *= w / l; dy *= w / l; if (i === MN / 2) { dx = w; dy = 0; } put(m, 0, i, MX[i] - dy, Y[i] + dx, Z[i]); put(m, 1, i, MX[i] + dy, Y[i] - dx, Z[i]); } done(m); };
  const fill = (m, k, top) => { const R = m.userData.rows; for (let i = 0; i <= MN; i++) { const x = MX[i] * k, u = upperLip(x, o), b = lowerLip(x, o), t = top ? top(x, u, b) : u, zu = k === 1 ? ZU[i] : skin(x, u), zb = k === 1 ? ZB[i] : skin(x, b); for (let r = 0; r <= R; r++) { const y = t + (b - t) * r / R, v = u - b > .004 ? (u - y) / (u - b) : 0; put(m, r, i, x, y, Math.max(zu + (zb - zu) * v, skin(x, y))); } } done(m); };
  P.in.visible = P.tip.visible = P.lo.visible = o > 0; line(P.up, U, ZU);
  for (let i = 0; i <= MN; i++) { const x = (i / MN * 2 - 1) * .011; for (const r of [0, 1]) { const y = r ? MY - .012 : MY + .075; put(P.phil, r, i, x, y, skin(x, y)); } } done(P.phil);
  if (o > 0) { line(P.lo, B, ZB); fill(P.in, 1); const deep = (upperLip(0, o) - lowerLip(0, o)) * .42; fill(P.tip, .72, (x, u, b) => Math.min(u, b + deep * Math.sqrt(Math.max(0, 1 - (x / (MW * .72)) ** 2)))); }
}
function play(a) { act = a; $('gram').classList.remove('on'); $('hud').classList.remove('licking'); if (a) poke(9000); }
const grams = m => { const v = m / mass0 * 60; return v < 1 ? 'Under 1 g' : v < 10 ? v.toFixed(1) + ' g' : Math.round(v) + ' g'; }; // a nearly empty jar holds about 60 g
function feed(who, m) {
  tutDid('feed'); load = 0; const f = m / tool.cap;
  if (who === 'me') { stats.mine = (stats.mine || 0) + 1; if (stats.mine === 1) say({ knife: 'Careful with that knife.', fork: 'Mind the pointy bits.' }[tool.id] || 'Double dipping is fine. It’s your jar.'); }
  else if (stats.fed = (stats.fed || 0) + m, ++stats.licks === 1) say('Evie will allow it.');
  fill(); hud(); const A = { kind: petKind, tool: tool.id, amt: clamp(f, .08, 1.6), g: m, t: 0, laps: f > .45 ? 2 : 1, // a big scrape takes two licks
     lap: -1, mode: who === 'me' ? 'me' : 'lick' };
  if (f > 1.03) setTimeout(() => { if (playing && !stroke && !act) play(A); }, 850); else play(A); // give the drips a moment before the close-up
}
function refuse() { play({ kind: petKind, t: 0, mode: 'sad', laps: 0, lap: 0 }); say('No chocolate for ' + petName() + '. It’s bad for cats, so this one’s all yours.', 4500); poke(4000); }
/* Crunchy jars: bits of nut or cookie stuck in whatever is on the tool */
const NUTR = .62, nutSolo = std(0xf0c481, { roughness: .5, flatShading: true });
function nutty(m, f) {
  if (!m.nuts) { m.nuts = []; for (let i = 0; i < 11; i++) { const a = i * 2.4 + .4, q = .86 * Math.sqrt((i + .4) / 11), n = mesh(nutMesh.geometry, nutSolo, Math.cos(a) * q * .95, Math.sin(a) * q * .95, -Math.sqrt(1 - q * q) * .95, m); /* all on the side that faces you */ n.rotation.set(a, a * 2, i); n.userData.k = .7 + .5 * ((i * 7) % 5) / 4; m.nuts.push(n); } }
  const show = jar.nuts ? Math.ceil((4 + 7 * jar.nuts / 34) * clamp(f * 1.6, .35, 1)) : 0; return show;
}
function studs(m, f, size) { const n = nutty(m, f); nutSolo.color.copy(nutMesh.material.color); m.nuts.forEach((q, i) => { q.visible = (i * 4) % 11 < n; const k = size * q.userData.k * (jar.big || 1); q.scale.set(k / m.scale.x, k / m.scale.y, k / m.scale.z); }); }
function putBlob(g, A, f, k, S) { const b = BLOB[A.tool], q = Math.cbrt(f) * k; petBlob.visible = f > .004 && g.visible; petBlob.quaternion.copy(g.quaternion); petBlob.position.set(b[0], b[1], b[2]).multiplyScalar(S).applyQuaternion(g.quaternion).add(g.position); petBlob.scale.set(b[3] * q, b[4] * q, b[5] * q); if (petBlob.visible) studs(petBlob, f, NUTR * S); shedDrips(A, S); }
function gramAt(on, x, y) { const el = $('gram'); if (on && act.g) { el.textContent = grams(act.g); el.style.transform = `translate(-50%,-50%) translate(${x}px,${y}px)`; } el.classList.toggle('on', !!on && !!act.g); }
/* Held up to the screen: a good look at the haul, then into your mouth */
function holdFrame(dt) {
  act.t += dt; const A = act, IN = .4, LOOK = 1.25, LAP = 1.65, eat = A.laps * LAP, t = A.t - LOOK; A.out = LOOK + eat + .6;
  const e = A.t - A.out, OUT = .45; if (e > OUT) return play(null);
  const fing = A.tool === 'finger', upp = 2 * 10 * Math.tan(Math.PI / 12) / vh, un = Math.min(vw, 520) * .95 * upp, y0 = $('top').offsetHeight, wy = y => (vh / 2 - y) * upp, inn = smooth(0, IN, A.t), out = smooth(0, OUT, e);
  pcam.aspect = vw / vh; pcam.updateProjectionMatrix(); const g = petTools[A.tool], mid = BLOB[A.tool][1]; let px = -.2 * un, py = wy(y0 + (vh - y0) * .4), S = un * (fing ? .6 : .74), dip = 0, eaten = 0, pull = 0;
  { // up to your mouth, just below the bottom of the screen, and back again
    $('hud').classList.toggle('licking', A.t > .1 && e < 0);
    if (t > 0) { const n = Math.min(A.laps - 1, Math.floor(t / LAP)), u = Math.min(1, t / LAP - n); const ez = (a, b) => { const x = clamp((u - a) / (b - a), 0, 1); return x * x * x * (x * (6 * x - 15) + 10); }; // in, lips close, one long slide out, then back up
      dip = ez(0, .34) * (1 - ez(.56, 1)); pull = ez(.4, .82); eaten = (n + (u > .38 ? 1 : 0)) / A.laps; if (A.laps > 1 && eaten === .5) eaten = .7;
      if (u > .44 && A.lap !== n) { A.lap = n; slurp(); } }
    px += (-.06 * un - px) * dip; py += (-vh / 2 * upp - .34 * un - py) * dip; S *= 1 + .5 * dip;
  }
  // the loaded side faces you; on the way to your mouth the tip swings down and toward you
  const u = new V3(.5, -.86, .12).lerp(fing ? new V3(.55, .45, -.7) : new V3(.3, .66, -.69), dip).normalize(), z = new V3(0, -.25 - .6 * dip, fing ? 1 : -1); z.addScaledVector(u, -z.dot(u)).normalize(); M4.makeBasis(new V3().crossVectors(u, z), u, z); g.quaternion.setFromRotationMatrix(M4);
  const grip = g.quaternion.clone(); if (A.tool === 'knife') g.quaternion.multiply(new T.Quaternion().setFromAxisAngle(UP, .9));
  py -= out * 9 + (1 - inn) * 6;
  g.visible = true; g.scale.setScalar(S); g.position.set(px + Math.sin(A.t * 1.7) * .02, py + Math.sin(A.t * 2.2) * .03, dip * 1.5).addScaledVector(u, (pull * dip * 1 - mid) * S);
  putBlob(g, A, A.amt * (1 - eaten), S * 1.2, S);
  gramAt(A.t > IN * .8 && t < -.1 && e < 0, vw / 2, y0 + (vh - y0) * .4 - Math.min(vw, 520) * .34);
  ps.dim.visible = true; ps.dim.material.opacity = .5 * inn * (1 - out);
  ren.autoClear = false; ren.clearDepth(); ren.render(ps, pcam); ren.autoClear = true;
}
/* Between licks she sits behind the jar and begs, with a mew or a paw over the rim. The longer you sit idle, or the longer since her last lick, the more she nags */
const beg = { show: 0, next: 2.5, t: 0, mode: '', last: 0, fedAt: 0, urge: 0, glow: 0 };
function begTick(dt, now) {
  dt = clamp((now - (beg.now || now)) / 1000, 0, .5); beg.now = now; // real time, even if frames are slow
  const licking = act && act.mode === 'lick', fed = licking || !playing; if (fed || opt.licks === 'off') beg.fedAt = now; beg.glow = licking ? 1 : Math.max(0, (beg.glow || 0) - dt / 5);
  purrTick(now, !playing || (act && act.mode === 'sad'));
  const here = playing && !openT && !(act && act.mode !== 'me'); if (stroke || act || !here) beg.last = now;
  const idle = (now - beg.last) / 1000; beg.urge = Math.max(smooth(6, 30, idle), (opt.who === 'me' ? .6 * smooth(45, 180, (now - beg.fedAt) / 1000) : smooth(20, 70, (now - beg.fedAt) / 1000)));
  chaseTick(dt, here); if (!here) { beg.show = 0; beg.mode = ''; beg.next = act && act.mode === 'lick' ? span(5, 9) : 2; mew(false); return; }
  if (idle < 180 || gaze.set > 0) gazeTick(dt, !!stroke);
  if (beg.glow > 0) poke(200); if (beg.show < 1) { beg.show = Math.min(1, beg.show + dt * 1.8); poke(200); }
  if (beg.mode) { if (beg.mode === 'mew' && beg.t < .15 && beg.t + dt >= .15) meow(beg.urge); beg.t += dt; poke(200); if (beg.t > (beg.mode === 'mew' ? 1.3 : 2.4)) { beg.mode = ''; beg.next = mixN(span(5, 11), span(.8, 3), beg.urge); mew(false); } }
  else { if (beg.urge > .6) beg.next = Math.min(beg.next, 3); // getting impatient
    if (idle < 180 && (beg.next -= dt * (act ? 4 : 1)) < 0) { beg.mode = Math.random() < .5 + .35 * beg.urge ? 'mew' : 'paw'; beg.t = 0; poke(200); } }
}
function mew(on, x, y) { const el = $('mew'); if (on) el.style.transform = `translate(${x}px,${y}px) rotate(6deg)`; el.classList.toggle('on', on); }
/* Now and then a small monster stomps in and chases Evie back and forth behind the jar, until she has had enough of it */
const KJ = {}, chase = { t: -1, next: 20, step: 0 };
function buildMonster() {
  const g = KJ.g = new T.Group(), body = KJ.body = new T.Group(), head = KJ.head = new T.Group(); g.visible = false; scene.add(g); g.add(body); body.add(head);
  const skin = std(0xffffff, { roughness: .85, map: canvasTex(256, 256, c => { c.fillStyle = '#6dbb92'; c.fillRect(0, 0, 256, 256); for (let i = 0; i < 46; i++) { c.fillStyle = 'rgba(58,138,102,.35)'; c.beginPath(); c.ellipse(Math.random() * 256, Math.random() * 256, span(4, 10), span(3, 7), 0, 0, TAU); c.fill(); } }) }),
    cream = std(0xf6e6b8, { roughness: .9 }), plate = std(0xff8f66, { roughness: .7 }), ink = std(0x2a1710, { roughness: .3 }), wht = std(0xffffff, { roughness: .4 }), red = std(0x8c2430, { roughness: .8 });
  const turned = (pts, m, par) => mesh(new T.LatheGeometry(new T.SplineCurve(pts.map(q => new T.Vector2(...q))).getPoints(40).map(q => new T.Vector2(Math.max(0, q.x), q.y)), 40), m, 0, 0, 0, par);
  turned([[0, .3], [.85, .38], [1.22, .95], [1.12, 1.65], [.78, 2.35], [.6, 2.8], [0, 3.05]], skin, body); ball(cream, 0, 1.3, .42, .88, 1.0, .82, body);
  // big soft head with a blunt snout, a grumpy brow and two snaggle teeth
  head.position.set(0, 3.05, .12); ball(skin, 0, .12, 0, .92, .76, .84, head); ball(skin, 0, -.12, .5, .74, .46, .62, head); ball(red, 0, -.3, .74, .5, .17, .4, head); ball(cream, 0, -.42, .5, .64, .24, .6, head);
  for (const s of [-1, 1]) { const tooth = mesh(new T.ConeGeometry(.085, .2, 12), wht, s * .3, -.17, 1.03, head); tooth.rotation.x = -.15; ball(ink, s * .16, .1, 1.09, .045, .035, .03, head);
    ball(wht, s * .43, .42, .56, .25, .27, .2, head); ball(ink, s * .41, .41, .73, .11, .14, .06, head); ball(wht, s * .37, .47, .785, .035, .04, .02, head); const b = ball(skin, s * .45, .66, .64, .3, .1, .2, head); b.rotation.z = s * .38;
    const arm = new T.Group(); arm.position.set(s * .86, 2.05, .4); body.add(arm); (KJ.arms = KJ.arms || []).push(arm); ball(skin, s * .08, -.02, .3, .19, .19, .42, arm); for (const k of [-1, 0, 1]) { const c = mesh(new T.ConeGeometry(.05, .15, 10), cream, s * .08 + k * .1, -.02, .74, arm); c.rotation.x = Math.PI / 2; }
    const leg = new T.Group(); leg.position.set(s * .62, .75, .1); g.add(leg); (KJ.legs = KJ.legs || []).push(leg); ball(skin, 0, -.1, 0, .5, .62, .56, leg); ball(skin, 0, -.56, .25, .46, .2, .6, leg); for (const k of [-1, 0, 1]) ball(cream, k * .24, -.62, .8, .1, .1, .12, leg); }
  const tail = KJ.tail = new T.Group(); tail.position.set(0, .85, -.7); body.add(tail);
  const tc = new T.CatmullRomCurve3([new V3(0, .1, .3), new V3(0, -.2, -.6), new V3(0, -.3, -1.4), new V3(0, .15, -2.1)]), tg = new T.TubeGeometry(tc, 30, 1, 18), tp = tg.attributes.position;
  for (let i = 0; i <= 30; i++) { const c = tc.getPointAt(i / 30), q = .72 * Math.pow(1 - i / 30, .8) + .02; for (let k = 0; k <= 18; k++) { const n = i * 19 + k; tp.setXYZ(n, c.x + (tp.getX(n) - c.x) * q, c.y + (tp.getY(n) - c.y) * q, c.z + (tp.getZ(n) - c.z) * q); } } tg.computeVertexNormals(); mesh(tg, skin, 0, 0, 0, tail);
  const spike = (y, z, s, tilt, par) => { const o = mesh(new T.ConeGeometry(.5, 1.15, 20), plate, 0, y, z, par); o.scale.set(.32 * s, s, s); o.rotation.x = tilt; }; // rounded plates down her back
  spike(.62, -.55, .62, -.6, head); spike(2.65, -.72, .8, -1.0, body); spike(1.95, -1.12, 1.0, -1.15, body); spike(1.2, -1.35, .85, -1.3, body); spike(.32, -.75, .55, -.5, tail); spike(.0, -1.35, .4, -.3, tail);
  for (const q of [body, head, tail, ...KJ.arms, ...KJ.legs]) fuse(q);
  KJ.sh = pets.cat.sh.clone(); KJ.sh.visible = false; scene.add(KJ.sh);
}
const ENDS = 10.4;
function chaseTick(dt, here) {
  if (chase.t >= 0) { if (!here) { chase.t = -1; chase.next = chase.t > 7 ? span(60, 100) : 8; rawr(false); return; } chase.t += dt; poke(200); beg.mode = ''; beg.next = 4;
    if (chase.t > ENDS) { chase.t = -1; chase.next = span(60, 100); beg.glow = .6; } return; }
  if (here && opt.monster && !paused && !won && (chase.next -= dt) < 0) { chase.t = 0; chase.step = -1; chase.said = 0; poke(300); }
}
function rawr(on, x, y) { const el = $('rawr'); if (on) el.style.transform = `translate(${x}px,${y}px) rotate(-6deg)`; el.classList.toggle('on', on); }
/* Where everyone is at time t. x runs across the screen: -1 and 1 are just out of sight */
function chasePlan(t, home) {
  const go = (a, b, t0, t1) => a + (b - a) * clamp((t - t0) / (t1 - t0), 0, 1), stand = .4;
  const e = t < 1.2 ? { x: home, dir: 0, fear: smooth(.3, .8, t) } : t < 3.2 ? { x: go(home, 1.15, 1.2, 2.5), dir: 1, run: 1 } : t < 6.1 ? { x: go(1.15, -1.15, 3.2, 4.7), dir: -1, run: 1 } : t < 7 ? { x: go(-1.15, stand, 6.1, 7), dir: 1, run: 1 }
    : t < 9.5 ? { x: stand, dir: -.75 * smooth(7, 7.3, t), mew: Math.sin(Math.PI * clamp((t - 7.9) / 1.1, 0, 1)) } : { x: stand + (home - stand) * smooth(9.5, 10.3, t), dir: -.75 * (1 - smooth(9.5, 9.9, t)) };
  const m = t < 1.2 ? { x: go(-1.35, -.98, .2, 1.2), dir: 1, run: 1 } : t < 3.5 ? { x: go(-.98, 1.35, 1.2, 3.1), dir: 1, run: 1 } : t < 6.4 ? { x: go(1.35, -1.35, 3.6, 5.5), dir: -1, run: 1 } : t < 7.7 ? { x: go(-1.35, -.4, 6.6, 7.7), dir: 1, run: 1 }
    : t < 8.7 ? { x: -.4 - .08 * smooth(8.1, 8.3, t), dir: .85, scared: smooth(8.05, 8.2, t), hop: Math.sin(Math.PI * clamp((t - 8.1) / .4, 0, 1)) } : { x: go(-.48, -1.45, 8.7, 9.6), dir: -1, run: 1.5, scared: 1 };
  return { e, m };
}
function chaseFrame(P, sc, home, D) {
  const t = chase.t, front = Math.atan2(Math.cos(view.az), Math.sin(view.az)), half = Math.tan(cam.fov * Math.PI / 360) * vw / vh, put = (o, x, d, y) => { const W = half * (cam.position.length() + d) + 1.15 * sc; o.position.set(-Math.cos(view.az) * d + Math.sin(view.az) * x * W, y, -Math.sin(view.az) * d - Math.cos(view.az) * x * W); return W; };
  const W0 = half * (cam.position.length() + D) + 1.15 * sc, { e, m } = chasePlan(t, home / W0), trot = calm ? 0 : Math.abs(Math.sin(t * 13)), y = P.g.position.y;
  put(P.g, e.x, D, y + (e.run ? trot * .3 * sc : 0) + .1 * (e.mew || 0)); P.g.rotation.y = front + e.dir * (e.run ? 1.05 : .9); P.g.rotation.z = e.run && !calm ? Math.sin(t * 13) * .07 : 0; P.sh.position.set(P.g.position.x, -.08, P.g.position.z);
  P.eyes.visible = true; P.shut.visible = false; P.tail.rotation.z = Math.sin(t * 13) * .2; const back = Math.max(e.fear || 0, e.run ? 1 : 0); for (const r of P.ears) r.rotation.z = r.userData.r - r.userData.s * (.22 * back + .12 * (e.mew || 0)); if (e.fear) { P.head.rotation.y = -.7 * e.fear; lookTo(P, -.05, 0); }
  if (e.mew) { mouth(P, e.mew); P.head.rotation.x = -.05; }
  const g = KJ.g, k = (y + 1.35 * sc + .09) / 4.15, step = t * (m.run || 0) * 7.5, up = (m.hop || 0) * .5 * k, shy = m.scared || 0; g.visible = Math.abs(m.x) < 1.34; put(g, m.x, D + 1.1 - 1.5 * smooth(.55, 1.1, view.el), -.09 + up); g.scale.setScalar(k); g.rotation.y = front + m.dir * .95;
  KJ.sh.visible = g.visible; KJ.sh.material.opacity = 1; KJ.sh.position.set(g.position.x, -.079, g.position.z); KJ.sh.scale.setScalar(1.3);
  KJ.body.rotation.z = m.run && !calm ? Math.sin(step) * .09 : 0; KJ.body.position.y = m.run ? calm ? 0 : Math.abs(Math.cos(step)) * .12 : .03 * Math.sin(t * 5); KJ.head.rotation.set(-.08 - .12 * shy, 0, m.run ? -Math.sin(step) * .06 : 0); KJ.tail.rotation.y = Math.sin(step * .5 + t) * .3;
  KJ.legs.forEach((l, i) => { const a = m.run ? Math.sin(step + i * Math.PI) : 0; l.rotation.x = -a * .5; l.position.y = .75 + Math.max(0, a) * .3; }); KJ.arms.forEach((a, i) => { a.rotation.x = -(.15 + 1.1 * shy) + Math.sin(t * 14 + i * 2) * (m.run ? .22 : .04); });
  if (m.run && g.visible) { const n = Math.floor(step / Math.PI); if (n !== chase.step) { chase.step = n; if (!paused) beep(m.scared ? 190 : 125, m.scared ? 90 : 48, .13, m.scared ? .1 : .2); } }
  if (t > 7.95 && !chase.said) { chase.said = 1; meow(1); }
  const loud = (t > .7 && t < 2.1) || (t > 4 && t < 5.2) || (t > 8.2 && t < 9.1); if (loud && g.visible) { const v = new V3(m.dir > 0 ? .4 : -.4, 4.0, .3).applyMatrix4(g.matrixWorld).project(cam); $('rawr').textContent = shy ? 'eep!' : 'rawr'; rawr(true, clamp((v.x + 1) / 2 * vw, 8, vw - 84), clamp((1 - v.y) / 2 * vh, 84, vh)); } else rawr(false);
  if (e.mew > .25) { const v = new V3(1.1, .5, 0).applyMatrix4(P.g.matrixWorld).project(cam); mew(true, clamp((v.x + 1) / 2 * vw, 8, vw - 90), Math.max(160, (1 - v.y) / 2 * vh + 34)); } else mew(false);
}
let evieFor = '', evieSize = 1, ref = null;
function refCam(el) { // the camera as it would be at normal zoom
  ref = ref || cam.clone(); ref.copy(cam, false); const cy = TOP / 2; ref.position.set(Math.cos(view.az) * Math.cos(el) * fit, cy + Math.sin(el) * fit, Math.sin(view.az) * Math.cos(el) * fit); ref.lookAt(0, cy, 0); ref.updateMatrixWorld(); ref.updateProjectionMatrix(); return ref;
}
function begFrame(now) {
  KJ.g.visible = KJ.sh.visible = false; const P = pets.cat; P.g.rotation.z = 0; P.g.visible = beg.show > 0; if (!P.g.visible) { P.sh.visible = false; return; } if (P.g.parent !== scene) scene.add(P.g);
  const t = beg.t, m = beg.mode === 'mew' ? Math.sin(Math.PI * clamp(t / 1.1, 0, 1)) : 0, w = beg.mode === 'paw' ? smooth(0, .4, t) * (1 - smooth(1.95, 2.35, t)) : 0, look = smooth(.55, 1.1, view.el), D = 2.7 - .35 * look, // look: 0 side on, 1 looking down into the jar
    up = beg.show * beg.show * (3 - 2 * beg.show);
  const side = -.25, away = (q, y) => new V3(-Math.cos(view.az) * q, y, -Math.sin(view.az) * q), low = s => -.09 + s * (P.tall + .02);
  const sitAt = (s, el, D) => { const q = refCam(el).position, eyeR = Math.hypot(q.x, q.z), chin = q.y + (TOP + .03 - q.y) * (eyeR + D - .9 * s) / (eyeR + RN + .06) + .6 * s; return clamp(chin, low(s), low(s) + .75 * 2.72 * s); }; // high enough for her chin to clear the rim
  const key = [vw, vh, TOP, fit].join(); if (key !== evieFor) { evieFor = key; evieSize = TOP * .385; for (let i = 0; i < 8; i++) { const s = evieSize, y = sitAt(s, .45, 2.7) + 1.42 * s; if ((1 - away(2.7, y).project(ref).y) / 2 * vh > 6) break; evieSize *= .95; } }
  const sc = evieSize, sit = sitAt(sc, view.el, D);
  P.g.scale.setScalar(sc); const long = 1 + (sit - low(sc)) / (2.72 * sc); P.body.scale.y = .8 * long;
  P.g.position.set(-Math.cos(view.az) * D + Math.sin(view.az) * side, sit + .06 * Math.max(m, w) - (1 - up) * 3.2, -Math.sin(view.az) * D - Math.cos(view.az) * side);
  P.sh.visible = true; P.sh.material.opacity = up; P.sh.position.set(P.g.position.x, -.08, P.g.position.z); P.g.rotation.y = Math.atan2(Math.cos(view.az), Math.sin(view.az));
  P.head.rotation.set(-.14 * m + .1 - .5 * look + .1 * gaze.nod, .07 * m + .05 * gaze.nod, .12 * w); lookTo(P, gaze.x, gaze.y); mouth(P, m); const bliss = beg.glow > .25 && !beg.mode; P.eyes.visible = !bliss; P.shut.visible = bliss; bendTongue(P, 0, 0, 0); P.g.position.x += .006 * joy() * beg.glow * Math.sin(now * .15);
  for (const r of P.ears) r.rotation.z = r.userData.r + r.userData.s * -.12 * m; P.tail.rotation.z = Math.sin(t * 5) * .12 * Math.max(m, w); P.tail.scale.x = .6;
  P.paw.visible = w > .01; P.leg.visible = !P.paw.visible; P.paw.position.set(.5, -.1 - .86 * long, .5); P.paw.scale.setScalar(.86); P.paw.rotation.set(2.5 * (1 - w) + .5 * w, 0, w * (-.82 + .13 * Math.sin(t * 9)), 'ZXY');
  if (m > .25 && !act) { const v = new V3(1.1, .5, 0).applyMatrix4(P.g.matrixWorld).project(cam); mew(true, (v.x + 1) / 2 * vw, (1 - v.y) / 2 * vh); } else mew(false);
  if (chase.t >= 0) chaseFrame(P, sc, side, D);
}
function petFrame(dt) {
  ps.dim.visible = ME.g.visible = ME.arm.visible = false;
  for (const k in pets) pets[k].g.visible = false; for (const k in petTools) petTools[k].visible = false; petBlob.visible = false; if (shed) for (const o of shed) o.visible = false;
  if (!act) return; poke(200); if (stroke && act.t < act.out) act.t = act.out; // clear out when you get back to work
  if (act.mode === 'me') return holdFrame(dt);
  act.t += dt; const A = act, P = pets[A.kind], LAP = .75, eat = A.laps * LAP, PRE = A.mode === 'sad' ? .4 : .95, smackT = 2.1, t = A.t - PRE; A.out = PRE + eat + smackT; const e = A.t - A.out;
  if (e > .45) return play(null);
  const show = smooth(0, .45, A.t) * (1 - smooth(0, .45, e)), upp = 2 * 10 * Math.tan(Math.PI / 12) / vh, s = Math.min(Math.min(vw, 560) * .9 * upp / 2.4, 1.5), top = vh - $('bot').offsetHeight;
  pcam.aspect = vw / vh; pcam.updateProjectionMatrix(); if (P.g.parent !== ps) ps.add(P.g); P.g.rotation.y = P.g.rotation.z = 0; P.paw.visible = false; P.leg.visible = true; P.tail.scale.x = 1; P.body.scale.y = .8; P.g.visible = true; P.g.scale.setScalar(s * (.86 + .14 * show)); const lean = A.mode === 'sad' ? 0 : smooth(-.35, .1, t) * (1 - smooth(eat, eat + .5, t)); // she leans in to the spoon, then sits back
  P.g.position.set(0, .13 * vh * upp - (1 - show) * 6.5 - .1 * s * lean, -.35 * s + .45 * s * lean);
  ps.dim.visible = true; ps.dim.material.opacity = .45 * show; $('hud').classList.toggle('licking', e < 0);
  let len = 0, curl = 0, sway = 0, jaw = 0, nod = 0, roll = 0, happy = false, wig = 0;
  if (A.mode === 'sad') { roll = .24 * smooth(0, .3, t); nod = .1; wig = -.25; }
  else if (t >= 0) {
    const n = Math.min(A.laps - 1, Math.floor(t / LAP)), u = Math.min(1, t / LAP - n), up = smooth(.2, .8, u), on = t < eat ? 1 : 0; // laps: reach under the utensil, draw up over it
    if (on && u > .12 && n !== A.lap) { A.lap = n; lap(); }
    const v = t - eat, L = smooth(.3, .95, v) * (1 - smooth(1.2, 1.85, v)), sweep = smooth(.45, 1.15, v); // then one slow lick round her nose, and away
    len = on ? .92 * Math.sin(u * Math.PI) ** .8 : L; curl = on ? .5 * up : .25 + .75 * sweep; sway = on ? 0 : .05 * Math.sin((sweep - .5) * Math.PI) * L;
    jaw = Math.max(.62 * smooth(0, .22, t) * (1 - smooth(-.12, .25, v)) * (.88 + .12 * Math.sin(u * Math.PI)), .5 * smooth(.2, .6, v) * (1 - smooth(1.4, 1.95, v)));
    nod = on ? .14 * Math.cos(u * TAU) * smooth(0, .2, t) : mixN(.14, -.12 * L, smooth(0, .4, v)); roll = -.06 * L; happy = on ? u > .55 || n > 0 : true; wig = Math.sin(t * 5) * .05 * (1 - smooth(eat, eat + 1, t));
  }
  P.head.rotation.set(nod, 0, roll); mouth(P, jaw);
  P.g.updateMatrixWorld(true); if (false) { const q = .035 * Math.sin(A.t * 6.5) * (A.mode === 'sad' ? .2 : 1) + .12 * (1 - show); P.g.scale.set(s * (1 - q * .7), s * (1 + q), s); } // jelly wobble
  lookTo(P, 0, A.mode === 'sad' ? 0 : .04 * smooth(.25, .55, A.t) * (1 - smooth(eat, eat + .3, t))); // eyes on the spoon as it comes
  bendTongue(P, len, curl, sway); P.eyes.visible = !happy; P.shut.visible = happy;
  for (const r of P.ears) r.rotation.z = (r.userData.r || 0) + r.userData.s * wig;
  if (P.tail) P.tail.rotation.z = Math.sin(A.t * 2.4) * .09;
  if (A.mode === 'lick') { // the utensil, held out from the bottom right
    // seen from where you sit: your hand comes up from below, holding it out to her with the load facing up
    const g = petTools[A.tool], fing = A.tool === 'finger', gone = smooth(eat + .02, eat + .6, t), here = smooth(.05, .7, A.t) * (1 - gone), S = s * (fing ? 1.0 : 1.12), b = BLOB[A.tool];
    const u = new V3(.3, -.6, .74).normalize(), z = new V3(0, -1, -.25); z.addScaledVector(u, -z.dot(u)).normalize(); M4.makeBasis(new V3().crossVectors(u, z), u, z); g.quaternion.setFromRotationMatrix(M4);
    const grip = g.quaternion.clone(), at = new V3(0, -.55 + .02 * Math.sin(t * 7.8), 1.34).multiplyScalar(s).add(new V3(0, .13 * vh * upp - .1 * s, .1 * s)); // where her tongue meets it
    at.add(new V3(.5, -3.6, 1.6).multiplyScalar((1 - here) * s)); if (A.tool === 'knife') g.quaternion.multiply(new T.Quaternion().setFromAxisAngle(UP, .9));
    g.visible = here > .01; g.scale.setScalar(S); g.position.copy(new V3(b[0], b[1], b[2]).multiplyScalar(-S).applyQuaternion(g.quaternion)).add(at);
    putBlob(g, A, A.amt * clamp(1 - t / (eat * .92), 0, 1), S * 1.12, S); gramAt(t < .2 && show > .8 && e < 0, vw * .24, vh * .8);
    ps.dim.visible = true;
  }
  ren.autoClear = false; ren.clearDepth(); ren.render(ps, pcam); ren.autoClear = true;
}

/* ---------- Loop ---------- */
let last = 0, drawn = 0;
/* Overloading: past full, the pile keeps growing, and what won't stay on drops back into the jar. Lift an overloaded tool out and it drips on the tablecloth, where it stays */
const HEAP = 1.6, DROP = .04, MESS = 90; let mess = [], slop = 0, stainM, dropM, falling = [];
function addLoad(m) { load += m; if (load > tool.cap) slop += Math.min(m, load - tool.cap) * .55; const top = tool.cap * HEAP; if (load > top) slop += (load - top) * .45; }
function ooze() { // while you scrape, the tool is inside the jar, so the overflow lands back on the bottom
  slop = Math.min(slop, load - tool.cap); let n = 0; while (slop > DROP && n++ < 2) { const m = Math.max(DROP, slop / 2), a = Math.random() * TAU, q = span(0, .16); slop -= m; load -= m;
    const x = pose.tp.x * .9 + Math.cos(a) * q, z = pose.tp.z * .9 + Math.sin(a) * q, k = Math.min(1, .8 / (Math.hypot(x, z) || 1)); falling.push({ t: -n * .07, back: true, m, x: x * k, z: z * k, y: Math.max(.25, pose.tp.y + .1), s: .13 + Math.min(.08, m) }); poke(1200); }
  if (load <= tool.cap) slop = 0;
}
function plopBack(f) { // put it back on the floor of the jar, ready to be scraped again
  const c = contact(new V3(f.x, 0, f.z)), cells = []; let sum = 0; const [a, b] = eachCell(c, c.p, .17, (k, j, x, y, z) => { const d = Math.sqrt(x * x + y * y + z * z) / .17; if (d < 1) { const w = (1 - d * d) ** 1.5; cells.push(k, w); sum += w * AREA[j]; } });
  if (sum > 0) for (let i = 0; i < cells.length; i += 2) H[cells[i]] = Math.min(1, H[cells[i]] + cells[i + 1] * f.m / sum); pushTex(a, b); beep(150, 70, .07, .05); if (!stroke) { measure(); hud(); } save();
}
function dribble() { // on the way out of the jar
  slop = 0; const over = load - tool.cap, n = Math.min(10, Math.ceil(over / tool.cap * 14)), m = over * .6 / n; for (let i = 0; i < n; i++) { load -= m; drip(m, .12 + i * .055); }
}
function drip(m, wait) {
  const th = view.az + (Math.random() < .5 ? -1 : 1) * span(.4, 1.7), q = Math.random(); stats.spilt = (stats.spilt || 0) + m;
  falling.push({ t: -wait, th, r: 1.25 + 1.15 * q * q, s: span(.15, .3), y: TOP + span(.02, .25) }); poke(1500);
}
function splatTex() { return canvasTex(256, 256, c => { // white, tinted to match the jar
  c.translate(128, 128); const blot = (k, f) => { c.fillStyle = f; c.beginPath(); for (let i = 0; i <= 60; i++) { const a = i / 60 * TAU, q = k * (78 + 7 * Math.sin(a * 2 + 1) + 5 * Math.sin(a * 3 + 2) + 3 * Math.sin(a * 5)); c.lineTo(Math.cos(a) * q, Math.sin(a) * q); } c.fill(); };
  blot(1.04, '#e3ddd6'); for (const [x, y, q] of [[104, 40, 10], [-92, 66, 13], [-30, -106, 9]]) { c.fillStyle = '#efeae4'; c.beginPath(); c.arc(x, y, q, 0, TAU); c.fill(); }
  blot(.95, '#f3efea'); }); }
function buildMess() {
  stainM = new T.InstancedMesh(new T.PlaneGeometry(2, 2).rotateX(-Math.PI / 2), new T.MeshBasicMaterial({ map: splatTex(), transparent: true, depthWrite: false }), MESS); stainM.frustumCulled = false; stainM.count = 0; stainM.renderOrder = -1; scene.add(stainM);
  dropM = new T.InstancedMesh(new T.SphereGeometry(1, 14, 10), blob.material, 24); dropM.frustumCulled = false; dropM.count = 0; scene.add(dropM); tintMess();
}
function tintMess() { if (stainM) { stainM.material.color.copy(blob.material.color).multiplyScalar(1.75); drawMess(); } }
const setAt = (M, i, x, y, z, a, sx, sy, sz) => M.setMatrixAt(i, new T.Matrix4().compose(new V3(x, y, z), new T.Quaternion().setFromAxisAngle(UP, a), new V3(sx, sy, sz)));
function drawMess() { if (!stainM) return; mess.forEach((q, i) => setAt(stainM, i, q[0], -.084, q[1], q[3], q[2], 1, q[2] * q[4])); stainM.count = mess.length; stainM.instanceMatrix.needsUpdate = true; }
function clearMess() { mess = []; falling = []; slop = 0; if (dropM) dropM.count = 0; drawMess(); }
function messTick(dt) {
  if (!falling.length) { if (dropM.count) dropM.count = 0; return; } let n = 0; poke(200);
  falling = falling.filter(f => { f.t += dt; if (f.t < 0) return true; const v = f.back ? f.y : f.y + .09, T1 = Math.sqrt(v / 4.2), k = Math.min(1, f.t / T1);
    if (k >= 1 && f.back) { plopBack(f); return false; }
    if (k >= 1) { const x = Math.cos(f.th) * f.r, z = Math.sin(f.th) * f.r, gap = q => Math.hypot(q[0] - x, q[1] - z), c = mess.length ? mess.reduce((a, b) => gap(a) < gap(b) ? a : b) : null, near = c && (mess.length >= MESS || gap(c) < c[2] * .75) ? c : null; // a drip that lands on a puddle joins it
      if (near) near[2] = Math.min(.5, Math.hypot(near[2], f.s * .55)); else mess.push([+x.toFixed(3), +z.toFixed(3), +f.s.toFixed(3), +span(0, TAU).toFixed(2), +span(.75, 1.1).toFixed(2)]);
      drawMess(); beep(190, 80, .09, .09); if (mess.length === 1) say('That’s going to stain.'); save(); return false; }
    if (n < 24) { const q = RN + .06 + (f.r - RN - .06) * Math.min(1, k * 1.25), s = f.s * .32; setAt(dropM, n++, f.back ? f.x : Math.cos(f.th) * q, f.y - v * k * k, f.back ? f.z : Math.sin(f.th) * q, 0, s, s * (1 + .9 * k), s); } return true; });
  dropM.count = n; dropM.instanceMatrix.needsUpdate = true;
}
/* In the close-ups an overloaded tool sheds a few slow drips */
let shed; function shedDrips(A, S) {
  shed = shed || [0, 1, 2].map(() => mesh(new T.SphereGeometry(1, 14, 10), blob.material, 0, 0, 0, ps)); const on = petBlob.visible && A.amt > 1.02;
  shed.forEach((o, i) => { const k = (A.t * .75 + i * .37) % 1, w = smooth(0, .3, k); o.visible = on; if (!on) return; const q = .045 * S * w; o.position.set(petBlob.position.x + (i - 1) * .1 * S, petBlob.position.y - petBlob.scale.y * .75 - 3.2 * S * Math.max(0, k - .3) ** 2, petBlob.position.z); o.scale.set(q, q * (1.2 + 1.4 * k), q); });
}
/* Between scrapes a part-full tool hovers over the rim with its load facing you, so you can see how it's filling up */
function restPose() {
  const X = new V3().setFromMatrixColumn(cam.matrixWorld, 0), Y = new V3().setFromMatrixColumn(cam.matrixWorld, 1), Z = new V3().setFromMatrixColumn(cam.matrixWorld, 2), fing = tool.id === 'finger';
  const u = X.clone().multiplyScalar(.62).addScaledVector(Y, .76).addScaledVector(Z, .1).normalize(), z = Z.clone().multiplyScalar(-1); z.addScaledVector(u, -z.dot(u)).normalize();
  M4.makeBasis(new V3().crossVectors(u, z), u, z); pose.tq.setFromRotationMatrix(M4); if (tool.id === 'knife') pose.tq.multiply(new T.Quaternion().setFromAxisAngle(UP, .9));
  pose.tp.set(0, TOP, 0).addScaledVector(X, fing ? .3 : .22).addScaledVector(Y, .12).addScaledVector(Z, .75);
}
function animTool(dt) {
  const was = pose.rest; pose.rest = playing && !stroke && !act && load > .004; if (pose.rest) { restPose(); pose.lift = 0; } if (pose.rest !== was) poke(1200);
  const g = toolG[tool.id]; for (const o of TOOLS) if (o !== tool) toolG[o.id].visible = false;
  const kt = 1 - Math.exp(-dt * (pose.rest ? 8 : 26 - 15 * feel.cling * Math.min(1, load / tool.cap * 3 + .3))); feel.jolt *= Math.exp(-dt * 16); pose.p.lerp(pose.tp, kt); pose.q.slerp(pose.tq, kt); pose.lift += ((pose.on || pose.rest ? 0 : 1.6) - pose.lift) * (1 - Math.exp(-dt * (pose.on ? 22 : 8)));
  g.visible = playing && (pose.on || pose.rest || pose.lift < 1.1); g.quaternion.copy(pose.q); g.position.copy(pose.p).addScaledVector(UP, pose.lift); if (feel.jolt > .01) { g.rotateZ(feel.side * .11 * feel.jolt); g.rotateX(.07 * feel.jolt); g.position.y += .05 * feel.jolt; }
  const f = load / tool.cap; blob.visible = g.visible && f > .03; if (blob.visible) { const b = BLOB[tool.id], s = Math.cbrt(f); blob.position.set(b[0], b[1], b[2]).applyQuaternion(g.quaternion).add(g.position); blob.quaternion.copy(g.quaternion); blob.scale.set(b[3] * s, b[4] * s, b[5] * s); studs(blob, f, NUTR); }
}
let slowF = 0, sharp = Math.min(devicePixelRatio || 1, 2);
function pace(gap, now) { // if drawing stays under about 40 frames a second, draw slightly softer
  if (!playing || openT || now > wake || gap > 200) return; slowF = clamp(slowF + (gap > 25 ? 1 : -1.5), 0, 24); if (slowF >= 24 && sharp > 1.25) { sharp = Math.max(1.25, sharp - .25); slowF = 0; ren.setPixelRatio(sharp); size(); }
}
function frame(now) {
  requestAnimationFrame(frame); const gap = now - last, dt = Math.min(.1, gap / 1000); last = now; pace(gap, now);
  if (playing && !paused && !document.hidden) stats.time += dt; clockTick(now); if (!paused) begTick(dt, now); tutTick(now);
  if (!playing && !calm) { if ($('start').hidden) view.taz += dt * .28; else view.taz = Math.sin(now * .0006) * .55; poke(100); }
  if (now > wake && now - drawn < 400) return; drawn = now; // when nothing moves, still redraw now and then in case the browser dropped the picture

  const k = 1 - Math.exp(-dt * (calm ? 60 : 9)); view.az += (view.taz - view.az) * k; view.el += (view.tel - view.el) * k; view.d += (view.td - view.d) * k;
  const d = fit * view.d, cy = TOP / 2; cam.position.set(Math.cos(view.az) * Math.cos(view.el) * d, cy + Math.sin(view.el) * d, Math.sin(view.az) * Math.cos(view.el) * d); cam.lookAt(0, cy, 0); cam.updateMatrixWorld();
  if (openT) { const t = calm ? 2 : (now - openT) / 1000; lid.rotation.y = t * 7; lid.position.y = TOP + smooth(.1, 1, t) * 1.2 + smooth(.6, 1.3, t) * 4; lid.visible = t < 1.3;
    const l = smooth(.5, 1.2, t); label.visible = l < 1; label.material.opacity = labelIn.material.opacity = 1 - l; label.position.set(Math.cos(view.az) * l * .9, label.userData.y, Math.sin(view.az) * l * .9); if (t > 1.4) openT = 0; }
  animTool(dt); messTick(dt);
  pbU.pulse.value = now < pulseT ? .5 - .5 * Math.cos((pulseT - now) / 1000 * 7.85) : 0; glassU.shine.value = won ? 1 : 0;
  if (dirtyTex) { tex.needsUpdate = true; dirtyTex = false; } begFrame(now); ren.render(scene, cam); petFrame(dt);
}
try {
  if (!T) throw new Error('three.js did not load');
  choosejar(JARS[0], true); const old = restore(); if (!old) fillJar(); init(); pushTex();
  $('load').hidden = true; $('picks').hidden = false; if (old && cleanPct() > .5) { $('resume').hidden = false; $('resume').textContent = `Keep scraping ${jar.brand} (${Math.floor(cleanPct())}% clean)`; $('open').classList.remove('go'); } view.tel = .2; size(); requestAnimationFrame(frame);
} catch (e) { $('load').textContent = 'The 3D jar couldn’t load. Check your connection, then reload in an up-to-date browser.'; console.error(e); }
}
