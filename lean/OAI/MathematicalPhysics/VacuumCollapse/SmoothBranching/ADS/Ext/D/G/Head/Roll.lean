module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Head.Bite
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Head.Register

/-!
# Through speeds of transition phases

Quantitative properties. See ADS `dann` (especially tests for mixed
phases); the parabolic approximations use subprice tiering internally
(compare F.C12).

`b.Radio f`, where `b : Roll m K` is in the design condition
`b.Register f`, gathers speed properties for use on:

* pitch tests in a meridian frame
* transmission through other edge operators in the packet argument
* transmission in the axial reduction.

Phase speeds in this file use **radians**, including on the mask. One
can locally unwrap tones, with a width suitable for studying the speeds.
Rather than requiring interaction of charts in this file, we let
`Frame` express the simple frame relation. Then `tangent` is for
testing against a ruling direction (e.g., from an ordinary packet),
or a probe trajectory at meridian inclination specified to leading
order.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Head.Roll

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Classical

open Ultra ZoomCalc DSL D.Geo DSL.Geo
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom] {m : Menu}

/-- Price gain in a through speed. -/
abbrev clarity (m : Menu) (f : ℝ) := f * (0.05 * pitchFee m)

/-- Width budget on one hue. -/
abbrev aperture (f : ℝ) (h : Hue m) := f * (1e7 * h.band.scale)

/-- Width budget for unwrapping. -/
abbrev scope (m : Menu) (f : ℝ) := f * (1e7 * db m)

section
variable (b : Roll m K)

abbrev On (h : Hue m) (x : K4) : Prop := Stave.Bright ((b.chart h).pad x)

/-- Scaled Rosen Jacobian. -/
def columns (h : Hue m) (a : Coord K) : Geo.Mat K :=
  b.jac h a * Matrix.diagonal ![b.pitch^2,b.pitch,b.pitch,1]

/-- Columns of the model scaled meridian frame written in pitch-scaled Rosen,
where a is the pitch coefficient. -/
def mer (a : K) : Geo.Mat K :=
  !![a^2/2,1,a,0; a,0,1,0; 0,0,0,1; 1,0,0,0]

/-- Candidate scaled meridian frame N at x, satisfying the frame relation on
all illuminated G charts. Columns in order (+,−,Z,X), with the minus column
multiplied by pitch squared, Z,X multiplied by pitch. -/
def Frame (f : ℝ) (x : K4) (N : Geo.Mat K) : Prop :=
  ∀ h a, b.Lit h a → (b.chart h).pos a = x →
    Price (clarity m f) ((b.columns h a)⁻¹ * N - mer (b.angle h))

/-- Coordinates of an incoming direction of pitch coefficient c. -/
def tangent (c : K) : K4 :=
  ![1,c^2/2,-c,0]

/-- Candidate incoming cartesian vector X. -/
def Incoming (f : ℝ) (x : K4) (c : K) (X : K4) : Prop :=
  ∃ N v, b.Frame f x N ∧ Price (clarity m f) (v - tangent c) ∧ X = N *ᵥ v

/-- Acceptable pitch test for a hue: lower pitch, or another G pitch. -/
def Away (h : Hue m) (c : K) : Prop :=
  |c| ≤ 4 ∨ ∃ k ≠ h, c = b.angle k

/-- Mask phase factor at harmonic one. -/
def ping (h : Hue m) (x : K4) : KC :=
  let t := b.chart h
  ∑ j, (t.share j x : KC) * KC.wave (b.mask h (t.back j x).1)

def pingHz (h : Hue m) (x : K4) : K4 :=
  fun i => (difZ (b.ping h) x (Pi.single i 1) * star (b.ping h x)).im

/-- Hard factor under the additive convention. -/
def loop (s : Score m K) (h : Hue m) (x : K4) : KC :=
  let t := b.chart h
  ∑ j, (t.share j x : KC) * KC.phase (b.music h (s.hard h) (t.back j x))

/-- Hard tone using the additive convention. -/
def additive (s : Score m K) (x : K4) : KC := ∏ h ∈ s.pegs, b.loop s h x

def additiveHz (s : Score m K) (x : K4) : K4 :=
  fun i => (difZ (b.additive s) x (Pi.single i 1) * star (b.additive s x)).im

end

/-- Local unwrapping of a tone. -/
def Wrap (g : K4 → KC) (d : K4 → K4) (w : ℝ) (x : K4) : Prop :=
  ∃ φ : K4 → K, Hol φ (disc w x) ∧ ∀ y ∈ disc w x,
    g y = KC.phase (φ y) ∧ ∀ v, difZ φ y v = d y ⬝ᵥ v

/-- Soft through-speed exponent (at harmonic one). -/
abbrev softFee (f : ℝ) (h : Hue m) : ℝ := f * (h.mask - 2 * pitchFee m)

/-- Hard through-speed exponent. -/
abbrev hardFee (f : ℝ) (s : Score m K) : ℝ :=
  f * (Spice.hard m + (if s.horns.Nonempty then 2 else 1) *
    (Spice.dilation m - pitchFee m))

/-- Permute from Rosen to meridian order, as for a chart at pitch zero. -/
def perm (p : K4) : K4 := ![p 3, p 0, p 1, p 2]

section
variable (b : Roll m K)

/-- Mask gradient in its Rosen coordinates. -/
def pingChart (h : Hue m) (a : Coord K) : K4 :=
  let y := (b.spindle h).center a.1
  b.turn • ![b.soft h + b.fix h y 0,
              b.soft h * b.pitch + b.fix h y 1, 0, 0]

/-- Meridian-frame model of mask gradient. -/
def castSoft (h : Hue m) : K4 :=
  (b.turn * b.soft h * b.pitch ^ 2) • perm (b.yawMask h 0)

/-- Meridian-frame model of hard gradients. -/
def castHard (s : Score m K) : K4 :=
  if s.horns.Nonempty then b.phys • perm (b.pitchNormal s 0)
  else (b.phys * b.q) • perm (b.pitchExc s 0)

end

/-- Tests for one mask oscillator, and calibration. -/
structure ClearPing (b : Roll m K) (f : ℝ) (h : Hue m) : Prop where
  unwrap (x) : b.On h x → Wrap (b.ping h) (b.pingHz h) (aperture f h) x
  spin (a) : b.Lit h a → b.ping h ((b.chart h).pos a) = KC.wave (b.mask h a.1)
  chart (a) : b.Lit h a →
    (b.jac h a)ᵀ *ᵥ b.pingHz h ((b.chart h).pos a) = b.pingChart h a
  hol (x) : b.On h x → Hol (b.pingHz h) (disc (aperture f h) x)
  lifts : LiftsOn (b.pingHz h) {x | b.On h x}
  price (x) : b.On h x →
    Price (-(f * h.mask + aperture f h)) (b.pingHz h x)
  listen (c) : b.Away h c → ExactPrice (-softFee f h) (b.listenMask h c)
  arc (c) : b.castSoft h ⬝ᵥ tangent c = b.listenMask h c
  cast : Price (-softFee f h) (b.castSoft h)
  frame (x N) : b.On h x → b.Frame f x N →
    Price (clarity m f - softFee f h) (Nᵀ *ᵥ b.pingHz h x - b.castSoft h)
  speed (x c X) : b.On h x → b.Incoming f x c X → Price 0 c →
    Price (clarity m f - softFee f h)
      (b.pingHz h x ⬝ᵥ X - b.listenMask h c)

def total (b : Roll m K) (s : Score m K) (x : K4) : K4 :=
  b.mom s true x + b.mom s false x

/-- Speeds in cases with hard colors.
The mask contribution (if included) is beneath the error. -/
structure ClearHard (b : Roll m K) (f : ℝ) (s : Score m K) (p : K4 → K4) : Prop where
  listen (c) : (∀ h ∈ s.pegs, b.Away h c) →
    ExactPrice (-hardFee f s) (b.listen s c)
  arc (c) : b.castHard s ⬝ᵥ tangent c = b.listen s c
  cast : Price (-hardFee f s) (b.castHard s)
  frame (x N) : b.Live s true x → b.Frame f x N →
    Price (clarity m f - hardFee f s) (Nᵀ *ᵥ p x - b.castHard s)
  speed (x c X) : b.Live s true x → b.Incoming f x c X → Price 0 c →
    Price (clarity m f - hardFee f s) (p x ⬝ᵥ X - b.listen s c)
  both (x c X) : b.Live s true x → b.Live s false x →
    b.Incoming f x c X → Price 0 c →
    Price (clarity m f - hardFee f s) ((p x + b.mom s false x) ⬝ᵥ X - b.listen s c)

/-- Additive convention, for the same hard speed estimates. -/
structure Decodes (b : Roll m K) (f : ℝ) (s : Score m K) : Prop where
  matchLine (h a) : b.Lit h a →
    b.loop s h ((b.chart h).pos a) = KC.phase (b.music h (s.hard h) a)
  lifts : Lifts (b.additive s)
  width (x) : b.Live s true x → Hol (b.additive s) (disc (f * Spice.ceiling m) x)
  unwrap (x) : b.Live s true x → Wrap (b.additive s) (b.additiveHz s) (scope m f) x
  hol (x) : b.Live s true x → Hol (b.additiveHz s) (disc (scope m f) x)
  liftsHz : LiftsOn (b.additiveHz s) {x | b.Live s true x}
  price (x) : b.Live s true x →
    Price (-(f * hardCap m)) (b.additiveHz s x)
  mute : s.pegs = ∅ → ∀ x, b.additiveHz s x = 0
  hard : s.pegs.Nonempty → ClearHard b f s (b.additiveHz s)

/-- Receipt for through speeds.

* `ClearHard` handles the cases with hard colors.
* Otherwise, through the leading mask color, all other mask terms are
  affordable with the relative gain in `rest`. To convey just that leading
  mask, use `ClearPing` times the harmonic.
-/
structure Radio (b : Roll m K) (f : ℝ) : Prop where
  ping (h) : ClearPing b f h
  unwrap (s) : b.Range f s → ∀ red x, b.Live s red x →
    Wrap (b.tone s red) (b.mom s red) (scope m f) x
  hol (s) : b.Range f s → ∀ red x, b.Live s red x →
    Hol (b.mom s red) (disc (scope m f) x)
  lifts (s) : b.Range f s → ∀ red, LiftsOn (b.mom s red) {x | b.Live s red x}
  masks (s) : b.Range f s → ∀ x, b.Live s false x →
    b.mom s false x = ∑ h ∈ s.masks, s.mask h • b.pingHz h x
  mute (s) : s.pegs = ∅ → ∀ x, b.mom s true x = 0
  hard (s) : b.Range f s → s.pegs.Nonempty → ClearHard b f s (b.mom s true)
  decode (s) : b.Range f s → Decodes b f s
  tailFrame (s) : b.Range f s → s.pegs = ∅ → ∀ x N,
    b.Live s false x → b.Frame f x N →
    Price (f * (100000 * s.anchor.band.gap) - softFee f s.anchor)
      (Nᵀ *ᵥ (b.total s x - s.mask s.anchor • b.pingHz s.anchor x))
  rest (s) : b.Range f s → s.pegs = ∅ → ∀ x c X,
    b.Live s false x → b.Incoming f x c X → Price 0 c →
    Price (f * (100000 * s.anchor.band.gap) - softFee f s.anchor)
      (b.total s x ⬝ᵥ X - s.mask s.anchor * (b.pingHz s.anchor x ⬝ᵥ X))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Head.Roll
