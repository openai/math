module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Echo.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DSL.Rule

/-!
# Sliding the gap

An effective edge along a warped ruling uses the slope coordinate.
For an anisotropic cost argument it can be much more convenient to integrate
in a *physical* gap variable, e.g. angular.

Here is an interface for making that change of variables and earning local
pose widths in the process (cf. ADS dann, renewal at the lower edge of
the arc). The geometric input is a glide with

* fixed riding interval covering at least the active portion of the ruling,
* slope and second signature moving with controlled wages,
* the relevant actuator lighting and guarding functions.

We only need to present such a glide locally, for the pose test of interest.
For instance, on a pose seeing a single sector of short chords, we can work
in one lift of it, regardless of how sectors are marked off or longitude
cuts are handled.

The contract is `SlideTheory`. It will get us a `Ping`. Analyticity of the
resulting weight includes in the gap variable (at a relative rate). We don't
ask for size bounds.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Echo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc
open ChirpPair (Side)
open DSL (Ruling Palette)

variable [Zoom] {B : Type}

/-- We only need quite basic facts about a ruling. -/
structure Made (r : Ruling) : Prop where
  chart : r.chart.Legal
  warp : r.warp.Legal r.chart
  pos : Lifts r.chart.pos
  light : Lifts r.chart.light
  aff : Lifts r.warp.aff
  g : Lifts r.warp.g
  guard (side) : Lifts (r.warp.limit side)
  move_pos {u} : 0 < r.chart.light u → ∀ (m : DSL.Move) (f),
    m.op r f (r.chart.pos u) = DSL.flare m.root (r.chart.light u) * m.onChart r f u

/-- The operator. -/
abbrev rideOp (r : B → Ruling) (m : DSL.Move) : Move B :=
  fun b => m.op (r b)

/-- Local sector data, ride with gap h from observation a.
`zone` is the interval [lo,hi].
`sig` consists of slope coordinate then second signature.
`orient` gives a sign for orientation of increasing gap relative to slope.
`guard` is for one movement side.
-/
structure Slide where
  kid : K4 → K → K4
  lo : K
  hi : K
  orient : Side
  sig : K4 → K → K × K
  light : K4 → K → K
  guard : K4 → K → K

namespace Slide

def zone (d : Slide) : Set K := Set.Icc d.lo d.hi

def slope (d : Slide) (a : K4) (h : K) : K := (d.sig a h).1

def jac (d : Slide) (a : K4) (h : K) : K := difZ (d.slope a) h 1

/-- Both lights on; sign and guard right. -/
structure Active (d : Slide) (side : Side) (a : K4) (h : K) : Prop where
  zone : h ∈ d.zone
  root : 0 < d.light a 0
  endpt : 0 < d.light a h
  sign : 0 < side.sign * d.orient.sign * h
  guard : 0 < d.guard a h

/-- Identify the formulas along a trajectory. `ℓ` here is just a launch
label. Positive light outside the depicted slope interval is forbidden.
Position only matters when the light is on. -/
structure Anchor (d : Slide) (chart : K4 → K4) (side : Side) (r : Ruling)
    (a : K4) (ℓ : DSL.Launch K) : Prop where
  obs : r.chart.pos (r.warp.unbend (ℓ, d.slope a 0)) = chart a
  light {h} : h ∈ d.zone →
    r.chart.light (r.warp.unbend (ℓ, d.slope a h)) = d.light a h
  outside {y} : 0 < r.chart.light (r.warp.unbend (ℓ, y)) →
    y ∈ Set.uIcc (d.slope a d.lo) (d.slope a d.hi)
  pos {h} : h ∈ d.zone → 0 < d.light a h →
    r.chart.pos (r.warp.unbend (ℓ, d.slope a h)) = chart (d.kid a h)
  g {h} : h ∈ d.zone → 0 < d.light a h → r.warp.g (ℓ, d.slope a h) = (d.sig a h).2
  guard {h} : h ∈ d.zone → 0 < d.light a h →
    r.warp.limit side (ℓ, d.slope a h) = d.guard a h

/-- Expanded tube (room for signature gap variations).
Here b is a price: allowed kernel bandwidth. -/
def room (p : Stool) (b : ℝ) : Set K4 := (p.dress (p.r - b) (p.s - b)).rows

/-- Slide signature rates. `L` is a length price, so slope
derivative should be inverse length. -/
structure Ruled (d : Slide) (p : Stool) (b L ζ : ℝ) : Prop where
  zero : 0 ∈ d.zone
  lifts : LiftsOn (Function.uncurry d.sig) (room p b ×ˢ d.zone)
  jac_lifts : LiftsOn (Function.uncurry d.jac) (p.rows ×ˢ d.zone)
  hol {h} : h ∈ d.zone →
    Hol (Function.uncurry d.sig) (room p b ×ˢ disc (L+ζ) h)
  rate {a h} : a ∈ room p b → h ∈ d.zone → Price (-L) (difZ (d.sig a) h 1)
  exact {a h} : a ∈ p.rows → h ∈ d.zone → ExactPrice (-L) (d.jac a h)
  positive {a h} : a ∈ p.rows → h ∈ d.zone → 0 < d.orient.sign * d.jac a h
  axial {a a'} : a ∈ p.rows → a 2 = a' 2 → a 3 = a' 3 → d.sig a = d.sig a'

/-- Geometry and widths on the pose tube for a fixed movement side.
At positive pad (root light), supply a match on a whole interval.
`leg` is any criterion that we can guarantee when active. -/
structure Good (d : Slide) (chart : K4 → K4) (r : B → Ruling) (p : Stool)
    (side : Side) (b L ζ : ℝ) (leg : K4 → K4 → Prop) : Prop where
  ruled : d.Ruled p b L ζ
  light_lifts : LiftsOn (Function.uncurry d.light) (p.rows ×ˢ d.zone)
  guard_lifts : LiftsOn (Function.uncurry d.guard) (p.rows ×ˢ d.zone)
  kid_lifts : LiftsOn (Function.uncurry d.kid) (p.rows ×ˢ Set.univ)
  pos_lifts : LiftsOn (chart ∘ Function.uncurry d.kid) (p.rows ×ˢ Set.univ)
  markers_eq {a a' h} : a ∈ p.rows → a 2 = a' 2 → a 3 = a' 3 → h ∈ d.zone →
    d.light a h = d.light a' h ∧ d.guard a h = d.guard a' h
  kid_eq {a a'} : a ∈ p.rows → a 2 = a' 2 → a 3 = a' 3 →
    ∀ h, d.kid a h - a = d.kid a' h - a'
  light {a h} : a ∈ p.rows → h ∈ d.zone → d.light a h ∈ Set.Icc 0 1
  guard {a h} : a ∈ p.rows → h ∈ d.zone → d.guard a h ∈ Set.Icc 0 1
  pad (i) {a} : a ∈ p.rows → (r i).chart.pad (chart a) = d.light a 0
  anchor (i) {a} : a ∈ p.rows → 0 < d.light a 0 → ∃ ℓ, d.Anchor chart side (r i) a ℓ
  price {a h} : a ∈ p.rows → d.Active side a h → Price L h
  legal {a h} : a ∈ p.rows → d.Active side a h → leg a (d.kid a h)
  root_hol : Hol (fun a => d.light a 0) p.rows
  hol {a h H} : a ∈ p.rows → d.Active side a h → ExactPrice H h →
    disc (H+ζ) h ⊆ d.zone ∧
    Hol (Function.uncurry d.light) (p.rows ×ˢ disc (H+ζ) h) ∧
    Hol (Function.uncurry d.guard) (p.rows ×ˢ disc (H+ζ) h) ∧
    Hol (Function.uncurry d.kid) (p.rows ×ˢ disc (H+ζ) h)

end Slide

open Classical in
/-- Price of gaps carrying weight. If the scale is too large,
we should just get zero, and can keep the price L. -/
def gapCost (L : ℝ) (m : DSL.Move) : ℝ :=
  max L (if h : ∃ t, ExactPrice t m.scale then L + h.choose else L)

theorem le_gapCost (L : ℝ) (m : DSL.Move) : L ≤ gapCost L m :=
  le_max_left ..

/-- Sliding result, to feed further geometry of pings. -/
structure Slide.Yield (d : Slide) (chart : K4 → K4) (r : B → Ruling) (p : Stool)
    (m : DSL.Move) (L ζ : ℝ) (leg : K4 → K4 → Prop) (f : Ping) : Prop where
  spec : f.Spec chart p ζ (gapCost L m) leg (rideOp r m)
  child : f.child = d.kid
  active {a h} : a ∈ p.rows → f.weight a h ≠ 0 → d.Active m.side a h

class SlideTheory : Prop where
  palette : ∀ [Zoom] {β ρ : Type} [Finite ρ] {p : Palette β ρ} {w η c},
    p.Quality w η c → ∀ i v, Made (p.rule i v)
  yield : ∀ [Zoom] {B : Type} {d : Slide} {chart : K4 → K4} {r : B → Ruling}
    {p : Stool} {m : DSL.Move} {b L ζ : ℝ} {leg},
    d.Good chart r p m.side b L ζ leg → (∀ i, Made (r i)) → m.Legal b → 0 ≤ b → b ≤ ζ →
    ∃ f, d.Yield chart r p m L ζ leg f
  dark : ∀ [Zoom] (r : Ruling) (m : DSL.Move) {x},
    r.chart.pad x ≤ 0 → ∀ f, m.op r f x = 0

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Echo
