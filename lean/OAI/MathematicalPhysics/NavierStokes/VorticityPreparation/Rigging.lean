module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Needle
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Exhibit
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.FlatCoordinates
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Models
public import OAI.Analysis.IncompressibleFlow.VolumePreserving.Torus
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Frame


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.JointSpatial
open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.IncompressibleFlow.VolumePreserving
open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace VorticityPreparation.LayerGeneration

open Set Metric VortexLayer LocalizedVorticity LocalizedVorticity.Lens VortexWinding
open scoped ContDiff FastVector Real

/-! ## Rigging

Timeline:

* start to release: purification.
* release to g: fast phase including the joint excursion.
* g to f: slow phase. Checkpoint b; s to f is the deep replay.

Bodies:

* Large U. Contains T via bind, and the wings. From release through s:
  deck (controlled chart) for U. From s to f keep decks for T and wings.
* Spectator and pilot have their own decks, through f; from start
  for spectator (including storage during purification), release for pilot.

We use temperatures as in `Flat`. No boundary regularity assumption.
-/

/-- Geometric budget (internal). -/
abbrev TierBudgets.geo (p : TierBudgets) := p.tierBudget 111000

/-- Layout data; see `Rigging.OK` for requirements. -/
structure Rigging where
  n : Needle
  port : Port
  /-- Joint degree is $q ^ 2$. -/
  q : ℝ
  /-- Data depth. -/
  R : ℝ → ℝ
  /-- Depth for wing subchart. -/
  Rw : ℝ → ℝ
  /-- Spectator depth. -/
  W : ℝ → ℝ
  /-- Joint excursion start. -/
  j : ℝ
  /-- Joint excursion end. -/
  j' : ℝ
  /-- Switch from fast to slow frame. -/
  g : ℝ
  /-- Early-to-late checkpoint. -/
  b : ℝ
  /-- Purification motion. -/
  pur : Motion
  /-- Motion from release to s. -/
  sail : Motion
  /-- Global periodized motion. -/
  globe : Motion
  /-- Exterior price clock. -/
  Θ : ℝ → ℝ
  /-- Larger body chart. -/
  row : ℝ → R3 → R3
  /-- Flat-label transport between bodies. -/
  bind : R3 → R3
  /-- Larger body at the purifier exit, in port (cell lengths). -/
  wind : R3 → R3
  /-- Wings: restriction to where this model temperature is positive. -/
  wingWarm : R3 → ℝ
  specBase : Flat
  pilotBase : Flat
  specF : ℝ → R3 → R3
  pilotF : ℝ → R3 → R3
  /-- Marked turn spacing, U label longitude. -/
  span : ℝ

namespace Rigging
variable (d : Rigging)

abbrev p := d.n.p
abbrev L := d.n.L
abbrev s := d.n.s
abbrev f := d.n.f
abbrev h := d.port.h
abbrev Sc := d.port.Sc

/-- Fast frequency in data label longitude. -/
def Q := d.q * d.Sc ^ 2

attribute [trop_rule] Q.eq_1

def joint := Icc d.j d.j'

def pre := d.pur.trans d.sail

def tot := d.pre.trans d.n.M

def H (t : ℝ) := periodize d.L (d.tot.velocity t)

def wingBase := { d.n.U with warm := d.wingWarm }

/-- Chart over the larger body. -/
def U := d.n.U.chart d.R d.row

/-- Chart over the inserted body, same reference motion. -/
def T := d.n.T.chart d.R (fun t x => d.row t (d.bind x))

/-- Chart restricted to wings. -/
def wing := d.wingBase.chart d.Rw d.row

def spec := d.specBase.chart d.W d.specF

def pilot := d.pilotBase.chart (fun _ => 1) d.pilotF

def plan : Plan := ⟨d.L, d.H, d.g, d.s, d.f, d.T, d.n.T.core,
  d.n.T.room false, d.n.T.room true⟩

def Rt := d.W release

/-- Timing constraints; see also `Plan.OK`. -/
structure Timing : Prop where
  timeline : release ≤ d.j ∧ d.j ≤ d.j' ∧ d.j' ≤ d.g ∧ d.g ≤ d.b ∧ d.b ≤ d.s
  fast : d.p.geo⁻¹ ≤ d.g - release
  early : d.p.geo⁻¹ ≤ d.b - d.g
  late : d.p.geo⁻¹ ≤ d.s - d.b
  q : Within d.p.geo d.q d.p.q₀
  release_depth : Within d.p.geo (d.R release) d.h⁻¹
  fast_depth (t : ℝ) (ht : t ∈ Icc release d.g) :
    d.p.Rg ≤ d.p.geo * d.R t ∧ d.R t ≤ d.p.geo * d.Sc
  b_depth : Within d.p.geo (d.R d.b) d.p.Rb
  s_depth : d.R d.s = d.n.U.r
  wing_R (t : ℝ) (ht : t ≤ d.s) : d.Rw t = d.R t
  wing_park (t : ℝ) (ht : d.s ≤ t) : d.Rw t = d.n.U.r
  storage (t : ℝ) (ht : t ≤ release) : d.W t = d.Rt
  tune_storage : Within d.p.geo d.Rt d.p.Rt₀
  cap_storage (t : ℝ) : d.W t ≤ d.Rt
  spec_mono : AntitoneOn d.W (Iic d.j)
  joint_depth (t : ℝ) (ht : t ∈ d.joint) :
    d.W t ≤ d.q ∧ Within d.p.geo (d.R t) (d.Sc / d.q * d.W t)
  /-- There is room in the spectator weight to pay twice the total
  logarithmic variation in depth. In particular, the joint excursion
  doesn't spend too much of this budget. -/
  gain : ∃ w : ℝ → ℝ, ContDiff ℝ 1 w ∧
    ∀ t, 1 ≤ w t ∧
      w t ≤ d.p.E ^ (1000 : ℝ) * (d.Rt / d.W t) ^ 2 ∧
      w t * 2 * |deriv d.W t / d.W t| ≤ deriv w t
  spec_park (t : ℝ) (ht : d.j' ≤ t) : d.W t = 1

/-! ### Placement estimates

The globe is a global ambient motion (torus lift) carrying each active
chart. Even intervals with spectacular distortion have a coarse price
bound with a ratio of a single monotone price clock, also away from these
charts. This is useful on the exterior.

The finer estimates in a chart include frame and metric prices and
an across-strands estimate on the normalized frame L. The flat mask
is controlled in boxes at depth r, starting at the native depth.
-/

/-- Coarse control globally between stages. -/
def change (u v : ℝ) :=
  (d.globe.symm.freeze u).trans (d.globe.freeze v)

structure Coarse : Prop where
  per : d.globe.Per d.L
  velocity : d.globe.velocity = d.H
  theta_cont : ContinuousOn d.Θ (Icc release d.f)
  theta_mono : MonotoneOn d.Θ (Icc release d.f)
  theta_range (t : ℝ) (ht : t ∈ Icc release d.f) :
    d.Θ t ∈ Icc 1 (d.p.tierBudget 251000)
  theta_late : d.Θ d.f / d.Θ d.s ≤ d.p.tierBudget 221000
  change (u v : ℝ) (hu : release ≤ u) (huv : u ≤ v) (hv : v ≤ d.f) :
    (d.change u v).Bound (d.p.geo * (d.Θ v / d.Θ u) ^ (0.01 : ℝ))

/-- Chart for an active or parked body. -/
structure Deck (B : Flat) (c : Chart) (I : Set ℝ) : Prop where
  dom : c.dom = B.dom
  period : c.per = B.per
  size : Within d.p.geo B.d 1
  one : 1 ≤ B.r
  depth (t : ℝ) (ht : t ∈ I) : B.r ≤ c.R t
  clock : Clocked c.R d.p.geo I
  chart : ChartBound c I d.p.geo
  fits : ChartFits c I d.L
  near (t : ℝ) (ht : t ∈ I) (x : R3) (hx : x ∈ c.dom) : ‖c.F t x‖ ≤ d.p.seat
  transport (u v : ℝ) (hu : u ∈ I) (hv : v ∈ I) (x : R3) (hx : x ∈ c.dom) :
    c.F v x = d.globe v (d.globe.symm u (c.F u x))
  across (t : ℝ) (ht : t ∈ I) (x : R3) (hx : x ∈ c.dom) (y : R3) (hy : y ∈ c.dom) :
    ‖c.L t x - c.L t y‖ ≤ d.p.geo * dist (c.F t x) (c.F t y)
  hot_range (x : R3) : B.hot x ∈ Icc (0 : ℝ) 1
  hot_per : ZPer c.per B.hot
  interior : c.Interior (tsupport B.hot)
  hot_jet (k) (r : ℝ) (hr : B.r ≤ r) (x y : R3) :
    JetBoundAt k 2 (d.p.geo⁻¹ * (B.r / r)) (fun z => B.hot (x + Layout.axis r z)) y d.p.geo

namespace Deck
variable {d} {B : Flat} {c : Chart} {I} (h : d.Deck B c I)
include h

theorem hot (x : R3) (hx : 0 < B.hot x) : x ∈ c.dom :=
  h.interior.subset (subset_tsupport _ hx.ne')

theorem axes_jet (k) (t : ℝ) (ht : t ∈ I) (x : R3) :
    JetBoundAt k 2 (d.p.geo⁻¹ * (B.r / c.R t))
      (fun y => B.hot (x + c.ax t y)) 0 d.p.geo := by
  rw [Layout.ax_eq]
  exact h.hot_jet k _ (h.depth _ ht) _ _

end Deck

/-! ### Separation -/

/-- Lower bound on physical distance of regions. -/
def Gap (c d : Chart) (t r : ℝ) : Prop :=
  ∀ x ∈ c.dom, ∀ y ∈ d.dom, r ≤ dist (c.F t x) (d.F t y)

structure Safe : Prop where
  -- During Fast
  spectator (t : ℝ) (ht : t ∈ Icc release d.g) :
    Gap d.U d.spec t (d.p.geo * d.q)⁻¹
  away (t : ℝ) (ht : t ∈ Icc release d.g) (off : t ∉ d.joint) :
    Gap d.U d.spec t d.p.geo⁻¹
  pilot (t : ℝ) (ht : t ∈ Icc release d.g) :
    Gap d.U d.pilot t d.p.geo⁻¹ ∧ Gap d.spec d.pilot t d.p.geo⁻¹
  -- Pilot storage
  parked :
    closedBall d.p.pilot (d.p.tierBudget 32000) ⊆ d.pilot.F release '' {x | d.pilotBase.hot x = 1}
  -- no quantitative gap needed after Fast; use same globe
  wing (x : R3) (hx : x ∈ d.T.dom) : d.bind x ∉ d.wing.dom

/-! ### Two label windings

`bind` is the T chart insertion into U. `wind` places U in the port at
release, in cell lengths. Triangular structure on the labels themselves
(no further rescaling) with horizontal diagonal 1.
-/

/-- Map between flat lifts. -/
structure Maps (B : Flat) (Φ : R3 → R3) (v : ℝ) : Prop
    extends Triangular Φ B.dom 1 v where
  periodic : ZPer B.per (hor ∘ Φ)

/-- $±$ horizontal displacement into wing (model coordinates). -/
def stepOut (b : Bool) : R3 := !₂[if b then 0.65 else -0.65, 0, 0]

structure Insertion : Prop where
  roomsT (b : Bool) (x : R3) (hx : x ∈ d.n.T.room b) : d.n.T.hot x = 1
  roomsU (b : Bool) (x : R3) (hx : x ∈ d.n.U.room b) : d.n.U.hot x = 1
  peri : ∃ k : ℕ, d.n.T.per = k * d.n.U.per
  maps : Maps d.n.T d.bind 1
  coarse (k) (x : R3) :
    JetBoundAt k 2 (d.p.tierBudget 220500)⁻¹ (hor ∘ d.bind) x (d.p.tierBudget 220500)
  fine (k) (x : R3) (hx : x ∈ d.n.T.dom) :
    jetSeminorm k 2 d.p.geo⁻¹
      (fun y => hor (d.bind (x + zoom 1 ((d.p.Rs) ^ 3)⁻¹ y))) 0 ≤ d.p.geo
  bind (x : R3) (hx : x ∈ d.T.dom) : d.n.U.hot (d.bind x) = 1
  room (b : Bool) (x : R3) (hx : x ∈ d.n.T.room b) :
    d.n.U.model (d.bind x) - Twin.location b ∈ ctube 0.313 0.313
  wing (x : R3) (hx : x ∈ d.wing.dom) : d.n.U.hot x = 1
  wing_room (b : Bool) (x : R3)
    (hx : d.n.U.model x - (Twin.location b + stepOut b) ∈ ctube 0.313 0.313) :
    d.wingBase.hot x = 1

/-- Flat longitude period for one turn through the port. -/
def turn := d.port.period / d.Sc ^ 2

structure Exit : Prop where
  maps : Maps d.n.U d.wind (d.Sc ^ 2)
  horizontal (x : R3) (hx : x ∈ d.U.dom) :
    d.h • d.wind x ∈ ctube (5 * d.port.e) (5 * d.port.e)
  room (b : Bool) (x : R3) (hx : x ∈ d.n.U.room b) :
    |d.h * d.wind x 0 - Twin.location b 0 * d.port.e| ≤ 0.4 * d.port.e
  jet (k) (x : R3) (hx : x ∈ d.U.dom) :
    jetSeminorm k 2 d.p.geo⁻¹
      (fun y => d.wind (x + vertScale (d.Sc ^ 2)⁻¹ y)) 0 ≤ d.p.geo
  place (x : R3) (hx : x ∈ d.U.dom) :
    d.U.F release x = d.port.cell (d.wind x)
  turn : d.turn ≤ d.span
  per_step : ∃ k : ℕ, d.span = k * d.turn
  peri : ∃ k : ℕ, d.n.U.per = k * d.span
  frequency : d.span ≤ d.p.tierBudget 171000 * d.h ^ 2
  /-- Near marked turns: small positive-order jet in longitude. -/
  marked (k) (b : Bool) (x : R3) (hx : x ∈ d.n.U.room b)
      (j : ℤ) (close : |x 2 - j * d.span| ≤ d.h ^ 2 / d.p.tierBudget 31000) :
    jetSeminorm k 2 (d.Sc ^ 2)⁻¹ (fun z : ℝ => hor (d.wind (x + z • ez))) 0 ≤ d.p.P⁻¹

/-! ### Certificate -/

/-- Layout certificate. Dynamics consumes other conditions as well,
including tall-order budgets and analytic estimates on the spectator wave. -/
structure OK : Prop where
  needle : d.n.OK
  lengthShort : d.L ≤ d.p.tierBudget 110000
  aperture : Aperture d.p d.n.booth
  purification : Purification d.p d.n.booth d.pur
  sail : d.n.Event release d.s d.sail
  plan : d.plan.OK d.p
  relates : d.n.Relates d.pre d.plan
  port : d.port.OK d.p
  timing : d.Timing
  coarse : d.Coarse
  chartT : d.Deck d.n.T d.T (Icc release d.f)
  chartU : d.Deck d.n.U d.U (Icc release d.s)
  chartWing : d.Deck d.wingBase d.wing (Icc release d.f)
  chartPilot : d.Deck d.pilotBase d.pilot (Icc release d.f)
  chartSpec : d.Deck d.specBase d.spec (Icc start d.f)
  spec_base : d.specBase.r = 1
  safe : d.Safe
  depot (x : R3) (hx : x ∈ d.spec.dom) :
    dist (d.spec.F start x) (d.p.storage • unitVec 0) ≤ d.p.tierBudget 34000
  stored (t : ℝ) (ht : t ∈ Icc start release) (x : R3) (hx : x ∈ d.spec.dom) :
    |‖d.spec.F t x‖ - d.p.storage| ≤ d.p.tierBudget 36000
  insertion : d.Insertion
  exit : d.Exit

theorem OK.length {d : Rigging} (h : d.OK) : d.L ≤ d.p.tierBudget 280000 :=
  h.lengthShort.trans (by payfund [])

/-! ### Masks and frames on a rigging -/

/-- Transported mask on the physical torus. For a deck on its working
times, use this with the corresponding body and chart. -/
def fire (b : Flat) (c : Chart) (t : ℝ) : R3 → ℝ :=
  c.push d.L t b.hot

def ufire := d.fire d.n.U d.U
def tfire := d.fire d.n.T d.T
def wfire := d.fire d.wingBase d.wing
def sfire := d.fire d.specBase d.spec
def pfire := d.fire d.pilotBase d.pilot

/-! Labels where we use the graph. -/

def litU := {x | 0.1 ≤ d.n.U.hot x}
def litT := {x | 0.1 ≤ d.n.T.hot x}

/-! Data frames (on U and T); use Fast mode until clock `g`, Graph mode from `g`. -/

def frame (c : Chart) (fast : Bool) : Frame where
  toChart := c
  V := d.p.V
  fast := fast
  q0 := d.Q⁻¹
  m0 := d.p.a / d.Sc ^ 2
  γ t := -(deriv d.R t) / d.R t

def fastU := d.frame d.U true
def fastT := d.frame d.T true
def slowU := d.frame d.U false
def slowT := d.frame d.T false

end Rigging

namespace Area

/-- The data stores belong to the large body, with room for enlargement.
Here `K` is the enable set in Cartesian cell lengths. -/
def Dock (d : Rigging) (K : Set R3) : Prop :=
  ∀ x ∈ K, ∀ y, ‖y - x‖ ≤ 1 →
    d.h • y ∈ d.U.F release '' {z | 0.995 ≤ d.n.U.hot z}

end Area

/-! ## Common-turn geometry for generating signed area

At the hold, a single chart covers both strands. It contains a wave box.
In **resonant** coordinates (the units for doing the profile calculation)
the metric is nearly Euclidean up to constant scale, with the data running
through a small core at positive longitudinal speed.
-/

/-- Common chart and units. See `Resonance.OK`. -/
structure Resonance where
  left : ℝ
  right : ℝ
  /-- Hold chart at spectator label units, time 0. -/
  c : Chart
  /-- Spectator labels→resonant coordinates. -/
  a₀ : ℝ
  a₁ : ℝ
  a₂ : ℝ
  /-- Physical scale of resonant units. -/
  τ : ℝ
  /-- U labels→resonant coordinates. -/
  wire : R3 → R3
  b₀ : ℝ
  b₁ : ℝ
  /-- Longitude speed relative to fast units. -/
  speed : ℝ
  /-- Normalized slope. -/
  g : R3 → R2

namespace Resonance
variable (w : Resonance) (d : Rigging)

/-- Box width, resonant units. -/
abbrev N := d.p.tierBudget 9000

def read := diag w.a₀ w.a₁ w.a₂

def label := diag w.a₀⁻¹ w.a₁⁻¹ w.a₂⁻¹

def hold := Icc w.left w.right

def dom := {x | w.label x ∈ w.c.dom}

def F (x) := w.c.F 0 (w.label x)

def J (x : R3) := w.τ⁻¹ • fderiv ℝ w.F x

structure Times : Prop where
  left : w.left - d.j ∈ Icc 0 (d.p.tierBudget 98900)⁻¹
  duration : w.right - w.left = 0.01
  right : d.j' - w.right ∈ Icc 0 (d.p.tierBudget 98900)⁻¹
  u : ChartBound d.U d.joint (d.p.tierBudget 98200)
  spec : ChartBound d.spec d.joint (d.p.tierBudget 98200)
  depth : ∀ t ∈ d.joint, d.R t ≤ d.p.tierBudget 98200 * d.Sc
  gap : ∀ t ∈ d.joint, Rigging.Gap d.U d.spec t (d.p.tierBudget 98200 * d.q)⁻¹

structure Units : Prop where
  a₀ : Within (d.p.tierBudget 98200) w.a₀ 1
  a₁ : Within (d.p.tierBudget 98200) w.a₁ 1
  a₂ : Within (d.p.tierBudget 98200) w.a₂ (d.q ^ 3)
  tunes : ∃ k : ℕ, w.a₂ * w.c.per = 2 * π * k
  scale : Within (d.p.tierBudget 98200) w.τ d.q⁻¹
  b₀ : Within (d.p.tierBudget 98200) w.b₀ (d.q / d.Sc)
  b₁ : Within (d.p.tierBudget 98200) w.b₁ (d.q / d.Sc)
  speed : Within (d.p.tierBudget 98200) w.speed 1

structure Placement : Prop where
  fits : ChartFits w.c univ d.L
  same_period : w.c.per = d.spec.per
  box (x : R3) : |x 0| ≤ N d → |x 1| ≤ N d → x ∈ w.dom
  wave (x : R3) : x 0 ∈ Icc 1 2 → |x 1| ≤ N d → d.specBase.hot (w.label x) = 1
  spec : d.spec.dom ⊆ w.c.dom
  same (t : ℝ) (ht : t ∈ w.hold) : EqOn (d.spec.F t) (w.c.F 0) d.spec.dom

structure Frame (p : TierBudgets) : Prop where
  det : ∀ x ∈ w.dom, (w.J x).det = 1
  jet : ∀ x ∈ w.dom, JetBoundAt 2 2 1 w.J x (p.tierBudget 100)
  inv : ∀ x ∈ w.dom, JetBoundAt 2 2 1 (fun y => (w.J y).inverse) x (p.tierBudget 100)
  close : ∀ x ∈ w.dom,
    JetBoundAt 2 2 1 (fun y => w.J y - transp (w.J y).inverse) x (p.tierBudget 9000)⁻¹

structure Wire : Prop where
  smooth : ContDiff ℝ ∞ w.wire
  core (x : R3) (hx : x ∈ d.U.dom) :
    |w.wire x 0| ≤ 0.01 ∧ |w.wire x 1| ≤ 0.01
  place (t : ℝ) (ht : t ∈ w.hold) : EqOn (d.U.F t) (w.F ∘ w.wire) d.U.dom
  jac (x : R3) (hx : x ∈ d.U.dom) (v : R3) :
    fderiv ℝ w.wire x v = !₂[w.b₀ * v 0, w.b₁ * v 1, (0 : ℝ)] +
      (w.speed * d.Q * v 2) • put (w.g x) 1
  slope (x : R3) (hx : x ∈ d.U.dom) :
    JetBoundAt 1 2 1 (fun s : ℝ => w.g (x + (s / (w.speed * d.Q)) • ez)) 0 (N d)⁻¹

structure OK : Prop where
  times : w.Times d
  units : w.Units d
  placement : w.Placement d
  frame : w.Frame d.p
  wire : w.Wire d

end Resonance

/-!
## Nominal spectator wave

Interface for the model passive wave. This includes a signed effect:
in data coordinates, the end horizontal displacement and its
longitude derivative (fast units) span positive area throughout
the data body. No claim about perturbed velocity here.
-/

open _root_.MeasureTheory

/-- Nominal spectator wave. See `Ripple.OK`. -/
structure Ripple where
  /-- Physical impulse. -/
  m : ℝ → R3 → R3
  /-- Spectator packet sites. -/
  enabled : Set R3
  /-- Site strengths. -/
  sample : R3 → R3

namespace Ripple
variable (r : Ripple) (d : Rigging)

/-- Physical velocity induced by the nominal wave. -/
def u (t : ℝ) := biotSavart d.L (curl (r.m t))

/-- Horizontal part of velocity in data strand coordinates. -/
def v (t : ℝ) (x : R3) :=
  hor (d.U.ax t ((d.U.L t x).inverse (r.u d t (d.U.F t x))))

def vp (t : ℝ) (x : R3) :=
  d.Q⁻¹ • partialDeriv 2 (r.v d t) x

/-- Displacement primitive in the data chart (linearized prescription). -/
def B (t : ℝ) (x : R3) :=
  ∫ s in release..t, r.v d s x

/-- Companion primitive (integrate the longitude derivative in fast units). -/
def Bp (t : ℝ) (x : R3) :=
  ∫ s in release..t, r.vp d s x

def area (x : R3) :=
  (r.B d d.g x 0 * r.Bp d d.g x 1 - r.B d d.g x 1 * r.Bp d d.g x 0) / 2

structure Ideal : Prop where
  reg : CxPer ∞ d.L r.m (Icc start d.g)
  passive : Impulses 0 d.H 0 r.m (Icc start d.g)
  inside (t : ℝ) (ht : t ∈ Icc start d.g) (x : R3) (hx : r.m t x ≠ 0) :
    d.spec.push d.L t d.specBase.hot x = 1
  moment (t : ℝ) (ht : t ∈ Icc start d.g)
      (J : R3 → R3) (hJ : SpatiallyPeriodic 1 d.L J)
      (h : ∀ x, max ‖J x‖ ‖fderiv ℝ J x‖ ≤ 1) :
    |∫ x in perBox d.L, dot (r.m t x) (J x)| ≤ d.p.V⁻¹ * d.p.E ^ (-30 : ℝ)
  u_reg : CxPer ∞ d.L (r.u d) (Icc start d.g)
  far (t : ℝ) (ht : t ∈ Icc start d.g) (y : R3) (hy : ‖y‖ ≤ d.L / 3)
      (off : ∀ x ∈ d.spec.dom, (d.p.tierBudget 112000 * d.q)⁻¹ ≤ dist y (d.spec.F t x)) :
    ‖r.u d t y‖ ≤ d.p.V⁻¹ * d.p.T ^ (-0.18 : ℝ) ∧
      ‖fderiv ℝ (r.u d t) y‖ ≤ d.p.V⁻¹ * d.p.T ^ (-0.18 : ℝ) * d.q

def siteCube (d : Rigging) (x : R3) :=
  cube x (d.p.pitch .spectator)

/-- Quality of spectator impulses at the start; only the cell average
needs to be known accurately. -/
structure Reads (m : R3 → R3) : Prop where
  continuous : Continuous m
  size (x : R3) (hx : x ∈ r.enabled) (y : R3) (hy : y ∈ siteCube d x) :
    ‖m y‖ ≤ d.p.Ts ^ 130 * d.p.strength .spectator
  mean (x : R3) (hx : x ∈ r.enabled) :
    ‖(d.p.strength .spectator * d.p.pitch .spectator ^ 3)⁻¹ •
      (∫ y in siteCube d x, m y) - r.sample x‖ ≤ d.p.Ts ^ (-0.003 : ℝ)
  quiet (y : R3) (hy : y ∈ perBox d.L)
      (off : ∀ x ∈ r.enabled, y ∉ siteCube d x) :
    ‖m y‖ ≤ (d.p.bond 19000)⁻¹

structure Samples : Prop where
  sub : r.enabled ⊆ d.p.sites .spectator
  hot (x : R3) (hx : x ∈ r.enabled) (y : R3) (hy : y ∈ siteCube d x) :
    0.9999 ≤ d.spec.push d.L start d.specBase.hot y
  bound (x : R3) (hx : x ∈ r.enabled) : ‖r.sample x‖ ≤ d.p.Rf
  read (m : R3 → R3) (hm : r.Reads d m)
      (J : R3 → R3) (hJ : ContDiff ℝ 1 J)
      (small : ∀ x, ‖J x‖ ≤ 1)
      (grad : ∀ x, ‖fderiv ℝ J x‖ ≤ d.p.V ^ (0.46 : ℝ)) :
    |∫ x in perBox d.L, dot (m x - r.m start x) (J x)| ≤
      d.p.strength .spectator * d.p.Ts ^ (-0.002 : ℝ)

structure Weaves (v : ℝ → R3 → R2) : Prop where
  reg : SpatialContDiffOn ∞ v (Icc release d.g ×ˢ d.U.dom)
  size (t : ℝ) (ht : t ∈ Icc release d.g) (x : R3) (hx : x ∈ d.U.dom) :
    ‖v t x‖ ≤ d.p.tierBudget 113000 * d.p.r
  vertical (t : ℝ) (ht : t ∈ Icc release d.g) (x : R3) (hx : x ∈ d.U.dom) :
    ‖d.Q⁻¹ • partialDeriv 2 (v t) x‖ ≤ d.p.tierBudget 113000 * d.p.r
  horiz (t : ℝ) (ht : t ∈ Icc release d.g) (x : R3) (hx : x ∈ d.U.dom)
      (h : R3) (hz : h 2 = 0) :
    ‖fderiv ℝ (v t) x h‖ ≤ d.p.V ^ (-0.5 : ℝ) * ‖h‖

structure GoodArea : Prop where
  v : Weaves d (r.v d)
  vp : Weaves d (r.vp d)
  area (x : R3) (hx : x ∈ d.U.dom) :
    d.p.r ^ 2 / d.p.tierBudget 113000 ≤ r.area d x

structure OK : Prop where
  ideal : r.Ideal d
  samples : r.Samples d
  good : r.GoodArea d

end Ripple

end VorticityPreparation.LayerGeneration

/-! ## Triangular map calculus -/

namespace VorticityPreparation.VortexWinding

open Set VortexLayer LayerGeneration
open scoped ContDiff FastVector

namespace Triangular

theorem diagonal (a b : ℝ) (s) : Triangular (zoom a b) s a b where
  smooth := (zoom a b).contDiff
  third := third_zoom a b
  horizontal _ _ _ hv := by
    rw [ContinuousLinearMap.fderiv, zoom_apply]
    apply coord_ext <;> simp [hv]

variable {f : R3 → R3} {a b : ℝ} {s : Set R3} (h : Triangular f s a b)
include h

theorem ez_vert (x : R3) : fderiv ℝ f x ez 2 = b := by
  let L : R3 →L[ℝ] ℝ := EuclideanSpace.proj 2
  have e := L.hasFDerivAt.comp x (h.diff x).hasFDerivAt
  rw [show L ∘ f = ⇑(b • L) from funext h.third] at e
  have z : fderiv ℝ f x ez 2 = b * ez 2 :=
    DFunLike.congr_fun (e.unique (b • L).hasFDerivAt) ez
  simpa using z

theorem jac_put (x) (hx : x ∈ s) (X z) :
    fderiv ℝ f x (put X z) = a • put X 0 + z • fderiv ℝ f x ez := by
  rw [show put X z = _ by simpa only [zero_add] using put_add_right X 0 z,
    map_add, h.horizontal _ hx _ (put_2 _ _), map_smul]

end Triangular
end VorticityPreparation.VortexWinding

end

end OAI.MathematicalPhysics.NavierStokes
