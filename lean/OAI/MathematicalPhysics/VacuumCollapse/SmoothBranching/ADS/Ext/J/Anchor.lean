module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Stage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Spine.Flown
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Spot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Spot.Spot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.Zoom

/-!
# The two stationary germs in the junction anchor

ADS "Stationary data and the neutral equations" (statement needed
for torus feedback). This file isolates the interface **before**
using the anchor in the modulated solve.

The two metrics are both vacuum germs. The cold one is the quiet
background (input); the hot one the active germ (output). Their
difference is the jump. The neutral wave configuration is organized
in three steps:

* `solo`: Solo waves;
* `reserve`: insertion also of Reserve;
* `tanner`: insertion also of Tanner. Now the anchor is ready for use.

`Good` will tag the pairs for which we have prepared the neutral
configuration through the specified step. The laws allow advancing
through the steps, **and** responding to stationary updates of the cold
metric at any step, for use in feedback:
* On insertion we control the change of the jump.
* On update we have a gain in the Lipschitz bound for the jump, up
  to a price.

In particular the width loss convention here is aimed at *finite*
feedback through a target tolerance. Widths are exponents in zoom
units, **increase** for narrower germs. The update costs a fixed factor
on this exponent; slot gaps will be more than enough even after all
feedback steps.

`Rack` contains the initial (naked) glider family, and chosen station.
The parameters in it are fixed before this process. We use the
Cartesian coordinates common to all stages; the germ zones use pitch
measured using this family.

`Ready` is the entry condition using the output of such training:
the finalized spine and GA (active stationary continuation to be used
at the stage) carry the witness for their comparison pair from the last
training step.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Anchor

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide

/-- Factor charged to width exponents in the update. -/
def toll : ℝ := 2 ^ 100

inductive Step
  | solo | reserve | tanner
  deriving DecidableEq

inductive Step.Next : Step → Step → Prop
  | reserve : solo.Next reserve
  | tanner : reserve.Next tanner

variable [Request] [Design] [Forecast]

/-- Width for final spine comparisons and GA use. -/
abbrev outWidth (p : Params) := p.fy (p.v 241)⁻¹

/-- Width ceiling throughout training. -/
abbrev ceiling (p : Params) := p.fy (p.v 242)⁻¹

/-- For powering the Reserve payload; see the three insertion sizes below. -/
abbrev length (p : Params) := p.v 230.05

/-- Permitted update price floor. -/
def Step.floor (p : Params) : Step → ℝ
  | .solo => p.fy (1.75 * p.cost)
  | .reserve => p.fy (3.5 * p.cost)
  | .tanner => p.fy ((6 * length p + 0.5) * p.cost)

/-- Insertion size (price). -/
def Step.insert (p : Params) : Step → ℝ
  | .solo => p.fy (1.875 * p.cost)
  | .reserve => p.fy (3.875 * p.cost)
  | .tanner => p.fy ((6 * length p + 0.875) * p.cost)

section
variable [Zoom]

abbrev Metric := KV 4 → KMat 4 4

/-- A germ zone. -/
def zone (s : Spine K) (pJ : K) (w : ℝ) : Set (KV 4) :=
  {x | High w (s.pitch x - pJ)}

/-- Regular stationary vacuum patch. -/
structure Patch (r : ℝ) (U : Set (KV 4)) (lam : K) (g : Metric) : Prop where
  rate : Rate r U g
  symm : ∀ x ∈ U, (g x).IsSymm
  toric : ∀ x ∈ U, AxK.ToricAt g x
  rev : ∀ x ∈ U, AxK.ReversibleAt g x
  vac : ∀ x ∈ U, EE.Spot.ricci g x = lam • g x

/-- Comparison price. -/
def Close (U : Set (KV 4)) (r : ℝ) (g h : Metric) : Prop :=
  ∀ x ∈ U, Price r (g x - h x)

structure Rack where
  p : Params
  clk : Clk
  spine : Spine K
  spot : Spot K
  lam : K
  /-- Geometry width. -/
  ε : ℝ

namespace Rack

abbrev Z (b : Rack) (w : ℝ) := zone b.spine b.spot.pJ w

structure Valid (b : Rack) : Prop where
  pos : 0 < b.ε
  width : b.ε ≤ b.p.fy ((b.p.v 243)⁻¹)
  spine : b.spine.Regular b.ε
  flown : b.spine.Flown b.ε
  spot : b.spot.JOK b.spine b.p.m b.p.weight
  clk : b.clk.Valid b.p
  axial : IntK b.clk.axial
  fast : IntK b.clk.fast⁻¹
  lam : Price 0 b.lam
  vac (x : KV 4) : b.spine.Quiet (b.spine.pitch x) →
    EE.Spot.ricci b.spine.gCart x = b.lam • b.spine.gCart x

end Rack

structure Cut where
  w : ℝ
  lam : K
  cold : Metric
  hot : Metric

def Cut.jump (k : Cut) : Metric := k.hot - k.cold

/-- Regularity for a pair of germs at this rack. -/
structure Regular (b : Rack) (k : Cut) : Prop where
  wide : toll * b.ε ≤ k.w
  narrow : k.w ≤ ceiling b.p
  cold : Patch (2*k.w) (b.Z k.w) k.lam k.cold
  hot : Patch (2*k.w) (b.Z k.w) k.lam k.hot
  jump : Close (b.Z k.w) (b.p.fy (1.8 * b.p.cost)) k.hot k.cold
  lam : Price (b.p.fy (1.6 * b.p.cost)) (k.lam - b.lam)
  close : Close (b.Z k.w) (b.p.fy (1.6 * b.p.cost)) k.cold b.spine.gCart

/-- Proposed update. -/
structure Change (b : Rack) (t : Step) (k : Cut)
    (δ w : ℝ) (lam : K) (g : Metric) : Prop where
  next : k.w ≤ w
  room : toll * w ≤ ceiling b.p
  patch : Patch (2*w) (b.Z w) lam g
  lo : t.floor b.p ≤ δ
  hi : δ ≤ b.p.fy (b.p.v 231.98)
  lam_diff : Price δ (lam - k.lam)
  close : Close (b.Z w) δ g k.cold

end

/-- Chosen anchor predicate. -/
class Oracle where
  Good [Zoom] (b : Rack) (t : Step) (k : Cut) : Prop

export Oracle (Good)

/-- Anchor-training laws. -/
class Laws [Oracle] : Prop where
  regular [Zoom] {b : Rack} {t : Step} {k : Cut} :
    b.Valid → Good b t k → Regular b k
  /-- First insertion, at the naked stationary metric as quiet germ. -/
  seed [Zoom] {b : Rack} :
    b.Valid →
    ∃ hot, Good b .solo ⟨toll * b.ε, b.lam, b.spine.gCart, hot⟩ ∧
      Close (b.Z (toll * b.ε)) (Step.solo.insert b.p) hot b.spine.gCart
  /-- Subsequent insertion at current quiet germ. -/
  advance [Zoom] {b : Rack} {t t' : Step} {k : Cut} :
    b.Valid → Good b t k → t.Next t' →
    ∃ hot, Good b t' { k with hot } ∧
      Close (b.Z k.w) (t'.insert b.p) hot k.hot
  /-- Update on the same step to a new quiet germ. -/
  move [Zoom] {b : Rack} {t : Step} {k : Cut}
      {δ w : ℝ} {lam : K} {g : Metric} :
    b.Valid → Good b t k → Change b t k δ w lam g →
    ∃ hot, Good b t ⟨toll * w, lam, g, hot⟩ ∧
      Close (b.Z (toll * w)) (δ + b.p.fy b.p.cost) (hot - g) k.jump

variable [Zoom]

/-- Chart comparison around this absolute pitch. The argument order is
final spine, naked spine. -/
structure Match (p : Params) (pJ : K) (s s₀ : Spine K) : Prop where
  chart (q : KV 4) : High (outWidth p / 10) (q 2 - pJ) →
    Price (p.fy p.cost) (s.chart q - s₀.chart q)
  k (a σ : K) : High (outWidth p / 10) (a - pJ) →
    Price (p.fy p.cost) (s.k a σ - s₀.k a σ)

/-- Agreement with prepared anchor. The metric `ga` of the actual
active continuation may differ from the prepared hot germ to the
extent shown here. The finalized spine itself supplies the cold germ.

Used with separate regularity and vacuum assumptions at that stage.
-/
def Ready [Oracle] (p : Params) (clk : Clk) (s : Spine K)
    (pJ lam : K) (ga : Metric) : Prop :=
  ∃ b : Rack,
    b.Valid ∧ b.p = p ∧ b.clk = clk ∧ b.spot.pJ = pJ ∧
    Match p pJ s b.spine ∧
    ∃ w hot, Good b .tanner ⟨w, lam, s.gCart, hot⟩ ∧
      Close (zone s pJ (outWidth p)) (p.fy (p.v 231.92)) ga hot

/-! ## Actual GA continuation -/

/-- Zone using depth. -/
def reach (b : Ann K) (w : ℝ) : Set (KV 4) :=
  {x | High w (b.level x)}

/-- The stationary active continuation used in a stage is exact
vacuum at this stage's Λ, on both sides of the station, and held to
the indicated price relative to the quiet spine. -/
structure Charged (p : Params) (b : Ann K) (lam : K) (ga : Metric) : Prop
    extends Patch (outWidth p) (reach b (outWidth p)) lam ga where
  close : Close (reach b (outWidth p)) (p.fy (1.7 * p.cost)) ga b.gCart

/-- Input for obtaining this at the initial stage. The metric here can
still have Λ zero; we'll polish it locally. -/
abbrev startWidth (p : Params) := p.fy ((p.v 241.2)⁻¹)

structure Startup [Oracle] (p : Params) (clk : Clk) (b : Ann K)
    (pJ lam : K) (g : Metric) : Prop
    extends Patch (startWidth p) (reach b (startWidth p)) 0 g where
  close : Close (reach b (startWidth p)) (p.fy (1.72 * p.cost)) g b.gCart
  ready : Ready p clk b.toSpine pJ lam g

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Anchor
