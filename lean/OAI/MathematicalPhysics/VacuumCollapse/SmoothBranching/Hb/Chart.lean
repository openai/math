module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # Bridge charts (Hb3)

Interface to chart construction:
* `Bridge` hypotheses, in Darboux ray coordinates on a seam;
* `Chart` for a nearby return, including leaf coordinates, clocks and a gauge
  trivializing relative spin on each leaf under one step;
* `Kit`, the fixed choices for this construction;
* `Works`, properties of these choices, in particular preservation of
  smooth regularity to controlled orders;
* `Valid`, correctness specification of a chart;
* `TendsChartAt`, smooth convergence;
* `ChartAPI`, the main specification, constructing the fixed choices and
  the recipe to make charts, preserving smooth convergence in families.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Set Filter Topology

/-- Local ray coordinates on a cut: (z,x) spatial, η slope. -/
abbrev Phase := (ℝ × V 2) × V 2

def pair (x v : Phase) : ℝ := v.1.1 - dotProduct x.2 v.1.2

def ContactAt (f : Phase → Phase) (x : Phase) : Prop :=
  DifferentiableAt ℝ f x ∧
    ∃ m > 0, ∀ v, pair (f x) (fderiv ℝ f x v) = m * pair x v

/-- Point fixed by return with contact multiplier 1. -/
def UnitFixed (f : Phase → Phase) (x : Phase) : Prop :=
  f x = x ∧ ∀ v, pair x (fderiv ℝ f x v) = pair x v

/-- Return map together with a local real angle (lift of circle-valued
screen rotation from the input frame to the output frame by return).
Can set the latter zero if not measuring spin. -/
abbrev Datum := Phase → Phase × ℝ

def ret (G : Datum) (x : Phase) : Phase := (G x).1
def turn (G : Datum) (x : Phase) : ℝ := (G x).2

/-- The transverse two-space in bridge coordinates. -/
abbrev Side := EuclideanSpace ℝ (Fin 2)

/-- Bridge coordinates (a,p,q). -/
abbrev BP := (ℝ × Side) × Side

def bp (a : ℝ) (p q : Side) : BP := ((a, p), q)
def axis (a : ℝ) : BP := bp a 0 0
def longitudinal : BP := axis 1

abbrev Block := Side →L[ℝ] Side

/-- The stable block bound and invertibility; the unstable block bound,
which implies invertibility in finite dimension. -/
structure Hyperbolic (b : Block × Block) : Prop where
  stable_det : b.1.det ≠ 0
  stable : ∀ v, v ≠ 0 → ‖b.1 v‖ < ‖v‖
  unstable : ∀ v, v ≠ 0 → ‖v‖ < ‖b.2 v‖

/-- Exponent per step in bridge chart. -/
def exponent (b : Block × Block) : ℝ :=
  Real.log |b.2.det| / 2

/-- A bridge frame; signs defined using the contact coorientation. -/
structure IsBasis (f : Phase → Phase) (x : Phase) (e : BP ≃L[ℝ] Phase)
    (b : Block × Block) : Prop where
  hyper : Hyperbolic b
  step : ∀ a p q, fderiv ℝ f x (e (bp a p q)) = e (bp a (b.1 p) (b.2 q))
  positive : 0 < pair x (e longitudinal)
  neg : pair x (fderiv ℝ (fderiv ℝ f) x (e longitudinal) (e longitudinal)) < 0

/-- Bridge hypothesis (`w` can be used to ask for additional open conditions
on the blocks, e.g., pinching). -/
structure Bridge (w : Set (Block × Block)) (f : Phase → Phase) (x : Phase) :
    Prop where
  cd : ContDiffAt ℝ 2 f x
  fixed : UnitFixed f x
  basis : ∃ b ∈ interior w, ∃ e, IsBasis f x e b

/-- Which sheet. -/
inductive End
  | stable
  | unstable

def wing (s : End) (a : ℝ) (p : Side) : BP := match s with
  | .stable => bp a p 0
  | .unstable => bp a 0 p

def side (s : End) (u : BP) : Side := match s with
  | .stable => u.1.2
  | .unstable => u.2

def signed (s : End) (a : ℝ) : ℝ := match s with
  | .stable => a
  | .unstable => -a

/-- The chart functions. -/
structure Chart where
  coords : Phase → BP
  ray : BP → Phase
  step : BP → BP
  /-- A frame angle so that the turn in that frame is constant across each leaf. -/
  gauge : BP → ℝ
  /-- Abel clock for forced detuning −D². -/
  clock : End → ℝ → ℝ → ℝ

namespace Chart

def center (c : Chart) (a : ℝ) : Phase := c.ray (axis a)
def f (c : Chart) (a : ℝ) : ℝ := (c.step (axis a)).1.1
def d (c : Chart) : ℝ := c.f 0

def blocks (c : Chart) : Block × Block :=
  (fderiv ℝ (fun p => (c.step (bp 0 p 0)).1.2) 0,
    fderiv ℝ (fun q => (c.step (bp 0 0 q)).2) 0)

def exponent (c : Chart) : ℝ := Hb.exponent c.blocks

def stepD (c : Chart) (D a : ℝ) : ℝ := c.f a - c.d - D^2

def spin (c : Chart) (G : Datum) (u : BP) : ℝ :=
  c.gauge u + turn G (c.ray u) - c.gauge (c.step u)

end Chart

/-- Dimensions and domains of a chart. -/
structure Window where
  /-- Domain for the ray-coordinates half. -/
  domain : Set Phase
  /-- Domain radius for the other half (bridge coordinates). -/
  outer : ℝ
  /-- Working radius: step applies here. -/
  r : ℝ
  /-- Maximum detuning parameter D. -/
  bound : ℝ
  /-- Scalar coordinate used to fix the label gauge. -/
  z : Phase →L[ℝ] ℝ
  /-- Additional tests on the blocks. -/
  tests : Set (Block × Block)

/-- Where the clock applies. -/
def Window.onClock (w : Window) (s : End) (D a : ℝ) : Prop :=
  D ∈ Icc 0 w.bound ∧ |a| ≤ w.r ∧ (D ≠ 0 ∨ 0 < signed s a)

/-- Minimum chart regularity; higher-order regularity for families obtained
from preservation of `TendsCAt` below. -/
structure Chart.IsReg (c : Chart) (w : Window) : Prop where
  cd_coords : ∀ x ∈ w.domain, ContDiffAt ℝ 5 c.coords x
  cd_ray : ∀ u, ‖u‖ ≤ w.outer → ContDiffAt ℝ 5 c.ray u
  cd_step : ∀ u, ‖u‖ ≤ w.r → ContDiffAt ℝ 5 c.step u
  cd_gauge : ∀ u, ‖u‖ ≤ w.outer → ContDiffAt ℝ 5 c.gauge u
  cd_clock : ∀ {s D a}, w.onClock s D a → ContDiffAt ℝ 5 (c.clock s D) a

/-- Clock laws including the zero-detuning normalization. -/
structure Chart.ClockLaws (c : Chart) (w : Window) : Prop where
  abel : ∀ {s D a}, w.onClock s D a → w.onClock s D (c.stepD D a) →
    c.clock s D (c.stepD D a) = c.clock s D a - 1
  slip : ∀ {D a}, 0 < D → D ≤ w.bound → |a| ≤ w.r →
    c.clock .unstable D a - c.clock .stable D a = Real.pi / D
  slope : ∀ {s D a}, w.onClock s D a →
    (a^2 + D^2) * deriv (c.clock s D) a ∈ Icc (1/2) 2
  zero_slope : ∀ s, Tendsto (fun a => a^2 * deriv (c.clock s 0) a)
    (𝓝[{a | 0 < signed s a}] 0) (𝓝 1)
  asymptote : ∀ s, ∃ b, Tendsto
    (fun a => c.clock s 0 a + 1 / a - b * Real.log |a|)
    (𝓝[{a | 0 < signed s a}] 0) (𝓝 0)

/-- Chart requirements on stable and unstable wings. -/
structure Chart.WingLaws (c : Chart) (w : Window) (G : Datum) : Prop where
  next : ∀ {s a p}, ‖wing s a p‖ ≤ w.r →
    c.step (wing s a p) = wing s (c.f a) (side s (c.step (wing s a p)))
  legendary : ∀ {s a p}, ‖wing s a p‖ ≤ w.r → ∀ v,
    pair (c.ray (wing s a p)) (fderiv ℝ c.ray (wing s a p) (wing s 0 v)) = 0
  spin : ∀ {s a p}, ‖wing s a p‖ ≤ w.r →
    c.spin G (wing s a p) = c.spin G (axis a)

structure Chart.Dynamics (c : Chart) (w : Window) : Prop where
  coorientation : ∀ {u}, ‖u‖ ≤ w.r →
    0 < pair (c.ray u) (fderiv ℝ c.ray u longitudinal)
  affine : ∃ k > 0, ∀ a, |a| ≤ w.r → w.z (c.center a) = w.z (c.center 0) + k * a
  linear : deriv c.f 0 = 1
  quadratic : deriv (deriv c.f) 0 = -2
  parabola : ∀ {a}, |a| ≤ w.r →
    1/2 ≤ deriv c.f a ∧ deriv (deriv c.f) a ≤ -1
  transverse : ∃ μ ∈ Ioo (0 : ℝ) 1, ∀ u : BP, ‖u‖ ≤ w.r →
    ‖(c.step u).1.2‖ ≤ μ * ‖u.1.2‖ ∧ ‖u.2‖ ≤ μ * ‖(c.step u).2‖
  hyper : Hyperbolic c.blocks
  tests : c.blocks ∈ interior w.tests
  jac : ∀ u, ‖u‖ ≤ w.r → Function.Bijective (fderiv ℝ c.step u)

/-- Chart validity for the indicated input datum. -/
structure Valid (w : Window) (G : Datum) (c : Chart) : Prop where
  domain : IsOpen w.domain
  pos : 0 < w.r
  larger : w.r < w.outer
  bound : 0 < w.bound
  reg : c.IsReg w
  left : ∀ x ∈ w.domain, c.ray (c.coords x) = x
  ray : ∀ {u}, ‖u‖ ≤ w.outer → c.ray u ∈ w.domain ∧ c.coords (c.ray u) = u
  step : ∀ {u}, ‖u‖ ≤ w.r →
    ‖c.step u‖ < w.outer ∧ ret G (c.ray u) = c.ray (c.step u)
  dynamics : c.Dynamics w
  wings : c.WingLaws w G
  clock : c.ClockLaws w

section

variable {I E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Smooth convergence of chart families.

This includes joint regularity through parameter derivatives. For the clock
we let D have the form σ*t where σ≥0 tends to a nonnegative value and t>0
can be differentiated; no derivative in σ is required. (The approximating
Abel coordinates used here do not need the high-order error cancellation used
for smoothness through D=0 in Hb3.2.) -/
structure TendsChartAt (m : ℕ) (w : Window) (l : Filter I)
    (F : I → E → Chart) (F₀ : E → Chart) (e : E) : Prop where
  coords : ∀ x ∈ w.domain, TendsCAt m l (fun i t => (F i t.1).coords t.2)
    (fun t => (F₀ t.1).coords t.2) (e, x)
  ray : ∀ u, ‖u‖ ≤ w.outer → TendsCAt m l (fun i t => (F i t.1).ray t.2)
    (fun t => (F₀ t.1).ray t.2) (e, u)
  step : ∀ u, ‖u‖ ≤ w.r → TendsCAt m l (fun i t => (F i t.1).step t.2)
    (fun t => (F₀ t.1).step t.2) (e, u)
  gauge : ∀ u, ‖u‖ ≤ w.outer → TendsCAt m l (fun i t => (F i t.1).gauge t.2)
    (fun t => (F₀ t.1).gauge t.2) (e, u)
  clock : ∀ {s} {σ : I → ℝ} {σ₀ t a : ℝ}, Tendsto σ l (𝓝 σ₀) → (∀ᶠ i in l, 0 ≤ σ i) →
    0 < t → w.onClock s (σ₀ * t) a →
    TendsCAt m l (fun i u => (F i u.1).clock s (σ i * u.2.1) u.2.2)
      (fun u => (F₀ u.1).clock s (σ₀ * u.2.1) u.2.2) (e, t, a)

end

/-- Fixed choices for constructing bridge charts (the seam-level station
data). There is a compact input test set containing the ray domain of the
window, and an acceptance predicate open in finite regularity for designing
the keeper neighborhood. -/
structure Kit where
  input : Set Phase
  accepts : Datum → Prop
  win : Window
  chart : Datum → Chart

/-- Preservation on this station up to the chosen order `n`.
`accepts` includes minimum regularity needed; no contact assumption
is needed for the smooth-dependence conclusion. -/
structure Works (n : ℕ) (s : Kit) : Prop where
  input : IsCompact s.input
  domain : s.win.domain ⊆ s.input
  accepts : ∀ {I : Type} {l : Filter I} {F : I → Datum} {F₀ : Datum}, s.accepts F₀ →
    TendsCOn 50 l F F₀ s.input → ∀ᶠ i in l, s.accepts (F i)
  local_chart : ∀ {G G' : Datum}, EqOn G G' s.input → s.chart G = s.chart G'
  valid : ∀ {G : Datum}, s.accepts G → (∀ x ∈ s.input, ContactAt (ret G) x) →
    Valid s.win G (s.chart G)
  regular {I E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      {m : ℕ} {l : Filter I} {F : I → E → Datum} {F₀ : E → Datum} {e} (hm : m ≤ n)
      (h : s.accepts (F₀ e))
      (t : ∀ x ∈ s.input, TendsCAt (m + 50) l (fun i z => F i z.1 z.2)
        (fun z => F₀ z.1 z.2) (e, x)) :
    TendsChartAt m s.win l (fun i y => s.chart (F i y)) (fun y => s.chart (F₀ y)) e

/-- Extra property for downstream complexity results. -/
class Technique where
  ready : Kit → Prop

class ChartAPI [Technique] : Prop where
  build (n : ℕ)
      {w : Set (Block × Block)} {G : Datum} {x : Phase} {U : Set Phase}
      (hu : U ∈ 𝓝 x) (reg : ContDiffAt ℝ 50 G x)
      (contact : ∀ y ∈ U, ContactAt (ret G) y)
      (bridge : Bridge w (ret G) x) :
    ∃ s : Kit, Works n s ∧ Technique.ready s ∧ s.input ⊆ U ∧
      s.win.tests = w ∧ s.accepts G ∧ (s.chart G).ray 0 = x ∧ (s.chart G).d = 0

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb
