module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBase
public import Mathlib.Analysis.Real.Sqrt

/-!
# End charts

In the hypotheses of the causal reduction at null infinity we use the
double-null gauge of CLK W2a, W3a. These are *local* charts, on both sides of
the boundary. Having the negative side is a convenience so that standard
open-set causal statements can be used. For example one can freeze the
metric coefficients at y=0 to define them for y<0.

Coordinates are numbered from 0. The first is an optical time u, the second
is y, an optical defining function. In these coordinates the conformal
metric has the two future null directions

* L = −∂y,
* X = ∂u + shift,

with metric duals −f du and f dy, respectively (f positive).
We work with angles transported on the boundary, so the shift vanishes at
y=0; its derivatives are bounded. The metric is continuous, with bounded
tangential derivatives off y=0, and derivatives at worst O(|y|⁻¹ᐟ²) there.

To obtain these hypotheses from that gauge: if needed use angular
coordinates transported by X along y=0 — solve the regular ODE there
with initial angles on one cut, and extend the angular change independently
of y. This preserves L and the displayed duality rules, while making
the shift vanish on the boundary. The W3a bounds give many more than the
necessary orders of tangential regularity up to y=0, as well as (after
shrinking charts) the indicated bounds in the interior. Freezing the
coefficients on the negative side thus gives the two-sided version. We
take units so h = y² g where needed; a fixed rescaling of y (thus also
of f) accommodates a length unit conversion.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped ContDiff Matrix Matrix.Norms.Elementwise

namespace Edge

/-- The u coordinate vector. -/
def U : V 4 := Pi.single 0 1

/-- Minus the y coordinate vector, outgoing. -/
def L : V 4 := Pi.single 1 (-1)

variable (X : V 4 → V 4)

/-- Cone conditions in a double-null chart, at one point x. -/
structure RulesAt (k : Lor (flat 4)) (x : V 4) : Prop where
  X_u : X x 0 = 1
  X_y : X x 1 = 0
  X_zero : x 1 = 0 → X x = U
  pos : 0 < k.mat x 1 0
  pair_L (v : V 4) : bil (k.mat x) L v = -(k.mat x 1 0) * v 0
  pair_X (v : V 4) : bil (k.mat x) (X x) v = k.mat x 1 0 * v 1
  causal_L : k.causal x L
  causal_X : k.causal x (X x)

/-- Interior first-derivative estimates. Used off y=0. -/
structure BoundsAt (H : V 4 → Mat 4 4) (x : V 4) (C : ℝ) : Prop where
  diff_X : DifferentiableAt ℝ X x
  diff : DifferentiableAt ℝ H x
  dX : ‖fderiv ℝ X x‖ ≤ C
  d (v : V 4) : √|x 1| * ‖fderiv ℝ H x v‖ ≤ C * ‖v‖
  tang (v : V 4) : v 1 = 0 → ‖fderiv ℝ H x v‖ ≤ C * ‖v‖

end Edge

variable {N : Mfd 4}

/-- One chart at the conformal boundary. -/
structure Edge (h : Lor N) where
  chart : OpenPartialHomeomorph N (V 4)
  X : V 4 → V 4
  isChart : IsChart N 2 chart
  goodOn : h.GoodOn chart.source
  rules : ∀ x ∈ chart.target, Edge.RulesAt X (h.inChart chart) x
  cont_X : ContinuousOn X chart.target
  cont : ContinuousOn ((h.inChart chart).mat : V 4 → Mat 4 4) chart.target
  bounds : ∃ C : ℝ, 0 < C ∧ ∀ x ∈ chart.target, x 1 ≠ 0 →
    Edge.BoundsAt X (h.inChart chart).mat x C

namespace Edge

variable {h : Lor N} (E : Edge h)

/-- Link with the physical metric on a region M. -/
def Matches (g : Lor N) (M : Set N) : Prop :=
  ∀ q ∈ E.chart.source, q ∈ M →
    0 < E.chart q 1 ∧ g.mat q = ((E.chart q 1)^2)⁻¹ • h.mat q

/-- The conformal metric in coordinates. -/
abbrev k := h.inChart E.chart

abbrev H : V 4 → Mat 4 4 := E.k.mat

abbrev f (x : V 4) : ℝ := E.H x 1 0

/-- Angular part in the frame (X,L, ∂₂,∂₃). -/
def screen (x v : V 4) : V 4 :=
  v - v 0 • E.X x + v 1 • L

/-- Elementary locally uniform cone bounds. -/
structure Control (x : V 4) (C : ℝ) : Prop where
  target : x ∈ E.chart.target
  one : 1 ≤ C
  f_pos : 0 < E.f x
  inv_f : (E.f x)⁻¹ ≤ C
  H : ‖E.H x‖ ≤ C
  X : ‖E.X x‖ ≤ C
  shift : ‖E.X x - U‖ ≤ C * |x 1|
  elliptic (v : V 4) : v 0 = 0 → v 1 = 0 → ‖v‖^2 ≤ C * bil (E.H x) v v
  bil_screen (v : V 4) :
    bil (E.H x) v v =
      2 * E.f x * v 0 * v 1 + bil (E.H x) (E.screen x v) (E.screen x v)
  causal {v : V 4} : E.k.causal x v →
    0 ≤ v 0 ∧ v 1 ≤ 0 ∧ ‖E.screen x v‖^2 ≤ C * v 0 * (-v 1)
  time {v : V 4} : 0 < v 0 → C * ‖E.screen x v‖^2 < v 0 * (-v 1) → E.k.time x v
  bounds : x 1 ≠ 0 → BoundsAt E.X E.H x C

end Edge

class EdgeAPI : Prop where
  /-- The cone bounds hold locally uniformly. -/
  control {N : Mfd 4} {h : Lor N} (E : Edge h) (x : V 4)
      (hx : x ∈ E.chart.target) :
    ∃ C : ℝ, ∀ᶠ z in 𝓝 x, E.Control z C

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau
