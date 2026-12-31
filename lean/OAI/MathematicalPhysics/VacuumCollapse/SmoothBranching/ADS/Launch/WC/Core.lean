module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Canvas.PastLaunchCanvasEmpty
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNorm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances

/-!
# Correcting launch exteriors: operators

Conventions for the vacuum correction at and near the wall (ADS,
`aexit`, launch theorem, constraint correction; also SB ADg2).

Here all tensors use Canvas coordinates (and in this development of
the correction, units are macroscopic). `z` is the Canvas factor.
`g` denotes the compact metric; physical metric `γ = z⁻² g`.

* `Q g` is the *compact* operator, defined nonsingularly by a jet
  formula. In the physical region, Q = z² (Einstein(γ) − 3 γ).
  Its trace reversal is z² (Ric(γ) + 3 γ).
* The formula reads off Q from the **weighted** 2-jet `jet g`
  by an explicit smooth function `op`. This helps at the wall:
  adding a field vanishing to order k in z adds a weighted jet
  vanishing to order k, including in the slots of highest derivatives.
* `lin`: linearization of Q.
* `Pencil`: pointwise test for a linearized solution at empty space;
  also asks for vanishing through the second jet if at the wall.
* `CoreAPI`: basic identities.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.WC

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter Canvas
open scoped ContDiff Real Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

open Ext

abbrev Tensor := V 4 → Mat 4 4

abbrev z : V 4 → ℝ := factor 1

section Regularity

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Smooth on a neighborhood (throughout we use ambient, two-sided jets). -/
def Smooth (f : E → F) (p : E) : Prop :=
  ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ f q

structure IsTensor (g : Tensor) (p : V 4) : Prop where
  smooth : Smooth g p
  symm : ∀ᶠ q in 𝓝 p, (g q).IsSymm

structure MetricHere (g : Tensor) (p : V 4) : Prop extends IsTensor g p where
  det : (g p).det ≠ 0

variable {f : E → F} {x : E} {g : Tensor} {p : V 4}

theorem Smooth.cd (h : Smooth f x) : ContDiffAt ℝ ∞ f x :=
  Filter.Eventually.self_of_nhds h

theorem Smooth.eventually (h : Smooth f x) : ∀ᶠ y in 𝓝 x, Smooth f y :=
  eventually_eventually_nhds.mpr h

theorem IsTensor.cd (h : IsTensor g p) : ContDiffAt ℝ ∞ g p := h.smooth.cd

theorem IsTensor.isSymm (h : IsTensor g p) : (g p).IsSymm := h.symm.self_of_nhds

theorem IsTensor.eventually (h : IsTensor g p) : ∀ᶠ q in 𝓝 p, IsTensor g q := by
  filter_upwards [h.smooth.eventually, eventually_eventually_nhds.mpr h.symm] with q hq hq'
  exact ⟨hq, hq'⟩

theorem MetricHere.metric (h : MetricHere g p) : Coord.IsMetricAt ∞ g p :=
  ⟨h.cd, h.symm, h.det⟩

theorem MetricHere.eventually (h : MetricHere g p) : ∀ᶠ q in 𝓝 p, MetricHere g q := by
  have hc : ContinuousAt (fun q => (g q).det) p :=
    (continuous_id.matrix_det.continuousAt).comp h.cd.continuousAt
  filter_upwards [h.toIsTensor.eventually, hc.eventually_ne h.det] with q hq hq'
  exact ⟨hq, hq'⟩

end Regularity

/-- Tease out weighted jets without explicit `z` derivative cancellation:
`z^j` times the *ordinary* order-j slot. -/
abbrev J := Mat 4 4 × (Fin 4 → Mat 4 4) × (Fin 4 → Fin 4 → Mat 4 4)

def jet (g : Tensor) (p : V 4) : J :=
  (g p, fun i => z p • pd i g p, fun i j => z p ^ 2 • pd i (pd j g) p)

def dz (p : V 4) : V 4 := fun i => pd i z p

/-- On the weighted jet, this computes z Hess(z). -/
def hess (p : V 4) (j : J) : Mat 4 4 :=
  Matrix.of fun a b =>
    z p * pd a (pd b z) p - ∑ i, EE.christ j.1⁻¹ j.2.1 i a b * dz p i

/-- Einstein vacuum residual (compact), on the weighted jet. -/
def op (p : V 4) (j : J) : Mat 4 4 :=
  let g := j.1
  let u := g⁻¹
  let μ := dz p ⬝ᵥ (u *ᵥ dz p)
  let T := hess p j
  EE.einstein 0 g u j.2.1 j.2.2 +
    ((2 : ℝ) • T + (3 * (μ - 1) - 2 * EE.pair u T) • g)

def Q (g : Tensor) : Tensor := fun p => op p (jet g p)

def lin (g h : Tensor) : Tensor :=
  fun p => fderiv ℝ (op p) (jet g p) (jet h p)

/-- Trace reversal of a covariant tensor. -/
def adjust (g T : Mat 4 4) : Mat 4 4 := EE.rev g g⁻¹ T

/-- Operator featuring in contracted Bianchi, on Q. -/
def balance (g B : Tensor) (p : V 4) : V 4 :=
  let u := (g p)⁻¹
  z p • Coord.div g B p - (4 : ℝ) • (B p *ᵥ (u *ᵥ dz p)) + EE.pair u (B p) • dz p

/-- Interior Ricci vacuum residual (physical). -/
def err (g : Tensor) : Tensor :=
  fun p => Coord.ricci (phys 1 g) p + (3 : ℝ) • phys 1 g p

structure Pencil (h : Tensor) (p : V 4) : Prop extends IsTensor h p where
  wall : rad (sp p) = π / 2 → jnorm 2 h p = 0
  equation : rad (sp p) < π / 2 →
    HasDerivAt (fun t : ℝ => err (emptyMetric + t • h) p) 0 0

class CoreAPI : Prop where
  smooth_z : ContDiff ℝ ∞ z
  smooth_op (p : V 4) (j : J) (hu : j.1.det ≠ 0) :
    Smooth (Function.uncurry op) (p, j)
  smooth_jet {g : Tensor} {p : V 4} (hg : Smooth g p) :
    Smooth (jet g) p
  jet_add {g h : Tensor} {p : V 4} (hg : Smooth g p) (hh : Smooth h p) :
    jet (g + h) p = jet g p + jet h p
  jet_smul {g : Tensor} {p : V 4} (hg : Smooth g p) (a : ℝ) :
    jet (a • g) p = a • jet g p

  adjust_adjust {g : Mat 4 4} (hs : g.IsSymm) (hu : g.det ≠ 0) (T : Mat 4 4) :
    adjust g (adjust g T) = T
  tensor_Q {g : Tensor} {p : V 4} (hg : MetricHere g p) : IsTensor (Q g) p
  phys_Q {g : Tensor} {p : V 4} (hg : MetricHere g p) (hz : z p ≠ 0) :
    Q g p = z p ^ 2 • (Coord.einstein (phys 1 g) p - (3 : ℝ) • phys 1 g p)
  ricci_Q {g : Tensor} {p : V 4} (hg : MetricHere g p) (hz : z p ≠ 0) :
    adjust (g p) (Q g p) = z p ^ 2 • err g p
  tensor_lin {g h : Tensor} {p : V 4} (hg : MetricHere g p) (hh : IsTensor h p) :
    IsTensor (lin g h) p
  variation {g h : Tensor} {p : V 4} (hg : MetricHere g p) (hh : IsTensor h p) :
    HasDerivAt (fun t : ℝ => Q (g + t • h) p) (lin g h p) 0
  ricci_lin {g h : Tensor} {p : V 4} (hg : MetricHere g p) (hh : IsTensor h p)
    (hz : z p ≠ 0) (hv : Q g p = 0) :
    HasDerivAt (fun t : ℝ => z p ^ 2 • err (g + t • h) p) (adjust (g p) (lin g h p)) 0
  balance_Q {g : Tensor} {p : V 4} (hg : MetricHere g p) (hz : z p ≠ 0) :
    balance g (Q g) p = 0
  balance_lin {g h : Tensor} {p : V 4} (hg : MetricHere g p) (hh : IsTensor h p)
    (hz : z p ≠ 0) (hv : Q g =ᶠ[𝓝 p] 0) :
    balance g (lin g h) p = 0

  basic_metric {g : Tensor} {p : V 4} (hg : Basic 1 ∞ g p) : MetricHere g p
  valid_Q {g : Tensor} {p : V 4} (hg : Valid 1 ∞ g p) (hp : rad (sp p) < π / 2) :
    Q g p = 0
  Q_empty {p : V 4} (hp : rad (sp p) ≤ π / 2) : Q emptyMetric p = 0
  lin_empty {h : Tensor} {p : V 4} (hh : Pencil h p) (hp : rad (sp p) < π / 2) :
    lin emptyMetric h p = 0

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.WC
