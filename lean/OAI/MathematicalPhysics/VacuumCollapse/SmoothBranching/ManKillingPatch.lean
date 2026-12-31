module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Coord.ManKillingDefs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManConformalDefs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix

/-!
# Killing fields on manifolds; witness balls

Two uses of a coordinate ball witness:

* It excludes a nonzero Killing field on the connected manifold (An1.1 etc).
* In vacuum a sufficiently localized witness in spacetime also gives
  exclusion of constraint adjoint kernels on the slice (Zd1). To help
  bookkeeping we define `WBall` below.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

open scoped Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

@[expose] public section
noncomputable section

open Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise

namespace Mfd
variable (M : Mfd 4)

/-- Vector field in a chart. -/
def vecChart (X : M → V 4) (φ : OpenPartialHomeomorph M (V 4)) (x : V 4) : V 4 :=
  jac M (flat 4) φ (φ.symm x) *ᵥ X (φ.symm x)

/-- A $C^2$ Killing field on $U$: in preferred charts a $C^2$ vector field
solving $\mathcal L_X g=0$. Use with $U$ open and atlas $C^3$ there. -/
def IsKilling (g : M → Mat 4 4) (U : Set M) (X : M → V 4) : Prop :=
  ∀ p ∈ U, ∀ q : M, p ∈ (M.chart q).source →
    let φ := M.chart q
    ContDiffAt ℝ 2 (M.vecChart X φ) (φ p) ∧
      Coord.lieDeriv (M.vecChart X φ) (M.inChart g φ) (φ p) = 0

/-- No nonzero Killing fields. -/
def NoKilling (g : M → Mat 4 4) (U : Set M) : Prop :=
  ∀ X, M.IsKilling g U X → Set.EqOn X 0 U

/-- A Killing witness on some embedded ball. -/
def KillingPatch (g : M → Mat 4 4) (U : Set M) : Prop :=
  ∃ (f : V 4 → M) (x : V 4) (r : ℝ), 0 < r ∧
    Set.MapsTo f (Metric.ball x r) U ∧ Set.InjOn f (Metric.ball x r) ∧
    (∀ y ∈ Metric.ball x r, CdAt (flat 4) M 3 f y ∧ (jac (flat 4) M f y).det ≠ 0) ∧
    Coord.NoKilling ((flat 4).pullback M f g) (Metric.ball x r)

class KillingPatch.API : Prop where
  noKilling {M : Mfd 4} {g : M → Mat 4 4} {U : Set M}
    (h : M.KillingPatch g U) (ho : IsOpen U) (hc : IsPreconnected U)
    (hr : CdOn M M 3 id U) (hg : ∀ p ∈ U, M.IsMetricAt 2 g p) :
    M.NoKilling g U

namespace KillingPatch
export API (noKilling)
end KillingPatch

end Mfd

namespace Coord

/-- A spacetime witness on the central part of the ball, with size chosen
with slice propagation in mind. An auxiliary speed bound is stated in an open
form for convenient transfer. Includes exclusion of homotheties.
Does not include regularity, signature, vacuum or radius assumptions. -/
def WBall (g : V 4 → Mat 4 4) (z : V 4) (r : ℝ) : Prop :=
  ∃ c > (1 : ℝ), (∀ x ∈ Metric.closedBall z r,
    ∀ᶠ h in 𝓝 (g x), ∀ v, bil h v v ≤ 0 → ‖v‖ ≤ c * |v 0|) ∧
    NoHomothety g (Metric.ball z (r / (16 * c)))

lemma WBall.noHomothety [KillingAPI] {g : V 4 → Mat 4 4} {z : V 4} {r : ℝ}
    (w : WBall g z r) (hr : 0 < r) (hg : ∀ x ∈ Metric.ball z r, IsMetricAt 2 g x) :
    NoHomothety g (Metric.ball z r) := by
  obtain ⟨c, hc, _, h⟩ := w
  have hs : 0 < r / (16 * c) := div_pos hr (by linarith)
  exact h.larger Metric.isOpen_ball ⟨z, Metric.mem_ball_self hs⟩ Metric.isOpen_ball
    (convex_ball z r).isPreconnected hg (Metric.ball_subset_ball
      (div_le_self hr.le (by linarith)))

/-- Witness stability for rough perturbations as in Me4. -/
class RobustAPI : Prop where
  local_ball {hom : Bool} {g : V 4 → Mat 4 4} {z : V 4} {r : ℝ}
    (w : NoSymmetry hom g (Metric.ball z r)) (hr : 0 < r)
    (hg : ∀ x ∈ Metric.closedBall z r, IsMetricAt 50 g x) :
    ∃ ε > (0 : ℝ), ∀ h : V 4 → Mat 4 4,
      (∀ x ∈ Metric.closedBall z r, IsMetricAt 2 h x) →
      (∀ x ∈ Metric.closedBall z r, ‖h x - g x‖ ≤ ε) →
      (∫ x in Metric.closedBall z r, ‖fderiv ℝ h x - fderiv ℝ g x‖ ^ 4) ≤ ε →
      NoSymmetry hom h (Metric.ball z r)

/-- Consequences of conformal change for the stronger witnesses. -/
class CK_API : Prop where
  conformal_ricci {g : V 4 → Mat 4 4} {u : V 4 → ℝ} {x : V 4} {P : Mat 4 4}
    (hg : IsMetricAt 2 g x) (hu : ContDiffAt ℝ 2 u x)
    (h : HasDerivAt (fun t : ℝ => ricci (g + t • (fun z => u z • g z)) x) P 0) :
    -hessian g u x = P - ((∑ i, ∑ j, (g x)⁻¹ i j * P i j) / 6) • g x
  constant {g : V 4 → Mat 4 4} {u : V 4 → ℝ} {U : Set (V 4)}
    (w : NoKilling g U) (ho : IsOpen U) (hc : IsPreconnected U)
    (hg : ∀ x ∈ U, IsMetricAt 2 g x) (hu : ∀ x ∈ U, ContDiffAt ℝ 3 u x)
    (h : Set.EqOn (hessian g u) 0 U) : ∃ c, Set.EqOn u (fun _ => c) U
  vanish {g : V 4 → Mat 4 4} {X : V 4 → V 4} {U : Set (V 4)}
    (w : NoHomothety g U) (ho : IsOpen U) (hc : IsPreconnected U)
    (hg : ∀ x ∈ U, IsMetricAt 4 g x) (hv : Set.EqOn (ricci g) 0 U)
    (hX : ∀ x ∈ U, ContDiffAt ℝ 4 X x)
    (h : ∀ x ∈ U, ∃ c : ℝ, lieDeriv X g x = c • g x) :
    Set.EqOn X 0 U

end Coord

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
