module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorVariation
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorNaturality
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore

/-!
# Covariance of linearized Einstein

Differentiate `ein_pull` at `g` along `h`, using uniqueness of derivative.
`MetricAt.perturb` ensures a valid metric germ at the point for each
sufficiently small value of the parameter; no uniform domain needed.
Separate file so `Naturality` and `Variation` don't depend on each other.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
open scoped Accelerate

open Filter Topology

variable {d : ℕ}

theorem dEin_pullMetric {F : X d → X d} {g h : X d → Mat d} {x}
    (hg : MetricAt 2 g (F x)) (hh : CAt 2 h (F x)) (hs : ∀ᶠ y in 𝓝 (F x), (h y).Symm)
    (hF : CAt 3 F x) (hne : (jac F x).det ≠ 0) :
    dEin (pullMetric F g) (pullMetric F h) x =
      (dEin g h (F x)).pull (jac F x) := by
  apply (ein_variation (hg.pull hF hne) (pullMetric_reg hF hh)).unique
  let L : Mat d →L[ℝ] Mat d := LinearMap.toContinuousLinearMap {
    toFun := fun A => A.pull (jac F x)
    map_add' := fun _ _ => Mat.add_pull ..
    map_smul' := fun _ _ => Mat.smul_pull .. }
  apply (L.hasFDerivAt.comp_hasDerivAt _ (ein_variation hg hh)).congr_of_eventuallyEq
  filter_upwards [hg.perturb hh hs] with t hm
  have he : pullMetric F (g + t • h) = pullMetric F g + t • pullMetric F h := by
    funext y
    simp only [pullMetric, Pi.add_apply, Pi.smul_apply, Mat.add_pull, Mat.smul_pull]
  rw [← he]
  exact ein_pull hm hF hne

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
