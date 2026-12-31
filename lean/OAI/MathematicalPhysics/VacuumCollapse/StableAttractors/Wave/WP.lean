module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.TransportBasic

/-!
# Affine dependence of the wave principal matrix
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.WP

set_option autoImplicit false

/-- Linear part. -/
def ellL : WP →L[ℝ] Mat 4 := by
  let L (p : WP) := ell p - ell 0
  refine LinearMap.toContinuousLinearMap (IsLinearMap.mk' L ?_)
  have map (p q : WP) (r : ℝ) : L (p + r • q) = L p + r • L q := by
    funext i j
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [L, ell, c, d, X.cons, -neg_add_rev, neg_add]
  have zero : L 0 = 0 := sub_self _
  exact ⟨fun p q => by simpa only [one_smul] using map p q 1,
    fun r q => by simpa only [zero, zero_add] using map 0 q r⟩

lemma ellL_apply (p : WP) : ellL p = ell p - ell 0 := rfl

lemma ellL_eq (p : WP) : ellL p + ell 0 = ell p := sub_add_cancel _ _

lemma ell_smooth {n : WithTop ℕ∞} : ContDiff ℝ n ell := by
  rw [← funext ellL_eq]
  exact ellL.contDiff.add contDiff_const

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.WP
