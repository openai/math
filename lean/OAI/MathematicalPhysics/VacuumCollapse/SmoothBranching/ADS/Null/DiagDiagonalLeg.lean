module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APITieResponse

/-!
# The leg test

A contraction identity from the principal action pencil, in a convenient
form to use at high-high sources (ADS Xflat, Xray).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null

set_option autoImplicit false

public section
noncomputable section

open Action Matrix
open scoped ComplexConjugate

variable [Pencil.API]

theorem triMatrix_eq_legMatrix (q : S3) (e : Mat 4 4) (a : Ix.a) :
    (Pencil.main q)ᵀ * Matrix.of (triCell q e a) * Pencil.main q = legMatrix q e a := by
  have h : (Pencil.main q)ᴴ =
      ((Pencil.main q).map (conj : ℂ → ℂ))ᵀ := rfl
  rw [legMatrix, Pencil.API.dK_leg, h, Pencil.API.main_real]

theorem triSum_eq_legTest (q : S3) (e : Mat 4 4) (x : Ix.a → ℂ) (u v : Ix.State → ℂ) :
    ∑ a, x a * ((Pencil.main q *ᵥ u) ⬝ᵥ
      (Matrix.of (triCell q e a) *ᵥ (Pencil.main q *ᵥ v))) =
    legTest q e x u v := by
  unfold legTest
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← triMatrix_eq_legMatrix, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec u, vecMul_transpose]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null
