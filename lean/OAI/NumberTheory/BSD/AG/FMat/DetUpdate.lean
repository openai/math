module

public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Matrix determinant lemma

Change in determinant under a rank-one update, with no invertibility hypothesis.
-/

public section
namespace Matrix

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- **Matrix determinant lemma** over any commutative ring.
Change in determinant under a rank-one update. -/
theorem det_add_vecMulVec (A : Matrix n n R) (u v : n → R) :
    (A + vecMulVec u v).det = A.det + v ⬝ᵥ A.adjugate *ᵥ u := by
  rw [dotProduct_mulVec, ← mulVec_transpose, adjugate_transpose,
    ← cramer_eq_adjugate_mulVec, dotProduct_comm]
  let c (s : Finset n) i := if i ∈ s then u i else 0
  let B s := A + vecMulVec (c s) v
  suffices ∀ s : Finset n, (B s).det = A.det + ∑ i ∈ s, u i * Aᵀ.cramer v i by
    simpa [B, c, dotProduct] using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    have h : B ∅ = A := by ext; simp [B, c, vecMulVec_apply]
    simp [h]
  | @insert i s hi ih =>
    have h : B (insert i s) = (B s).updateRow i (B s i + u i • v) := by
      ext j k; by_cases hj : j = i <;> simp [hj, hi, B, c, vecMulVec_apply]
    have e : ((B s).updateRow i v).det = Aᵀ.cramer v i := by
      rw [cramer_transpose_apply]
      apply det_eq_of_forall_row_eq_smul_add_const (c s) i (by simp [c, hi])
      intro j k
      by_cases hj : j = i <;> simp [hj, hi, B, c, vecMulVec_apply]
    rw [h, det_updateRow_add, updateRow_eq_self, det_updateRow_smul,
      e, ih, Finset.sum_insert hi, add_assoc, add_comm _ (u i * _)]

theorem det_add_smul_vecMulVec {S} [Monoid S] [DistribMulAction S R] [SMulCommClass S R R]
    [IsScalarTower S R R] (A : Matrix n n R) (u v : n → R) (r : S) :
    (A + r • vecMulVec u v).det = A.det + r • (v ⬝ᵥ A.adjugate *ᵥ u) := by
  rw [← vecMulVec_smul, det_add_vecMulVec, smul_dotProduct]

end Matrix
