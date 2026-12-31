module

public import Mathlib.LinearAlgebra.Matrix.Rank

/-! # Rank splitting -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Curvature

variable {K : Type*} [Field K] {X : Type} [Fintype X]

lemma rank_add_le (A B : Matrix X X K) : (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add, ← Submodule.finrank_sup_add_finrank_inf_eq]
  exact le_add_right (Submodule.finrank_mono (LinearMap.range_add_le _ _))

lemma rank_sum_le {ι : Type} (t : Finset ι) (A : ι → Matrix X X K) :
    (∑ i ∈ t, A i).rank ≤ ∑ i ∈ t, (A i).rank := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert _ _ h ih =>
    rw [Finset.sum_insert h, Finset.sum_insert h]
    exact (rank_add_le ..).trans (Nat.add_le_add_left ih _)

lemma rank_smul_le (a : K) (A : Matrix X X K) :
    (a • A).rank ≤ A.rank := by
  classical
  simpa using Matrix.rank_mul_le_right (a • (1 : Matrix X X K)) A

private lemma rank_pair (A B C : Matrix X X K) (h : A * B * C = 0) :
    (A * B).rank + (B * C).rank ≤ B.rank := by
  let f := A.mulVecLin.comp B.mulVecLin.range.subtype
  unfold Matrix.rank
  rw [← f.finrank_range_add_finrank_ker]
  apply add_le_add
  · apply Submodule.finrank_mono
    rintro _ ⟨x,rfl⟩
    exact ⟨⟨_, x, rfl⟩, by rw [Matrix.mulVecLin_mul]; rfl⟩
  · let D := f.ker.map B.mulVecLin.range.subtype
    have le : (B*C).mulVecLin.range ≤ D := by
      rintro _ ⟨x,rfl⟩
      rw [Matrix.mulVecLin_mul]
      refine ⟨⟨_, C.mulVecLin x, rfl⟩, LinearMap.mem_ker.mpr ?_, rfl⟩
      change (A.mulVecLin.comp B.mulVecLin |>.comp C.mulVecLin) x = _
      rw [← Matrix.mulVecLin_mul, ← Matrix.mulVecLin_mul, h]
      simp
    exact (Submodule.finrank_mono le).trans (Submodule.finrank_map_le _ _)

lemma rank_pm_le [DecidableEq X] (A P : Matrix X X K) (hc : P * A = A * P)
    (hp : P * P = 1) :
    (A * (1 + P)).rank + (A * (1 - P)).rank ≤ A.rank := by
  have eq : A * (1 + P) = (1 + P) * A := by rw [mul_add, add_mul, one_mul, mul_one, hc]
  rw [eq]
  apply rank_pair
  rw [← eq, mul_assoc, add_mul, one_mul, mul_sub P, mul_one, hp,
    sub_add_sub_cancel, sub_self, mul_zero]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Curvature
