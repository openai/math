
module
public import OAI.NumberTheory.BSD.C09.Quaternion.Defs
import OAI.NumberTheory.BSD.C09.Quaternion.Basic
import Mathlib.Tactic.Module

set_option autoImplicit false
open scoped Quaternion Matrix

namespace OAI.NumberTheory.BSD.C10

variable {A F : Type} [Fintype A] [DecidableEq A] [Fintype F]

private theorem raise (X : QHerm A) (Y : QHerm F)
    (B D : Matrix A F ℍ) {s : ℝ} (hs : 0 < s) :
    X.block B Y ≤
      (X + s • 1).block (B + D) (Y + ((s⁻¹ • (1 : QHerm A)).cong Dᴴ)) := by
  have h : 0 ≤ s⁻¹ • (1 : QHerm A) := smul_nonneg (inv_nonneg.mpr hs.le) zero_le_one
  have hg := QHerm.cong_nonneg h
    (Matrix.fromRows (s • (1 : Matrix A A ℍ)) Dᴴ)
  refine (le_add_of_nonneg_right hg).trans_eq ?_
  apply QHerm.ext
  simp only [QHerm.add_m, QHerm.block_m, QHerm.cong_m, QHerm.smul_m, QHerm.one_m,
    Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose, Matrix.conjTranspose_smul,
    star_trivial, Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose]
  rw [Matrix.fromRows_mul, Matrix.fromRows_mul_fromCols]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.one_mul,
    smul_smul, mul_inv_cancel₀ hs.ne', inv_mul_cancel₀ hs.ne', one_smul,
    Matrix.conjTranspose_add]
  ext (i|i) (j|j) : 1 <;> rfl

/-- Two covariances on old anchors A and fresh anchors F have the same
diagonal blocks, and cross block agrees against a particular fresh column.
They admit a common upper majorant bloating the old block arbitrarily
little, without changing variance of that column. -/
public theorem exists_joint_upper (X : QHerm A) (Y : QHerm F)
    {B C : Matrix A F ℍ} {q : QCol F}
    (h : B * q = C * q) {s : ℝ} (hs : 0 < s) :
    ∃ Z : QHerm (A ⊕ F), X.block B Y ≤ Z ∧ X.block C Y ≤ Z ∧
      Z.submatrix Sum.inl = X + s • 1 ∧
      (Z.submatrix Sum.inr).eval q = Y.eval q := by
  let D := (2⁻¹ : ℝ) • (C - B)
  have hD : D * q = 0 := by
    rw [Matrix.smul_mul, Matrix.sub_mul, h, sub_self, smul_zero]
  refine ⟨_, raise X Y B D hs, ?_, rfl, ?_⟩
  · refine (raise X Y C (-D) hs).trans_eq ?_
    rw [show C + -D = B + D by dsimp only [D]; module]
    apply QHerm.ext
    simp
  · change (Y + ((s⁻¹ • (1 : QHerm A)).cong Dᴴ)).eval q = _
    rw [QHerm.eval_add, QHerm.eval_cong, Matrix.conjTranspose_conjTranspose,
      hD, QHerm.eval_zero_vec, add_zero]

end OAI.NumberTheory.BSD.C10
