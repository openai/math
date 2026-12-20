module
public import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.Defs
import OAI.NumberTheory.BSD.RADCOM.C06.QGram.Rows

/-!
# The quaternionic deficit as a quadratic form
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C13.Conservation

open scoped Quaternion
open QMat

variable {i j : ℕ} {s : Finset ℕ}

theorem deficit_eq (H : HMat ℕ) (i j) (q : ℍ) :
    deficit H i j q = H.quad (unitRow i - QMat.scalar q * unitRow j).adj := by
  rw [← H.rowPair_self_re]
  simp only [HMat.rowPair_sub_left,HMat.rowPair_sub_right,HMat.rowPair_scalar_mul_left,
    HMat.rowPair_scalar_mul_right,HMat.rowPair_unitRow]
  rw [← H.coe_diagonal i, ← H.coe_diagonal j]

  rw [← H.star_apply i j, deficit,
    Quaternion.re_sub, Quaternion.re_sub, ← Quaternion.inner_def, ← Quaternion.inner_def,
    inner_sub_left]
  have : q * (H.diagonal j : ℍ) = H.diagonal j • q := by
    rw [Algebra.smul_def, Algebra.commutes]
    rfl
  rw [this, real_inner_smul_left, real_inner_self_eq_norm_sq,
    real_inner_comm q, Quaternion.re_coe]
  ring

variable {H K : HMat ℕ} {q : ℍ}

theorem deficit_mono (h : H ≤ K) (i j q) :
    deficit H i j q ≤ deficit K i j q := by rw [deficit_eq,deficit_eq]; exact h _

theorem deficit_smul (r : ℝ) (H : HMat ℕ) (i j q) :
    deficit (r • H) i j q = r * deficit H i j q := by
  rw [deficit_eq,deficit_eq,HMat.smul_quad]

theorem diagonal_onSet (H : HMat ℕ) (hi : i ∈ s) :
    (H.onSet s).diagonal i = H.diagonal i := by
  simp [HMat.diagonal,HMat.onSet_apply,hi]

theorem deficit_onSet (H : HMat ℕ) (hi : i ∈ s) (hj : j ∈ s) (q) :
    deficit (H.onSet s) i j q = deficit H i j q := by
  rw [deficit, diagonal_onSet _ hi, diagonal_onSet _ hj,HMat.onSet_apply, ite_eq_left ⟨hi,hj⟩, deficit]

variable {r ε : ℝ} {a w : ℚ}

theorem CellCal.smul (h : CellCal i j ε q a w r H K) {c : ℝ} (hc : 0 ≤ c) :
    CellCal i j ε q a w (c*r) (c • H) (c • K) where
  rank := by rw [h.rank,HMat.diagonal_smul,HMat.diagonal_smul]; ring
  bound := by
    rw [deficit_smul,HMat.diagonal_smul,mul_left_comm (ε^2)]
    exact mul_le_mul_of_nonneg_left h.bound hc

theorem CellCal.of_onSet (h : CellCal i j ε q a w r (H.onSet s) (K.onSet s))
    (hi : i ∈ s) (hj : j ∈ s) : CellCal i j ε q a w r H K where
  rank := by simpa only [diagonal_onSet _ hi, diagonal_onSet _ hj] using h.rank
  bound := by simpa only [deficit_onSet _ hi hj, diagonal_onSet _ hj] using h.bound

end OAI.NumberTheory.BSD.RADCOM.C13.Conservation
