module
public import OAI.NumberTheory.BSD.RADCOM.HMat.Schur
import OAI.NumberTheory.BSD.RADCOM.HMat.Tactic

/-!
# Rank-one updates

Sherman–Morrison; exact positivity threshold; update of a Schur complement.
Determinant updates will be separate.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open scoped Quaternion

namespace HMat

variable {ι κ : Type}

theorem quad_mat (A : HMat ι) (x : QCol ι) :
    x.adj * A.mat * x = A.quad x • 1 :=
  QMat.hermitian_unit (by simp [QMat.mul_assoc])

variable [Finite ι] {A : HMat ι} {x : QCol ι} {t : ℝ}

theorem update_mul_inv_x (h : IsUnit A.mat) (x : QCol ι) (t : ℝ) :
    (A + t • x.cov).mat * (A⁻¹.mat * x) = (1 + t * A⁻¹.quad x) • x := by
  have hi : A.mat * A⁻¹.mat = 1 := QMat.mul_inv h
  hmat [hi, quad_mat A⁻¹ x]

theorem mul_update_inv_candidate (h : IsUnit A.mat) (hd : 1 + t * A⁻¹.quad x ≠ 0) :
    (A + t • x.cov).mat *
      (A⁻¹ - (t / (1 + t * A⁻¹.quad x)) • (A⁻¹.mat * x).cov).mat = 1 := by
  have hi : A.mat * A⁻¹.mat = 1 := QMat.mul_inv h
  hmat [hi, hd, update_mul_inv_x h x t, quad_mat A⁻¹ x]

theorem isUnit_update_iff (h : IsUnit A.mat) :
    IsUnit (A + t • x.cov).mat ↔ 1 + t * A⁻¹.quad x ≠ 0 := by
  constructor
  · intro h' e
    have hk := update_mul_inv_x h x t
    rw [e, zero_smul] at hk
    have hk' := QMat.isUnit_iff_isFullCol.mp h' _ hk
    rw [mat_inv] at hk'
    have hx := QMat.isUnit_iff_isFullCol.mp (QMat.isUnit_inv h) _ hk'
    simp [hx] at e
  · exact fun hd => QMat.isUnit_of_mul_eq_one (mul_update_inv_candidate h hd)

theorem inv_update (h : IsUnit A.mat) (hd : 1 + t * A⁻¹.quad x ≠ 0) :
    (A + t • x.cov)⁻¹ =
      A⁻¹ - (t / (1 + t * A⁻¹.quad x)) • (A⁻¹.mat * x).cov :=
  ext (QMat.inv_eq_of_mul_eq_one (mul_update_inv_candidate h hd))

section Swap
variable [Finite κ]

theorem select_sumComm_block (A : HMat ι) (B : QMat ι κ) (C : HMat κ) :
    (A.block B C).select (Equiv.sumComm κ ι) = C.block B.adj A := by
  hmat

theorem block_nonneg_swap (A : HMat ι) (B : QMat ι κ) (C : HMat κ) :
    0 ≤ A.block B C ↔ 0 ≤ C.block B.adj A := by
  constructor
  · intro h
    rw [← select_sumComm_block]; exact select_nonneg h _
  · intro h
    have h' := select_nonneg h (Equiv.sumComm ι κ)
    rwa [select_sumComm_block, QMat.adj_adj] at h'

end Swap

theorem inv_scalar_of_ne_zero {c : ℝ} (hc : c ≠ 0) :
    (scalar c)⁻¹ = scalar c⁻¹ := by
  apply ext
  rw [mat_inv]
  apply QMat.inv_eq_of_mul_eq_one
  hmat [hc]

theorem nonneg_update_iff (h : A.PosDef) :
    0 ≤ A + t • x.cov ↔ 0 ≤ 1 + t * A⁻¹.quad x := by
  rcases lt_or_ge t 0 with ht | ht
  · have hc : 0 < (-t)⁻¹ := inv_pos.mpr (neg_pos.mpr ht)
    have hs : (scalar (-t)⁻¹).PosDef := posDef_scalar.mpr hc
    have e := aug_nonneg_iff h x (-t)⁻¹
    rw [aug, block_nonneg_swap, block_nonneg_iff hs, schur, inv_scalar_of_ne_zero hc.ne',
      inv_inv, scalar_pull, QMat.sq_adj, neg_smul, sub_neg_eq_add] at e
    rw [e, ← one_div, le_div_iff₀ (neg_pos.mpr ht)]
    constructor <;> intro h' <;> linarith only [h']
  · exact iff_of_true (add_nonneg h.nonneg (smul_nonneg ht (QMat.cov_nonneg _)))
      (add_nonneg zero_le_one (mul_nonneg ht (quad_nonneg h.inv.nonneg _)))

theorem posDef_update_iff (h : A.PosDef) :
    (A + t • x.cov).PosDef ↔ 0 < 1 + t * A⁻¹.quad x := by
  rw [posDef_iff_nonneg_and_isUnit, nonneg_update_iff h,
    isUnit_update_iff h.isUnit, ne_comm, ← lt_iff_le_and_ne]

theorem schur_update (h : IsUnit A.mat) (hd : 1 + t * A⁻¹.quad x ≠ 0)
    (B : QMat ι κ) (C : HMat κ) (y : QCol κ) :
    (A + t • x.cov).schur (B + t • (x * y.adj)) (C + t • y.cov) =
      A.schur B C + (t / (1 + t * A⁻¹.quad x)) •
        (y - B.adj * A⁻¹.mat * x).cov := by
  rw [schur, schur, inv_update h hd]
  hmat [hd, quad_mat A⁻¹ x]

theorem nonneg_add_smul_sq_iff (h : A.PosDef) (v : QRow ι) :
    0 ≤ A + t • v.sq ↔ 0 ≤ 1 + t * A⁻¹.quad v.adj := by
  rw [← QMat.cov_adj, nonneg_update_iff h]

theorem posDef_add_smul_sq_iff (h : A.PosDef) (v : QRow ι) :
    (A + t • v.sq).PosDef ↔ 0 < 1 + t * A⁻¹.quad v.adj := by
  rw [← QMat.cov_adj, posDef_update_iff h]

end HMat
end OAI.NumberTheory.BSD.RADCOM
