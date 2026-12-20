module
public import OAI.NumberTheory.BSD.RADCOM.HMat.Det
public import OAI.NumberTheory.BSD.RADCOM.QMat.Rank.Space

/-!
# Inverses and pseudoinverses
-/

public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open scoped Quaternion

variable {ι κ η : Type}

namespace QMat

theorem pinv_eq_inv [Finite ι] {A : QMat ι ι} (h : IsUnit A) : A.pinv = A⁻¹ :=
  (inv_eq_of_mul_eq_one_left (isUnit_iff_isFullCol.mp h).pinv_mul_self).symm

theorem EntriesIn.inv [Finite ι] {A : QMat ι ι}
    {S : Type} [SetLike S ℍ] [SubringClass S ℍ] [StarMemClass S ℍ] [InvMemClass S ℍ]
    {s : S} (h : A.EntriesIn s) : A⁻¹.EntriesIn s := by
  by_cases hu : IsUnit A
  · rw [← pinv_eq_inv hu]; exact h.pinv
  rw [inv_eq_zero_of_not_isUnit hu]; exact entriesIn_zero _

section Product

/- A sufficient condition for the reverse product law:
the inner spaces coincide. Also a coisometry or isometry leg
(using stronger orthogonality). -/

variable {A : QMat ι κ} {B : QMat κ η}

theorem pinv_mul_of_rowProj_eq (he : A.rowProj = B.colProj) :
    (A * B).pinv = B.pinv * A.pinv := by
  have ha : A * B * (B.pinv * A.pinv) = A.colProj := by
    rw [← mul_assoc, mul_assoc A, mul_pinv_self, ← he, mul_rowProj, mul_pinv_self]
  have hb : B.pinv * A.pinv * (A * B) = B.rowProj := by
    rw [mul_assoc, ← mul_assoc A.pinv, pinv_mul_self, he, colProj_mul, pinv_mul_self]
  exact IsPinv.pinv_eq
    ⟨by rw [ha, ← mul_assoc, colProj_mul],
      by rw [hb, ← mul_assoc, rowProj_mul_pinv],
      by rw [ha, adj_colProj],
      by rw [hb, adj_rowProj]⟩

theorem pinv_mul_of_full (ha : A.IsFullCol) (hb : B.IsFullRow) :
    (A * B).pinv = B.pinv * A.pinv :=
  have := ha.finite
  pinv_mul_of_rowProj_eq ((rowProj_eq_one.mpr ha).trans (colProj_eq_one.mpr hb).symm)

/-- Left factor satisfies an isometry relation on the column space of the right factor. -/
theorem pinv_mul_of_adj_mul_mul (h : A.adj * A * B = B) :
    (A * B).pinv = B.pinv * A.adj := by
  have ha : A * B * (B.pinv * A.adj) = A * B.colProj * A.adj := by
    rw [← mul_assoc, mul_assoc A, mul_pinv_self]
  have hb : B.pinv * A.adj * (A * B) = B.rowProj := by
    rw [mul_assoc, ← mul_assoc A.adj, h, pinv_mul_self]
  apply IsPinv.pinv_eq
  constructor
  · rw [mul_assoc, hb, mul_assoc, mul_rowProj]
  · rw [hb, ← mul_assoc, rowProj_mul_pinv]
  · rw [ha, adj_mul, adj_mul, adj_colProj, adj_adj, mul_assoc]
  · rw [hb, adj_rowProj]

theorem pinv_mul_of_mul_mul_adj (h : A * B * B.adj = A) :
    (A * B).pinv = B.adj * A.pinv := by
  rw [← adj_eq_iff, ← pinv_adj, adj_mul, adj_mul, pinv_mul_of_adj_mul_mul, pinv_adj]
  rw [mul_assoc, ← adj_mul, ← adj_mul, h]

end Product

section Gram

variable (A : QMat ι κ)

theorem pinv_adj_mul_self : (A.adj * A).pinv = A.pinv * A.pinv.adj := by
  rw [pinv_mul_of_rowProj_eq (rowProj_adj _), pinv_adj]

theorem pinv_mul_adj_self : (A * A.adj).pinv = A.pinv.adj * A.pinv := by
  rw [pinv_mul_of_rowProj_eq (colProj_adj _).symm, pinv_adj]

theorem pinv_gram_left : (A.adj * A).pinv * A.adj = A.pinv := by
  rw [pinv_adj_mul_self, mul_assoc, ← adj_mul, mul_pinv_self, adj_colProj, pinv_mul_colProj]

theorem pinv_gram_right : A.adj * (A * A.adj).pinv = A.pinv := by
  rw [pinv_mul_adj_self, ← mul_assoc, ← adj_mul, pinv_mul_self, adj_rowProj, rowProj_mul_pinv]

variable {A}

theorem IsFullCol.pinv_eq [Finite κ] (h : A.IsFullCol) :
    A.pinv = (A.adj * A)⁻¹ * A.adj := by
  have hg : (A.adj * A).IsFullCol := by
    rwa [← QMat.rowSpace_eq_top, rowSpace_gram, QMat.rowSpace_eq_top]
  rw [← pinv_eq_inv hg.isUnit, pinv_gram_left]

theorem IsFullRow.pinv_eq [Finite ι] (h : A.IsFullRow) :
    A.pinv = A.adj * (A * A.adj)⁻¹ := by
  have hg : (A * A.adj).IsFullRow := by
    rwa [← QMat.colSpace_eq_top, colSpace_gram, QMat.colSpace_eq_top]
  rw [← pinv_eq_inv hg.isUnit, pinv_gram_right]

end Gram
end QMat

theorem HMat.EntriesIn.inv [Finite ι] {A : HMat ι}
    {S : Type} [SetLike S ℍ] [SubringClass S ℍ] [StarMemClass S ℍ] [InvMemClass S ℍ]
    {s : S} (h : A.EntriesIn s) : A⁻¹.EntriesIn s :=
  QMat.EntriesIn.inv h

end OAI.NumberTheory.BSD.RADCOM
