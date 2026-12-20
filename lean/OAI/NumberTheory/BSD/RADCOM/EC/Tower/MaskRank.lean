module
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Mask
public import OAI.NumberTheory.BSD.RADCOM.QMat.Rank.Dimension

/-!
# Masking and rank

Masks restrict row/column spaces; disjointness of row spaces via disjoint masks.
The Moore–Penrose inverse respects a mask decomposition.
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM

open scoped Quaternion
variable {ι κ γ C S : Type}

namespace QMat

section

variable {A : QMat ι κ} {B : QMat γ κ}

/-- Any row containment remains true after masking the column set on both sides. -/
theorem RowLE.colsOn (h : A.RowLE B) (s : Set κ) : (A.colsOn s).RowLE (B.colsOn s) := by
  obtain ⟨M,rfl⟩ := h
  rw [colsOn_mul]
  exact mul_rowLE ..

theorem RowLE.colsOn_eq (h : A.RowLE B) {s : Set κ} (he : B.colsOn s = B) :
    A.colsOn s = A := by
  obtain ⟨M,rfl⟩ := h
  rw [colsOn_mul, he]

theorem RowLE.colsOn_zero (h : A.RowLE B) {s : Set κ} (he : B.colsOn s = 0) :
    A.colsOn s = 0 := by
  obtain ⟨M,rfl⟩ := h
  rw [colsOn_mul, he, mul_zero]

theorem RowLE.rowsOn (h : A.RowLE B) (s : Set ι) : (A.rowsOn s).RowLE B := by
  obtain ⟨M,rfl⟩ := h
  rw [rowsOn_mul]
  exact mul_rowLE ..

@[simp] theorem rowsOn_rowLE (A : QMat ι κ) (s : Set ι) : (A.rowsOn s).RowLE A :=
  (RowLE.refl A).rowsOn s

theorem disjoint_rowSpace_of_colsOn {s : Set κ}
    (hA : A.colsOn s = A) (hB : B.colsOn s = 0) :
    Disjoint A.rowSpace B.rowSpace := by
  refine Submodule.disjoint_def.mpr ?_
  intro v hva hvb
  exact ((rowLE_iff_mem.mpr hva).colsOn_eq hA).symm.trans
    ((rowLE_iff_mem.mpr hvb).colsOn_zero hB)

theorem disjoint_rowSpace_colsOn {s t : Set κ} (A : QMat ι κ) (B : QMat γ κ)
    (hd : Disjoint s t) :
    Disjoint (A.colsOn s).rowSpace (B.colsOn t).rowSpace :=
  disjoint_rowSpace_of_colsOn (colsOn_idem ..)
    (by rw [colsOn_colsOn, Set.disjoint_iff_inter_eq_empty.mp hd.symm, colsOn_empty])

end

section

variable {A : QMat ι κ} {B : QMat ι γ}

theorem ColLE.rowsOn (h : A.ColLE B) (s : Set ι) : (A.rowsOn s).ColLE (B.rowsOn s) := by
  obtain ⟨M,rfl⟩ := h
  rw [rowsOn_mul]
  exact mul_colLE ..

theorem ColLE.rowsOn_eq (h : A.ColLE B) {s : Set ι} (he : B.rowsOn s = B) :
    A.rowsOn s = A := by
  obtain ⟨M,rfl⟩ := h
  rw [rowsOn_mul, he]

theorem ColLE.rowsOn_zero (h : A.ColLE B) {s : Set ι} (he : B.rowsOn s = 0) :
    A.rowsOn s = 0 := by
  obtain ⟨M,rfl⟩ := h
  rw [rowsOn_mul, he, zero_mul]

theorem ColLE.colsOn (h : A.ColLE B) (s : Set κ) : (A.colsOn s).ColLE B := by
  obtain ⟨M,rfl⟩ := h
  rw [colsOn_mul]
  exact mul_colLE ..

@[simp] theorem colsOn_colLE (A : QMat ι κ) (s : Set κ) : (A.colsOn s).ColLE A :=
  (ColLE.refl A).colsOn s

theorem disjoint_colSpace_of_rowsOn {s : Set ι}
    (hA : A.rowsOn s = A) (hB : B.rowsOn s = 0) :
    Disjoint A.colSpace B.colSpace := by
  refine Submodule.disjoint_def.mpr ?_
  intro v hva hvb
  exact ((colLE_iff_mem.mpr hva).rowsOn_eq hA).symm.trans
    ((colLE_iff_mem.mpr hvb).rowsOn_zero hB)

theorem disjoint_colSpace_rowsOn {s t : Set ι} (A : QMat ι κ) (B : QMat ι γ)
    (hd : Disjoint s t) :
    Disjoint (A.rowsOn s).colSpace (B.rowsOn t).colSpace :=
  disjoint_colSpace_of_rowsOn (rowsOn_idem ..)
    (by rw [rowsOn_rowsOn, Set.disjoint_iff_inter_eq_empty.mp hd.symm, rowsOn_empty])

end

theorem rank_rowsOn_le (A : QMat ι κ) (s : Set ι) : (A.rowsOn s).rank ≤ A.rank :=
  (rowsOn_rowLE ..).rank_le

theorem rank_colsOn_le (A : QMat ι κ) (t : Set κ) : (A.colsOn t).rank ≤ A.rank :=
  (colsOn_colLE ..).rank_le

section Blocks

variable {A : QMat ι κ} {s : Set ι} {t : Set κ}

theorem blocks_rowProj (h : A.rowsOn s = A.colsOn t) :
    A.rowProj.rowsOn t = A.rowProj.colsOn t := by
  have h₁ : (A.rowProj.colsOn t).RowLE A := by
    rw [rowProj, colsOn_mul, ← h]
    exact (rowsOn_rowLE ..).mul_left _
  have h₂ : A.rowProj.rowsOn t = A.rowProj * A.rowProj.rowsOn t := by
    simpa using (congrArg adj h₁.mul_rowProj).symm
  rw [h₂, mul_rowsOn, h₁.mul_rowProj]

theorem blocks_colProj (h : A.rowsOn s = A.colsOn t) :
    A.colProj.rowsOn s = A.colProj.colsOn s := by
  rw [← rowProj_adj]
  apply blocks_rowProj (s := t)
  rw [← adj_colsOn, ← adj_rowsOn, h]

theorem blocks_pinv (h : A.rowsOn s = A.colsOn t) :
    A.pinv.rowsOn t = A.pinv.colsOn s := by
  calc
    _ = A.rowProj.rowsOn t * A.pinv := by rw [← rowsOn_mul, rowProj_mul_pinv]
    _ = A.pinv * A.rowsOn s * A.pinv := by rw [blocks_rowProj h, rowProj, colsOn_mul, h]
    _ = A.pinv * A.colProj.colsOn s := by rw [mul_assoc, ← rowsOn_mul, mul_pinv_self,
        blocks_colProj h]
    _ = _ := by rw [← colsOn_mul, pinv_mul_colProj]

theorem rowsOn_mul_rowsOn (h : A.rowsOn s = A.colsOn t) (B : QMat κ γ) :
    A.rowsOn s * B.rowsOn t = (A * B).rowsOn s := by
  rw [rowsOn_mul, mul_rowsOn, h, colsOn_idem]

theorem rowsOn_mul₃ (h : A.rowsOn s = A.colsOn t) {B : QMat κ γ}
    {u : Set γ} (hb : B.rowsOn t = B.colsOn u) {δ} (D : QMat γ δ) :
    A.rowsOn s * B.rowsOn t * D.rowsOn u = (A * B * D).rowsOn s := by
  rw [mul_assoc, rowsOn_mul_rowsOn hb, rowsOn_mul_rowsOn h, mul_assoc]

theorem pinv_rowsOn (h : A.rowsOn s = A.colsOn t) :
    (A.rowsOn s).pinv = A.pinv.rowsOn t :=
  IsPinv.pinv_eq {
    aba := by rw [rowsOn_mul₃ h (blocks_pinv h), mul_pinv_mul]
    bab := by rw [rowsOn_mul₃ (blocks_pinv h) h, pinv_mul_pinv]
    adj_ab := by rw [rowsOn_mul_rowsOn h, mul_pinv_self, adj_rowsOn, adj_colProj,
      blocks_colProj h]
    adj_ba := by rw [rowsOn_mul_rowsOn (blocks_pinv h), pinv_mul_self, adj_rowsOn, adj_rowProj,
      blocks_rowProj h]
  }

theorem rowProj_rowsOn (h : A.rowsOn s = A.colsOn t) :
    (A.rowsOn s).rowProj = A.rowProj.rowsOn t := by
  rw [rowProj, rowProj, pinv_rowsOn h, rowsOn_mul_rowsOn (blocks_pinv h)]

theorem colProj_rowsOn (h : A.rowsOn s = A.colsOn t) :
    (A.rowsOn s).colProj = A.colProj.rowsOn s := by
  rw [colProj, colProj, pinv_rowsOn h, rowsOn_mul_rowsOn h]

theorem rank_rowsOn_add_rank_rowsOn_compl (h : A.rowsOn s = A.colsOn t) :
    (A.rowsOn s).rank + (A.rowsOn sᶜ).rank = A.rank := by
  have hh : A.rowsOn sᶜ = A.colsOn tᶜ := by
    apply add_left_cancel (a := A.rowsOn s)
    rw [rowsOn_add_rowsOn_compl, h, colsOn_add_colsOn_compl]
  apply Nat.cast_injective (R := ℝ)
  rw [Nat.cast_add, ← tr_colProj, ← tr_colProj, ← tr_colProj, colProj_rowsOn h,
    colProj_rowsOn hh, ← tr_add, rowsOn_add_rowsOn_compl]

end Blocks

theorem Graded.sum_rank_rowsOn [SetLike S ℍ] [Fintype C]
    {A : QMat ι κ} {K : C → S} {c : ι → C} {d : κ → C} (h : A.Graded K c d) :
    ∑ a, (A.rowsOn (c ⁻¹' {a})).rank = A.rank := by
  apply Nat.cast_injective (R := ℝ)
  simp_rw [Nat.cast_sum, ← tr_colProj, colProj_rowsOn (h.rowsOn_eq_colsOn _)]
  rw [← tr_sum, sum_rowsOn]

theorem Colored.pinv {A : QMat ι κ} {c : ι → C} {d : κ → C} (h : A.Colored c d) :
    A.pinv.Colored d c :=
  colored_iff_masks.mpr fun _ => blocks_pinv (colored_iff_masks.mp h _)

end QMat

namespace HMat

theorem colsOn_eq_of_rowLE {A : HMat ι} {s : Set ι} (hA : A.onSet s = A)
    {B : QMat κ ι} (h : B.RowLE A.mat) :
    B.colsOn s = B :=
  h.colsOn_eq ((onSet_eq_self_iff_colsOn ..).mp hA)

theorem onSet_eq_of_rowLE {A : HMat ι} {s : Set ι} (hA : A.onSet s = A)
    {B : HMat ι} (h : B.mat.RowLE A.mat) :
    B.onSet s = B :=
  (onSet_eq_self_iff_colsOn ..).mpr (colsOn_eq_of_rowLE hA h)

theorem disjoint_rowSpace_onSet (A B : HMat ι) {s t : Set ι} (hd : Disjoint s t) :
    Disjoint (A.onSet s).mat.rowSpace (B.onSet t).mat.rowSpace :=
  QMat.disjoint_rowSpace_colsOn _ _ hd

theorem rank_onSet_le (A : HMat ι) (s : Set ι) : (A.onSet s).mat.rank ≤ A.mat.rank :=
  (QMat.rank_colsOn_le ..).trans (QMat.rank_rowsOn_le ..)

variable [SetLike S ℍ] {A : HMat ι} {K : C → S} {c : ι → C}

theorem Graded.onSet_rowLE (hA : A.Graded K c) (s : Set C) :
    (A.onSet (c ⁻¹' s)).mat.RowLE A.mat := by
  rw [hA.onSet_eq_rowsOn]
  exact QMat.rowsOn_rowLE ..

theorem Graded.colsOn_rowLE (hA : A.Graded K c) {B : QMat κ ι}
    (h : B.RowLE A.mat) (s : Set C) :
    (B.colsOn (c ⁻¹' s)).RowLE (A.onSet (c ⁻¹' s)).mat := by
  rw [hA.onSet_eq_colsOn]; exact h.colsOn _

theorem Graded.rowLE_onSet (hA : A.Graded K c) {B : HMat ι}
    (h : B.mat.RowLE A.mat) (s : Set C) :
    (B.onSet (c ⁻¹' s)).mat.RowLE (A.onSet (c ⁻¹' s)).mat := by
  rw [mat_onSet, QMat.colsOn_rowsOn]
  exact (hA.colsOn_rowLE h s).rowsOn _

theorem Graded.sum_rank_onSet [Fintype C] (hA : A.Graded K c) :
    ∑ a, (A.onSet (c ⁻¹' {a})).mat.rank = A.mat.rank := by
  simp_rw [hA.onSet_eq_rowsOn]
  exact QMat.Graded.sum_rank_rowsOn hA

end HMat

end OAI.NumberTheory.BSD.RADCOM
