module
public import OAI.NumberTheory.BSD.RADCOM.C13.MixedBasic
public import OAI.NumberTheory.BSD.RADCOM.C13.MarkerWidth
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.DiagPart

/-!
# Positive diagonal markers and mixed domains
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM
open HMat QMat Finset Function

section Generic

variable {ι : Type*} [Fintype ι]

theorem diagWidth_isDiag (y : ι → ℕ) (a : ι → ℚ) : (diagWidth y a).Diagonal := by
  apply Diagonal.sum
  intro i _
  rw [sq_unitRow, ← Rat.cast_smul_eq_qsmul ℝ]
  exact (Diagonal.diagId _).smul _

theorem diagWidth_width (y : ι → ℕ) (a : ι → ℚ) :
    (diagWidth y a).Width (univ.image y) := by
  apply Width.sum
  intro i _
  rw [sq_unitRow]
  exact ((Width.diagId _).rat_smul _).mono (singleton_subset_iff.mpr (mem_image_of_mem _ (mem_univ _)))

variable {y : ι → ℕ}

theorem diagonal_diagWidth (hy : Injective y) (a : ι → ℚ) (i : ι) :
    (diagWidth y a).diagonal (y i) = a i := by
  classical
  simp only [diagWidth, sq_unitRow, ← Rat.cast_smul_eq_qsmul ℝ,
    diagonal_sum, diagonal_smul, diagonal_diagId]
  simp [hy.eq_iff]

theorem diagWidth_const (hy : Injective y) (q : ℚ) :
    diagWidth y (fun _ => q) = q • HMat.diagId (univ.image y) := by
  rw [diagWidth, ← smul_sum, HMat.diagId_eq_sum, sum_image hy.injOn]
  simp [sq_unitRow, cov_unitCol]

theorem diagWidth_mono (y : ι → ℕ) : Monotone (diagWidth y) :=
  fun _ _ hab => sum_le_sum fun i _ =>
    smul_le_smul_of_nonneg_right (hab i) (sq_nonneg _)

theorem diagWidth_nonneg (y : ι → ℕ) {a : ι → ℚ} (ha : ∀ i, 0 ≤ a i) :
    0 ≤ diagWidth y a :=
  (diagWidth_zero y).ge.trans (diagWidth_mono y ha)

theorem diagWidth_le_iff (hy : Injective y) {a b : ι → ℚ} :
    diagWidth y a ≤ diagWidth y b ↔ a ≤ b := by
  refine ⟨fun h i => ?_, fun hab => diagWidth_mono _ hab⟩
  have := diagonal_mono h (y i)
  rwa [diagonal_diagWidth hy, diagonal_diagWidth hy, Rat.cast_le] at this

theorem diagWidth_injective (hy : Injective y) : Injective (diagWidth y) :=
  fun _ _ he => le_antisymm ((diagWidth_le_iff hy).mp he.le) ((diagWidth_le_iff hy).mp he.ge)

private theorem exists_lower {a : ι → ℚ} (ha : ∀ i, 0 < a i) :
    ∃ q : ℚ, 0 < q ∧ ∀ i, q ≤ a i := by
  cases isEmpty_or_nonempty ι
  · exact ⟨1, one_pos, isEmptyElim⟩
  · obtain ⟨i, hi⟩ := Finite.exists_min a
    exact ⟨_, ha i, hi⟩

theorem posDefOn_diagWidth (hy : Injective y) {a : ι → ℚ} :
    (diagWidth y a).PosDefOn (univ.image y) ↔ ∀ i, 0 < a i := by
  constructor
  · intro h i
    have := h.diagonal_pos (mem_image_of_mem y (mem_univ i))
    rwa [diagonal_diagWidth hy, Rat.cast_pos] at this
  · intro ha
    obtain ⟨q, hq, h⟩ := exists_lower ha
    apply ((posDefOn_diagId _).rat_smul hq).of_le
    rw [← diagWidth_const hy]
    exact diagWidth_mono _ h

theorem diagWidth_mem (hy : Injective y) {a b : ι → ℚ} {u : Finset ℕ} :
    diagWidth y a ∈ mixedDom (univ.image y) u (diagWidth y b) ↔ ∀ i, b i < a i := by
  rw [mem_mixedDom, and_iff_right ((diagWidth_width y a).mono subset_union_left),
    ← diagWidth_sub, posDefOn_diagWidth hy]
  simp only [Pi.sub_apply, sub_pos]

theorem diagWidth_mem_zero (hy : Injective y) {a : ι → ℚ} {u : Finset ℕ} :
    diagWidth y a ∈ mixedDom (univ.image y) u 0 ↔ ∀ i, 0 < a i := by
  rw [← diagWidth_zero y, diagWidth_mem hy]
  rfl

theorem ray_center {i j : ℕ} (hc : color i = color j) (t : ℚ) :
    (unitRow i - t • unitRow j).Ray (color i) := by
  apply (QMat.Graded.unitRow i).sub
  rw [hc]
  exact (QMat.Graded.unitRow _).rat_smul _

theorem cols_center {i j : ℕ} {s : Finset ℕ} (hi : i ∈ s) (hj : j ∈ s) (t : ℚ) :
    (unitRow i - t • unitRow j).Cols s := by
  rw [← Rat.cast_smul_eq_qsmul ℝ]
  exact (cols_unitRow hi).sub ((cols_unitRow hj).smul _)

theorem centerWidth_width {r : ι → ℕ} {s : Finset ℕ}
    (hy : ∀ i, y i ∈ s) (hr : ∀ i, r i ∈ s) (hc : ∀ i, color (y i) = color (r i))
    (a t : ι → ℚ) : (centerWidth y r a t).Width s :=
  Width.sum fun i _ =>
    ((ray_center (hc i) _).width (cols_center (hy i) (hr i) _)).rat_smul _

theorem centerWidth_mono (y r : ι → ℕ) (t : ι → ℚ) :
    Monotone (fun a => centerWidth y r a t) :=
  fun _ _ hab => sum_le_sum fun i _ =>
    smul_le_smul_of_nonneg_right (hab i) (sq_nonneg _)

theorem centerWidth_nonneg (y r : ι → ℕ) {a : ι → ℚ} (ha : ∀ i, 0 ≤ a i) (t : ι → ℚ) :
    0 ≤ centerWidth y r a t :=
  (centerWidth_zero_left ..).ge.trans (centerWidth_mono y r t ha)

theorem mixedDom.mem_of_onSet {m u : Finset ℕ} {A B T : HMat ℕ}
    (ha : A.Width (m ∪ u)) (he : A.onSet m = B) :
    A ∈ mixedDom m u T ↔ B ∈ mixedDom m u T := by
  cases he
  exact ⟨fun h => mixedDom.onSet_markers h _, fun h =>
    mixedDom.change h ha (onSet_idem ..).symm⟩

theorem centerWidth_mem (hy : Injective y) {r : ι → ℕ} {u : Finset ℕ}
    (hd : Disjoint (univ.image y) u) (hr : ∀ i, r i ∈ u) (hc : ∀ i, color (y i) = color (r i))
    {a b t : ι → ℚ} :
    centerWidth y r a t ∈ mixedDom (univ.image y) u (diagWidth y b) ↔ ∀ i, b i < a i := by
  rw [← diagWidth_mem (u := u) hy]
  have hy' : ∀ i, y i ∈ univ.image y := fun i => mem_image_of_mem _ (mem_univ i)
  exact mixedDom.mem_of_onSet
    (centerWidth_width (fun i => subset_union_left (hy' i)) (fun i => subset_union_right (hr i)) hc _ _)
    (centerWidth_onSet _ _ _ _ _ hy' fun i => disjoint_right.mp hd (hr i))

theorem centerWidth_mem_zero (hy : Injective y) {r : ι → ℕ} {u : Finset ℕ}
    (hd : Disjoint (univ.image y) u) (hr : ∀ i, r i ∈ u) (hc : ∀ i, color (y i) = color (r i))
    {a t : ι → ℚ} :
    centerWidth y r a t ∈ mixedDom (univ.image y) u 0 ↔ ∀ i, 0 < a i := by
  rw [← diagWidth_zero y, centerWidth_mem hy hd hr hc]
  rfl

end Generic

namespace C13.Marks

variable {d : ℕ} (M : Marks d)

theorem diag_isDiag (a w) : (M.diag a w).Diagonal :=
  (diagWidth_isDiag ..).add (diagWidth_isDiag ..)

theorem width_diag (a w) : (M.diag a w).Width M.markers :=
  ((diagWidth_width ..).mono subset_union_left).add
    ((diagWidth_width ..).mono subset_union_right)

theorem width_tail (ta tw) : (M.tail ta tw).Width M.markers := M.width_diag ..

theorem width_diag_all (a w) : (M.diag a w).Width M.all :=
  (M.width_diag a w).mono M.markers_subset_all

theorem width_tail_all (ta tw) : (M.tail ta tw).Width M.all := M.width_diag_all ..

@[simp] theorem tail_zero : M.tail 0 0 = 0 := M.diag_zero

theorem diag_mono {a w a' w'} (ha : a ≤ a') (hw : w ≤ w') :
    M.diag a w ≤ M.diag a' w' :=
  add_le_add (diagWidth_mono _ ha) (diagWidth_mono _ hw)

theorem tail_mono {ta tw ta' tw' : ℚ} (ha : ta ≤ ta') (hw : tw ≤ tw') :
    M.tail ta tw ≤ M.tail ta' tw' :=
  M.diag_mono (fun _ => ha) (fun _ => hw)

theorem center_mono (t) {a w a' w'} (ha : a ≤ a') (hw : w ≤ w') :
    M.center a w t ≤ M.center a' w' t :=
  add_le_add (centerWidth_mono _ _ _ ha) (centerWidth_mono _ _ _ hw)

theorem center_nonneg {a w : Fin d → ℚ} (ha : ∀ i, 0 ≤ a i) (hw : ∀ i, 0 ≤ w i) (t) :
    0 ≤ M.center a w t :=
  add_nonneg (centerWidth_nonneg _ _ ha _) (centerWidth_nonneg _ _ hw _)

theorem dom_anti {ta tw ta' tw' : ℚ} (ha : ta ≤ ta') (hw : tw ≤ tw') :
    M.dom ta' tw' ⊆ M.dom ta tw :=
  mixedDom.antitone _ _ (M.tail_mono ha hw)

theorem mem_dom {ta tw : ℚ} {A : HMat ℕ} :
    A ∈ M.dom ta tw ↔ A.Width M.all ∧ (A - M.tail ta tw).PosDefOn M.markers := Iff.rfl

namespace Valid

variable {M} (h : M.Valid)
include h

theorem onSet_diag_Ys (a w) :
    (M.diag a w).onSet M.Ys = diagWidth M.Y a := by
  erw [diag, onSet_add, (diagWidth_width ..).on.onSet_eq,
    (diagWidth_width ..).on.onSet_eq_zero h.yz.symm, add_zero]

theorem onSet_diag_Zs (a w) :
    (M.diag a w).onSet M.Zs = diagWidth M.Z w := by
  erw [diag, onSet_add, (diagWidth_width ..).on.onSet_eq_zero h.yz,
    (diagWidth_width ..).on.onSet_eq, zero_add]

theorem diagonal_diag_Y (a w) (i) :
    (M.diag a w).diagonal (M.Y i) = a i := by
  rw [diag, diagonal_add, diagonal_diagWidth h.y,
    (diagWidth_width ..).on.diagonal_eq_zero (h.Y_notMem_Zs i), add_zero]

theorem diagonal_diag_Z (a w) (i) :
    (M.diag a w).diagonal (M.Z i) = w i := by
  rw [diag, diagonal_add, diagonal_diagWidth h.z,
    (diagWidth_width ..).on.diagonal_eq_zero (h.Z_notMem_Ys i), zero_add]

theorem diag_le_iff {a w a' w'} :
    M.diag a w ≤ M.diag a' w' ↔ a ≤ a' ∧ w ≤ w' := by
  constructor
  · intro hle
    constructor
    · exact (diagWidth_le_iff h.y).mp (by
        simpa only [h.onSet_diag_Ys] using onSet_mono M.Ys hle)
    · exact (diagWidth_le_iff h.z).mp (by
        simpa only [h.onSet_diag_Zs] using onSet_mono M.Zs hle)
  · exact fun ⟨ha, hw⟩ => M.diag_mono ha hw

theorem tail_eq (ta tw : ℚ) :
    M.tail ta tw = ta • HMat.diagId M.Ys + tw • HMat.diagId M.Zs := by
  rw [tail, diag, diagWidth_const h.y, diagWidth_const h.z]
  rfl

theorem tail_same (t : ℚ) : M.tail t t = t • HMat.diagId M.markers := by
  rw [h.tail_eq, markers, diagId_union h.yz, smul_add]

theorem width_center (a w t) : (M.center a w t).Width M.all :=
  (centerWidth_width (M.Y_mem_all) (fun _ => M.vl_mem_all)
    (by simp [h]) _ _).add
    (centerWidth_width (M.Z_mem_all) (M.vr_mem_all) (by simp [h]) _ _)

theorem posDefOn_diag {a w} :
    (M.diag a w).PosDefOn M.markers ↔ (∀ i, 0 < a i) ∧ (∀ i, 0 < w i) := by
  unfold diag markers Ys Zs
  rw [posDefOn_add_union_iff (diagWidth_width ..).on (diagWidth_width ..).on h.yz,
    posDefOn_diagWidth h.y, posDefOn_diagWidth h.z]

theorem diag_mem_iff {a w ta tw} :
    M.diag a w ∈ M.dom ta tw ↔ (∀ i, ta < a i) ∧ (∀ i, tw < w i) := by
  rw [mem_dom, and_iff_right (M.width_diag_all ..), tail, ← diag_sub, h.posDefOn_diag]
  simp only [Pi.sub_apply, sub_pos]

theorem mem_iff_of_block {A : HMat ℕ} (ha : A.Width M.all) {a w}
    (he : A.onSet M.markers = M.diag a w) {ta tw} :
    A ∈ M.dom ta tw ↔ (∀ i, ta < a i) ∧ (∀ i, tw < w i) :=
  (mixedDom.mem_of_onSet ha he).trans h.diag_mem_iff

theorem center_mem_iff {a w t ta tw} :
    M.center a w t ∈ M.dom ta tw ↔ (∀ i, ta < a i) ∧ (∀ i, tw < w i) :=
  h.mem_iff_of_block (h.width_center ..) (h.center_onSet_markers ..)

theorem diag_mem {a w : Fin d → ℚ} {ta tw : ℚ}
    (ha : ∀ i, ta < a i) (hw : ∀ i, tw < w i) :
    M.diag a w ∈ M.dom ta tw :=
  h.diag_mem_iff.mpr ⟨ha,hw⟩

theorem center_mem {a w : Fin d → ℚ} {ta tw : ℚ}
    (ha : ∀ i, ta < a i) (hw : ∀ i, tw < w i) (t) :
    M.center a w t ∈ M.dom ta tw :=
  h.center_mem_iff.mpr ⟨ha,hw⟩

end Valid
end C13.Marks
end OAI.NumberTheory.BSD.RADCOM
