module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Box
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Basic
import OAI.NumberTheory.BSD.RADCOM.Cat.Direct.Stack
import OAI.NumberTheory.BSD.RADCOM.Cat.Direct.Length

/-! Lengths in a direct sum decomposition. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet
variable {C : Sheet} {ι κ : Type*}
open scoped Classical


namespace Stack
open OAI.NumberTheory.HeckeWeil.AR
variable [Fintype ι] (s t : C.Stack ι) (q : C.Charge) {U V : ι → C.Cut}

theorem charge_box (h : ∀ i, U i ≤ (s.part i).full) : q (s.box U) = ∑ i, q (U i) := by
  have ind := s.direct.indep_sub (fun i => (s.inc i).map_le_im (U i))
  rw [box_eq, ind.charge_sup]
  exact Finset.sum_congr rfl fun i _ => q.map_mono_arr (s.mono_inc i) (by simpa using h i)

theorem charge_gap_box (h : ∀ i, U i ≤ (s.part i).full) (V : ι → C.Cut) :
    q.gap (s.box U) (s.box V) = ∑ i, q.gap (U i) (V i) := by
  unfold Charge.gap
  rw [s.charge_box q h, ← box_inf,
    s.charge_box q (U := fun i => U i ⊓ V i) (fun i => inf_le_left.trans (h i)),
    Finset.sum_sub_distrib]

theorem charge_total : q.obj s.total = ∑ i, q.obj (s.part i) := by
  unfold Charge.obj
  rw [← box_full, s.charge_box q (fun _ => le_rfl)]

theorem charge_diag {f : ι → C.Arr} (hf : ∀ i, f i :ₒ s.part i ⟶ t.part i) :
    q.arr (s.diag t f) = ∑ i, q.arr (f i) := by
  unfold Charge.arr
  rw [s.im_diag t hf, t.charge_box q]
  exact fun i => (hf i).tgt ▸ (f i).im_le_full

variable [C.Length]

theorem len_box (h : ∀ i, U i ≤ (s.part i).full) :
    len (s.box U) = ∑ i, len (U i) :=
  s.charge_box (Length.charge C) h

theorem gap_box (h : ∀ i, U i ≤ (s.part i).full) (V : ι → C.Cut) :
    gap (s.box U) (s.box V) = ∑ i, gap (U i) (V i) :=
  s.charge_gap_box (Length.charge C) h V

theorem rk_total : s.total.rk = ∑ i, (s.part i).rk :=
  s.charge_total (Length.charge C)

theorem len_diag {f : ι → C.Arr} (hf : ∀ i, f i :ₒ s.part i ⟶ t.part i) :
    len (s.diag t f) = ∑ i, len (f i) :=
  s.charge_diag t (Length.charge C) hf

theorem d1_box (hu : ∀ i, U i ≤ (s.part i).full) (hv : ∀ i, V i ≤ (s.part i).full) :
    d1 (s.box U) (s.box V) = ∑ i, d1 (U i) (V i) := by
  unfold d1
  rw [s.gap_box hu, s.gap_box hv, Finset.sum_add_distrib]

theorem dist_box (hu : ∀ i, U i ≤ (s.part i).full) (hv : ∀ i, V i ≤ (s.part i).full) :
    dist (s.box U) (s.box V) = ∑ i, dist (U i) (V i) :=
  s.d1_box hu hv

theorem len_box_le (U : ι → C.Cut) : len (s.box U) ≤ ∑ i, len (U i) := by
  rw [← box_inf_full, len_box]
  · exact Finset.sum_le_sum fun i _ => len_mono inf_le_left
  · exact fun _ => inf_le_right

theorem gap_box_le (U V : ι → C.Cut) :
    gap (s.box U) (s.box V) ≤ ∑ i, gap (U i) (V i) := by
  rw [← box_inf_full, gap_box]
  · exact Finset.sum_le_sum fun i _ => gap_mono_left inf_le_left _
  · exact fun _ => inf_le_right

theorem dist_box_le (U V : ι → C.Cut) :
    dist (s.box U) (s.box V) ≤ ∑ i, dist (U i) (V i) := by
  simp only [Cut.dist_eq, d1, Finset.sum_add_distrib]
  exact add_le_add (s.gap_box_le U V) (s.gap_box_le V U)

theorem len_le_sum_len_pr {W : C.Cut} (h : W ≤ s.total.full) :
    len W ≤ ∑ i, len ((s.pr i).map W) :=
  (len_mono ((s.le_box_iff (U := fun i => (s.pr i).map W) h).mpr
    (fun _ => le_rfl))).trans (s.len_box_le _)

theorem gap_box_right_le {W : C.Cut} (h : W ≤ s.total.full) (U : ι → C.Cut) :
    gap W (s.box U) ≤ ∑ i, gap ((s.pr i).map W) (U i) :=
  (gap_mono_left ((s.le_box_iff (U := fun i => (s.pr i).map W) h).mpr
    (fun _ => le_rfl)) _).trans (s.gap_box_le _ _)

theorem gap_box_left_le (U : ι → C.Cut) (W : C.Cut) :
    gap (s.box U) W ≤ ∑ i, gap (U i) ((s.inc i).comap W) := by
  have h : s.box (fun i => (s.inc i).comap W) ≤ W := by
    rw [box_le_iff_comap]
    · exact fun _ => le_rfl
    · exact fun i => (s.src_inc i) ▸ (s.inc i).comap_le_full W
  exact (gap_anti_right _ h).trans (s.gap_box_le _ _)

end Stack
theorem Stack.rk_part_le [Finite ι] [C.Length] (s : C.Stack ι) (i : ι) : (s.part i).rk ≤ s.total.rk := by
  simpa only [s.src_inc, s.tgt_inc] using (s.mono_inc i).rk_le

end OAI.NumberTheory.BSD.RADCOM.Sheet
