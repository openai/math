module

public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.StackMask
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Wt
import OAI.NumberTheory.BSD.RADCOM.Cat.ImageAdd

/-!
# Diagonal sign changes and event projectors
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Stack
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

open scoped Classical

variable {C : Sheet} {ι : Type*} [Finite ι] (s : C.Stack ι)

open Arr Ob

variable (a b : ι → ZMod 2) (A B : Set ι)

theorem diagSign_on : s.diagSign a :ₒ s.total ⟶ s.total :=
  s.diag_on _ _

theorem diagInd_on : s.diagInd A :ₒ s.total ⟶ s.total :=
  s.diag_on _ _

@[simp, wt] theorem src_diagSign : (s.diagSign a).src = s.total :=
  (s.diagSign_on a).src

@[simp, wt] theorem tgt_diagSign : (s.diagSign a).tgt = s.total :=
  (s.diagSign_on a).tgt

@[simp, wt] theorem src_diagInd : (s.diagInd A).src = s.total :=
  (s.diagInd_on A).src

@[simp, wt] theorem tgt_diagInd : (s.diagInd A).tgt = s.total :=
  (s.diagInd_on A).tgt

attribute [wt] mask_le_full

theorem pr_diagSign (i : ι) :
    s.pr i ⊚ s.diagSign a = if a i = 0 then s.pr i else -s.pr i := by
  rw [diagSign, pr_diag]
  · split
    · rwₒ [id_comp]
    · rwₒ [neg_comp, id_comp]
  · intro j; split <;> wt

theorem diagSign_inc (i : ι) :
    s.diagSign a ⊚ s.inc i = if a i = 0 then s.inc i else -s.inc i := by
  rw [diagSign, diag_inc]
  · split
    · rwₒ [comp_id]
    · rwₒ [comp_neg, comp_id]
  · intro j; split <;> wt

theorem pr_diagSign_apply (i : ι) (x : C.El) :
    s.pr i (s.diagSign a x) = if a i = 0 then s.pr i x else -(s.pr i x) := by
  rw [← comp_apply, pr_diagSign]; split <;> simp

theorem diagSign_inc_apply (i : ι) (x : C.El) :
    s.diagSign a (s.inc i x) = if a i = 0 then s.inc i x else -(s.inc i x) := by
  rw [← comp_apply, diagSign_inc]; split <;> simp

theorem pr_diagInd (i : ι) [Decidable (i ∈ A)] :
    s.pr i ⊚ s.diagInd A =
      if i ∈ A then s.pr i else s.total.zero (s.part i) := by
  rw [diagInd, pr_diag]
  · by_cases hi : i ∈ A
    · rwₒ [ite_eq_left hi, ite_eq_left hi, id_comp]
    · rw [ite_eq_right hi, ite_eq_right hi, zero_comp, src_pr]
  · intro j; split <;> wt

theorem diagInd_inc (i : ι) [Decidable (i ∈ A)] :
    s.diagInd A ⊚ s.inc i =
      if i ∈ A then s.inc i else (s.part i).zero s.total := by
  rw [diagInd, diag_inc]
  · by_cases hi : i ∈ A
    · rwₒ [ite_eq_left hi, ite_eq_left hi, comp_id]
    · rw [ite_eq_right hi, ite_eq_right hi, comp_zero, tgt_inc]
  · intro j; split <;> wt

theorem pr_diagInd_apply (i : ι) [Decidable (i ∈ A)] (x : C.El) :
    s.pr i (s.diagInd A x) = if i ∈ A then s.pr i x else 0 := by
  rw [← comp_apply, pr_diagInd]; split <;> simp

theorem diagInd_inc_apply (i : ι) [Decidable (i ∈ A)] (x : C.El) :
    s.diagInd A (s.inc i x) = if i ∈ A then s.inc i x else 0 := by
  rw [← comp_apply, diagInd_inc]; split <;> simp

@[simp] theorem diagSign_zero : s.diagSign 0 = s.total.id := by
  simp [diagSign]

theorem diagSign_add :
    s.diagSign (a + b) = s.diagSign a ⊚ s.diagSign b := by
  refine s.pr_ext (s.diagSign_on _) (by wt) fun i => ?_
  rw [pr_diagSign, Pi.add_apply, ← comp_assoc, pr_diagSign]
  have h : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases h (a i) with ha | ha <;> rcases h (b i) with hb | hb <;>
    simp [ha, hb, neg_comp, pr_diagSign, show (1 : ZMod 2) + 1 = 0 by decide]
  exact Arr.ext (by wt) (by wt) (fun x => by simp)

theorem diagSign_self : s.diagSign a ⊚ s.diagSign a = s.total.id := by
  have h : a + a = 0 := funext fun i =>
    (show ∀ x : ZMod 2, x + x = 0 by decide) (a i)
  rw [← diagSign_add, h, diagSign_zero]

@[wt] theorem iso_diagSign : (s.diagSign a).Iso := by
  have h := s.diagSign_self a
  refine ⟨mono_of_left_inv (g := s.diagSign a) ?_, epi_of_right_inv (g := s.diagSign a) ?_⟩
  · rwa [src_diagSign]
  · rwa [tgt_diagSign]

theorem map_diagSign_box (U : ι → C.Cut) :
    (s.diagSign a).map (s.box U) = s.box U := by
  rw [diagSign, map_diag_box]
  · refine Eq.trans ?_ (s.box_inf_full U)
    apply congrArg; funext i
    split
    · rw [Ob.map_id]
    · rw [map_neg_arr, Ob.map_id]
  · intro i; split <;> wt

theorem map_diagSign_mask :
    (s.diagSign a).map (s.mask A) = s.mask A :=
  s.map_diagSign_box a _

theorem diagInd_mem (x : C.El) : s.diagInd A x ∈ s.mask A := by
  refine s.mem_mask.mpr ⟨by wt, fun i hi => ?_⟩
  rw [pr_diagInd_apply, ite_eq_right hi]

theorem diagInd_of_mem {A : Set ι} {x : C.El} (hx : x ∈ s.mask A) :
    s.diagInd A x = x := by
  rw [mem_mask] at hx
  refine s.el_ext (by wt) hx.1 fun i => ?_
  rw [pr_diagInd_apply]
  split
  · rfl
  · exact (hx.2 _ ‹_›).symm

theorem diagInd_add_compl_apply {x : C.El} (hx : x ∈ s.total.full) :
    s.diagInd A x + s.diagInd Aᶜ x = x := by
  refine s.el_ext (by wt) hx fun i => ?_
  by_cases i ∈ A <;> simp [pr_diagInd_apply, *]

theorem im_diagInd : (s.diagInd A).im = s.mask A := by
  rw [Arr.im, src_diagInd]
  apply le_antisymm
  · exact map_le_iff.mpr (fun x _ => s.diagInd_mem A x)
  · intro x hx
    rw [← s.diagInd_of_mem hx]
    exact Arr.mem_map_of_mem _ (s.mask_le_full _ hx)

theorem ker_diagInd : (s.diagInd A).ker = s.mask Aᶜ := by
  refine Cut.ext fun x => ?_
  rw [mem_ker, src_diagInd]
  constructor
  · rintro ⟨hx, he⟩
    rw [← s.diagInd_add_compl_apply A hx, he, zero_add]
    exact s.diagInd_mem ..
  · intro hx
    have hh := s.mask_le_full _ hx
    refine ⟨hh, ?_⟩
    have e := s.diagInd_add_compl_apply A hh
    rwa [s.diagInd_of_mem hx, add_eq_right] at e

theorem diagInd_inter : s.diagInd (A ∩ B) = s.diagInd A ⊚ s.diagInd B := by
  refine Arr.ext (by wt) (by wt) fun x => s.el_ext (by wt) (by wt) fun i => ?_
  by_cases i ∈ A <;> simp [comp_apply, pr_diagInd_apply, *]

theorem diagSign_diagInd : s.diagSign a ⊚ s.diagInd A = s.diagInd A ⊚ s.diagSign a := by
  refine Arr.ext (by wt) (by wt) fun x => s.el_ext (by wt) (by wt) fun i => ?_
  by_cases i ∈ A <;> simp [comp_apply, pr_diagSign_apply, pr_diagInd_apply, *]

theorem diagSign_comm :
    s.diagSign a ⊚ s.diagSign b = s.diagSign b ⊚ s.diagSign a := by
  rw [← diagSign_add, add_comm, diagSign_add]

@[simp] theorem diagInd_univ : s.diagInd Set.univ = s.total.id := by
  simp [diagInd]

@[simp] theorem diagInd_empty : s.diagInd ∅ = s.total.zero s.total := by
  refine Arr.ext (by wt) (by wt) fun x => s.el_ext (by wt) (by wt) fun i => ?_
  simp [pr_diagInd_apply]

variable [C.Length] [C.Ranked]

theorem el_ext_pos {x y : C.El} (hx : x ∈ s.total.full) (hy : y ∈ s.total.full)
    (h : ∀ i, 0 < (s.part i).rk → s.pr i x = s.pr i y) :
    x = y := by
  refine s.el_ext hx hy fun i => ?_
  rcases (s.part i).rk_nonneg.eq_or_lt with hi | hi
  · have g (z) := s.pr_mem i z
    simp only [Ob.rk_eq_zero.mp hi.symm, Cut.mem_bot] at g
    rw [g, g]
  · exact h i hi

theorem diagSign_congr {a b : ι → ZMod 2} (h : ∀ i, 0 < (s.part i).rk → a i = b i) :
    s.diagSign a = s.diagSign b := by
  refine Arr.ext (by wt) (by wt) fun x => s.el_ext_pos (by wt) (by wt) fun i hi => ?_
  rw [pr_diagSign_apply, pr_diagSign_apply, h i hi]

theorem diagInd_congr {A B : Set ι} (h : ∀ i, 0 < (s.part i).rk → (i ∈ A ↔ i ∈ B)) :
    s.diagInd A = s.diagInd B := by
  refine Arr.ext (by wt) (by wt) fun x => s.el_ext_pos (by wt) (by wt) fun i hi => ?_
  simp only [pr_diagInd_apply, h i hi]

end OAI.NumberTheory.BSD.RADCOM.Sheet.Stack
