module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Box

/-!
# Extend stacks by zero

`s.widen` extends a stack on a subtype by zero parts,
with total unchanged (definitionally).
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet

variable {C : Sheet} {ι : Type*} [Finite ι]

open Arr Ob Cut

theorem Ob.sumAll_subtype_eq (X Y : C.Ob) (p : ι → Prop) (f : ι → C.Arr)
    (hf : ∀ i, ¬ p i → ∀ x, f i x = 0) :
    X.sumAll Y (fun i : {i // p i} => f i) = X.sumAll Y f := by
  classical
  let := Fintype.ofFinite ι
  refine Arr.ext rfl rfl fun x => ?_
  rw [sumAll_apply', sumAll_apply']
  refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ (fun _ => rfl)
  intro i hi
  have h : ¬ p i := fun h => hi ⟨⟨i,h⟩,rfl⟩
  rw [hf i h]; simp

namespace Stack

variable {p : ι → Prop} [DecidablePred p]
variable (s t : C.Stack {i // p i})

/-- Extend by zero. -/
def widen : C.Stack ι where
  total := s.total
  part i := if h : p i then s.part ⟨i,h⟩ else 0
  inc i := if h : p i then s.inc ⟨i,h⟩ else Ob.zero 0 s.total
  pr i := if h : p i then s.pr ⟨i,h⟩ else s.total.zero 0
  inc_on i := by split; exact s.inc_on _; exact ⟨rfl,rfl⟩
  pr_on i := by split; exact s.pr_on _; exact ⟨rfl,rfl⟩
  pr_inc i := by
    split
    · exact s.pr_inc _
    · rw [comp_zero, tgt_zero]
      refine Arr.ext rfl rfl fun x => ?_
      have h : (0 : C.Ob).id x ∈ (0:C.Ob).full := Arr.apply_mem (0:C.Ob).id x
      rw [zero_apply]; symm; simpa using h
  pr_inc_ne {i j} h := by
    split <;> split
    · exact s.pr_inc_ne (fun e => h (congrArg Subtype.val e))
    · rw [comp_zero, tgt_pr]
    · rw [zero_comp, src_inc]
    · rw [comp_zero, tgt_zero]
  sum_inc_pr := by
    rw [← sumAll_subtype_eq _ _ p]
    · refine Eq.trans ?_ s.sum_inc_pr
      refine sumAll_congr _ _ fun i => ?_
      rw [dite_eq_left i.property, dite_eq_left i.property]
    · intro i hi x
      rw [dite_eq_right hi, dite_eq_right hi, comp_zero, zero_apply]

@[simp] theorem widen_total : s.widen.total = s.total := rfl

theorem widen_part_of {i} (hi : p i) :
    s.widen.part i = s.part ⟨i,hi⟩ := by
  simp [widen, hi]

@[simp] theorem widen_part (i : {i // p i}) :
    s.widen.part i = s.part i :=
  s.widen_part_of i.property

theorem widen_part_of_not {i} (hi : ¬ p i) :
    s.widen.part i = 0 := by
  simp [widen, hi]

theorem widen_inc_of {i} (hi : p i) :
    s.widen.inc i = s.inc ⟨i,hi⟩ := by
  simp [widen, hi]

@[simp] theorem widen_inc (i : {i // p i}) :
    s.widen.inc i = s.inc i :=
  s.widen_inc_of i.property

theorem widen_inc_of_not {i} (hi : ¬ p i) :
    s.widen.inc i = Ob.zero 0 s.total := by
  simp [widen, hi]

theorem widen_pr_of {i} (hi : p i) :
    s.widen.pr i = s.pr ⟨i,hi⟩ := by
  simp [widen, hi]

@[simp] theorem widen_pr (i : {i // p i}) :
    s.widen.pr i = s.pr i :=
  s.widen_pr_of i.property

theorem widen_pr_of_not {i} (hi : ¬ p i) :
    s.widen.pr i = s.total.zero 0 := by
  simp [widen, hi]

theorem widen_lift (X : C.Ob) (f : ι → C.Arr) :
    s.widen.lift X f = s.lift X (fun i => f i) := by
  rw [lift, lift, ← sumAll_subtype_eq _ _ p]
  · simp
  · intro i hi x
    rw [s.widen_inc_of_not hi, zero_comp, zero_apply]

theorem widen_desc (Y : C.Ob) (f : ι → C.Arr) :
    s.widen.desc Y f = s.desc Y (fun i => f i) := by
  rw [desc, desc, ← sumAll_subtype_eq _ _ p]
  · simp
  · intro i hi x
    rw [s.widen_pr_of_not hi, comp_zero, zero_apply]

theorem widen_diag (f : ι → C.Arr) :
    s.widen.diag t.widen f = s.diag t (fun i => f i) := by
  rw [diag, diag, ← sumAll_subtype_eq _ _ p]
  · simp
  · intro i hi x
    rw [t.widen_inc_of_not hi]
    simp

theorem widen_box (U : ι → C.Cut) :
    s.widen.box U = s.box (fun i => U i) := by
  refine le_antisymm (s.widen.box_le_iff.mpr fun i => ?_)
    (s.box_le_iff.mpr fun i => ?_)
  · by_cases hi : p i
    · rw [s.widen_inc_of hi]
      exact s.map_inc_le_box (fun i => U i) ⟨i,hi⟩
    · rw [s.widen_inc_of_not hi, map_zero_arr]; exact bot_le
  · rw [← widen_inc]
    exact s.widen.map_inc_le_box U i

end Stack
end OAI.NumberTheory.BSD.RADCOM.Sheet
