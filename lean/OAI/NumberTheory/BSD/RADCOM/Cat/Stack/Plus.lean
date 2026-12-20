module
public import Mathlib.Basic.Finite.Sum
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Box
public import OAI.NumberTheory.BSD.RADCOM.Cat.Plus

/-! Singleton, binary and sum stacks. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet
variable {C : Sheet} {ι κ : Type*}
open scoped Classical

open Ob Arr Cut
namespace Stack

/-! Empty/singleton -/

def zero (C : Sheet) : C.Stack Empty :=
  (nil C).reindex (Equiv.equivOfIsEmpty _ _)

@[simp] theorem zero_total : (zero C).total = 0 := rfl

def unique (ι : Type*) [Unique ι] (X : C.Ob) : C.Stack ι :=
  let := Fintype.ofFinite ι
  ofElem (fun _ => X) X (fun _ => X.id) (fun _ => X.id)
    (fun _ => ⟨rfl,rfl⟩) (fun _ => ⟨rfl,rfl⟩)
    (fun i j _ => by simp [Subsingleton.elim i j])
    (fun _ => by rw [Finset.univ_unique, Finset.sum_singleton]; simp)

def single (X : C.Ob) : C.Stack Unit := unique Unit X

section

variable [Unique ι] (X : C.Ob)

@[simp] theorem unique_total : (unique ι X).total = X := rfl
@[simp] theorem unique_part : (unique ι X).part = fun _ => X := rfl
@[simp] theorem unique_inc : (unique ι X).inc = fun _ => X.id := rfl
@[simp] theorem unique_pr : (unique ι X).pr = fun _ => X.id := rfl

theorem unique_box (U : ι → C.Cut) : (unique ι X).box U = U default ⊓ X.full := by
  let := Fintype.ofFinite ι
  simp [box_eq, Finset.univ_unique, map_id]

@[simp] theorem single_total : (single X).total = X := rfl
@[simp] theorem single_part : (single X).part = fun _ => X := rfl
@[simp] theorem single_inc : (single X).inc = fun _ => X.id := rfl
@[simp] theorem single_pr : (single X).pr = fun _ => X.id := rfl

theorem single_box (U : Unit → C.Cut) : (single X).box U = U () ⊓ X.full :=
  unique_box ..

end

/-! Binary stack -/

section
variable (X Y : C.Ob)

/-- The stack on `X ⊞ Y`, indexed by `Bool` (`false` at left). -/
def pair (X Y : C.Ob) : C.Stack Bool :=
  ofElem (fun b => cond b Y X) (X ⊞ Y)
    (fun b => cond b (X.inr Y) (X.inl Y)) (fun b => cond b (X.snd Y) (X.fst Y))
    (fun b => by cases b <;> exact ⟨rfl,rfl⟩)
    (fun b => by cases b <;> exact ⟨rfl,rfl⟩)
    (fun b c x => by cases b <;> cases c <;> simp)
    (fun x => by
      rw [Fintype.sum_bool, add_comm]
      exact C.pair_fst_snd X Y x)

@[simp] theorem pair_total : (pair X Y).total = X ⊞ Y := rfl
@[simp] theorem pair_part : (pair X Y).part = fun b => cond b Y X := rfl
@[simp] theorem pair_inc : (pair X Y).inc = fun b => cond b (X.inr Y) (X.inl Y) := rfl
@[simp] theorem pair_pr : (pair X Y).pr = fun b => cond b (X.snd Y) (X.fst Y) := rfl

theorem pair_pack (x : Bool → C.El) :
    (pair X Y).pack x = X.zip Y (x false) (x true) := by
  rw [pack_eq, Fintype.sum_bool, add_comm]; rfl

theorem pair_box (U : Bool → C.Cut) :
    (pair X Y).box U = X.box Y (U false) (U true) :=
  eq_of_forall_ge_iff fun W => by
    rw [box_le_iff, Ob.box, sup_le_iff, Bool.forall_bool]; rfl

theorem pair_lift {Z : C.Ob} {f : Bool → C.Arr}
    (hf : ∀ i, f i :ₒ Z ⟶ (pair X Y).part i) :
    (pair X Y).lift Z f = (f false).pair (f true) := by
  refine (lift_on ..).ext ((hf false).pair (hf true)) fun x _ => ?_
  rw [lift_apply _ hf, pair_pack]
  exact ((hf false).pair_apply (hf true) x).symm

theorem pair_desc {Z : C.Ob} {f : Bool → C.Arr}
    (hf : ∀ i, f i :ₒ (pair X Y).part i ⟶ Z) :
    (pair X Y).desc Z f = (f false).copair (f true) := by
  refine (desc_on ..).ext ((hf false).copair (hf true)) fun x _ => ?_
  rw [desc_apply _ hf, Fintype.sum_bool, add_comm,
    copair_apply ((hf false).tgt.trans (hf true).tgt.symm), (hf false).src, (hf true).src]
  rfl

theorem pair_diag (X' Y' : C.Ob) {f : Bool → C.Arr}
    (hf : ∀ i, f i :ₒ (pair X Y).part i ⟶ (pair X' Y').part i) :
    (pair X Y).diag (pair X' Y') f = f false ⊞ f true := by
  rw [diag_eq_lift, pair_lift, plus_eq_pair, (hf false).src, (hf true).src]
  · rfl
  exact fun i => (hf i).comp (pr_on ..)

end

/-! Binary sum of stacks -/

variable [Finite ι] [Finite κ] (s : C.Stack ι) (t : C.Stack κ)

/-- Binary sum of stacks. -/
def plus : C.Stack (ι ⊕ κ) :=
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  ofElem (Sum.elim s.part t.part) (s.total ⊞ t.total)
    (Sum.elim (fun i => s.total.inl t.total ⊚ s.inc i)
      (fun j => s.total.inr t.total ⊚ t.inc j))
    (Sum.elim (fun i => s.pr i ⊚ s.total.fst t.total)
      (fun j => t.pr j ⊚ s.total.snd t.total))
    (fun i => by cases i <;> simp)
    (fun i => by cases i <;> simp)
    (fun i j x => by cases i <;> cases j <;> simp [pr_inc_apply])
    (fun x => by
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, comp_apply]
      rw [← map_sum, sum_inc_pr_apply, ← map_sum, sum_inc_pr_apply]
      simpa using! C.pair_fst_snd s.total t.total x)

@[simp] theorem plus_total : (s.plus t).total = s.total ⊞ t.total := rfl
@[simp] theorem plus_part : (s.plus t).part = Sum.elim s.part t.part := rfl
@[simp] theorem plus_inc :
    (s.plus t).inc = Sum.elim (fun i => s.total.inl t.total ⊚ s.inc i)
      (fun j => s.total.inr t.total ⊚ t.inc j) := rfl

@[simp] theorem plus_pr :
    (s.plus t).pr = Sum.elim (fun i => s.pr i ⊚ s.total.fst t.total)
      (fun j => t.pr j ⊚ s.total.snd t.total) := rfl

theorem plus_pack (x : ι ⊕ κ → C.El) :
    (s.plus t).pack x =
      s.total.zip t.total (s.pack fun i => x (.inl i)) (t.pack fun j => x (.inr j)) := by
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  rw [pack_eq, Fintype.sum_sum_type, zip, pack_eq, pack_eq, map_sum, map_sum]
  rfl

theorem plus_box (U : ι ⊕ κ → C.Cut) :
    (s.plus t).box U =
      s.total.box t.total (s.box fun i => U (.inl i)) (t.box fun j => U (.inr j)) :=
  eq_of_forall_ge_iff fun W => by
    rw [box_le_iff, Ob.box, sup_le_iff, map_box_le_iff, map_box_le_iff, Sum.forall]; rfl

theorem plus_lift (X : C.Ob) (f : ι ⊕ κ → C.Arr) :
    (s.plus t).lift X f =
      (s.lift X fun i => f (.inl i)).pair (t.lift X fun j => f (.inr j)) :=
  Arr.ext rfl rfl fun x => by
    rw [pair_apply (by rfl), lift_apply', plus_pack, lift_apply', lift_apply']
    rfl

theorem plus_desc (Y : C.Ob) (f : ι ⊕ κ → C.Arr) :
    (s.plus t).desc Y f =
      (s.desc Y fun i => f (.inl i)).copair (t.desc Y fun j => f (.inr j)) :=
  Arr.ext rfl rfl fun x => by
    let := Fintype.ofFinite ι
    let := Fintype.ofFinite κ
    rw [copair_apply (by rfl), desc_apply', Fintype.sum_sum_type, desc_apply', desc_apply']
    rfl

theorem plus_diag (s' : C.Stack ι) (t' : C.Stack κ) (f : ι ⊕ κ → C.Arr) :
    (s.plus t).diag (s'.plus t') f =
      (s.diag s' fun i => f (.inl i)) ⊞ (t.diag t' fun j => f (.inr j)) :=
  Arr.ext rfl rfl fun x => by
    rw [plus_apply, diag_apply, plus_pack, diag_apply, diag_apply]
    rfl

end Stack
end OAI.NumberTheory.BSD.RADCOM.Sheet
