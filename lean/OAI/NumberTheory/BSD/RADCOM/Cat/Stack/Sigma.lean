module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Transport
public import Mathlib.Basic.Finite.Sigma
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Data.Fintype.BigOperators

/-! Refining stacks: nested decompositions flattened into one. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet
variable {C : Sheet} {ι κ : Type*}
open scoped Classical


open Ob Arr Cut
namespace Stack

variable [Finite ι]

section
variable {J : ι → Type*} [∀ i, Finite (J i)]
  (s : C.Stack ι) (t : ∀ i, C.Stack (J i))

/-- Flatten a stack of stacks. -/
def sigma (h : ∀ i, s.part i = (t i).total) : C.Stack (Σ i, J i) :=
  let := Fintype.ofFinite ι
  let (i : ι) := Fintype.ofFinite (J i)
  ofElem (fun p => (t p.1).part p.2) s.total
    (fun p => s.inc p.1 ⊚ (t p.1).inc p.2)
    (fun p => (t p.1).pr p.2 ⊚ s.pr p.1)
    (fun _ => by wt) (fun _ => by wt)
    (by
      rintro ⟨i,j⟩ ⟨k,l⟩ x
      simp only [comp_apply]
      by_cases e : i = k
      · subst k
        rw [pr_inc_same, h, apply_id ((t i).src_pr j), pr_inc_apply]
        simp
      · rw [pr_inc_apply_ne _ e, map_zero, ite_eq_right]
        exact fun h => e (congrArg Sigma.fst h))
    (fun x => by
      rw [Fintype.sum_sigma, ← s.sum_inc_pr_apply]
      simp only [comp_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← map_sum, sum_inc_pr_apply, ← h, apply_id (s.src_inc i)])

variable (h : ∀ i, s.part i = (t i).total)


@[simp, wt] theorem sigma_total : (s.sigma t h).total = s.total := rfl
@[simp, wt] theorem sigma_part (p : Σ i, J i) :
    (s.sigma t h).part p = (t p.1).part p.2 := rfl
@[simp] theorem sigma_inc (p : Σ i, J i) :
    (s.sigma t h).inc p = s.inc p.1 ⊚ (t p.1).inc p.2 := rfl
@[simp] theorem sigma_pr (p : Σ i, J i) :
    (s.sigma t h).pr p = (t p.1).pr p.2 ⊚ s.pr p.1 := rfl

theorem sigma_pack (x : (Σ i, J i) → C.El) :
    (s.sigma t h).pack x = s.pack fun i => (t i).pack fun j => x ⟨i,j⟩ := by
  let := Fintype.ofFinite ι
  let (i : ι) := Fintype.ofFinite (J i)
  simp only [pack_eq, Fintype.sum_sigma, sigma_inc, comp_apply, map_sum]

theorem sigma_box (U : (Σ i, J i) → C.Cut) :
    (s.sigma t h).box U = s.box fun i => (t i).box fun j => U ⟨i,j⟩ :=
  eq_of_forall_ge_iff fun W => by
    simp only [box_le_iff, map_box_le_iff, sigma_inc, Sigma.forall]

theorem sigma_lift (X : C.Ob) (f : (Σ i, J i) → C.Arr) :
    (s.sigma t h).lift X f = s.lift X fun i => (t i).lift X fun j => f ⟨i,j⟩ :=
  Arr.ext rfl rfl fun x => by simp [lift_apply', sigma_pack]

theorem sigma_desc (Y : C.Ob) (f : (Σ i, J i) → C.Arr) :
    (s.sigma t h).desc Y f = s.desc Y fun i => (t i).desc Y fun j => f ⟨i,j⟩ :=
  Arr.ext rfl rfl fun x => by
    let := Fintype.ofFinite ι
    let (i : ι) := Fintype.ofFinite (J i)
    simp [desc_apply', Fintype.sum_sigma]

theorem sigma_diag (s' : C.Stack ι) (t' : ∀ i, C.Stack (J i))
    (h' : ∀ i, s'.part i = (t' i).total) (f : (Σ i, J i) → C.Arr) :
    (s.sigma t h).diag (s'.sigma t' h') f =
      s.diag s' fun i => (t i).diag (t' i) fun j => f ⟨i,j⟩ :=
  Arr.ext rfl rfl fun x => by simp only [diag_apply, sigma_pack, sigma_pr, comp_apply]

theorem sigma_ext {s' : C.Stack ι} (h' : ∀ i, s'.part i = (t i).total)
    (eq : s.sigma t h = s'.sigma t h') : s = s' := by
  have ht : s.total = s'.total := by simpa using congrArg Stack.total eq
  refine s.ext_inc s' (by rw [funext h, funext h']) ht (funext fun i => ?_)
  refine (t i).inc_ext (X := s.total) (by wt) (by wt) fun j => ?_
  simpa only [sigma_inc] using congrArg (fun r => r.inc ⟨i,j⟩) eq

end

section
variable [Finite κ] (s : C.Stack ι) (t : ι → C.Stack κ)

/-- Product version of `sigma`. -/
def prod (h : ∀ i, s.part i = (t i).total) : C.Stack (ι × κ) :=
  (s.sigma (J := fun _ => κ) t h).reindex (Equiv.sigmaEquivProd _ _).symm

variable (h : ∀ i, s.part i = (t i).total)

@[simp, wt] theorem prod_total : (s.prod t h).total = s.total := rfl
@[simp, wt] theorem prod_part (p : ι × κ) :
    (s.prod t h).part p = (t p.1).part p.2 := rfl
@[simp] theorem prod_inc (p : ι × κ) :
    (s.prod t h).inc p = s.inc p.1 ⊚ (t p.1).inc p.2 := rfl
@[simp] theorem prod_pr (p : ι × κ) :
    (s.prod t h).pr p = (t p.1).pr p.2 ⊚ s.pr p.1 := rfl

theorem prod_pack (x : (ι × κ) → C.El) :
    (s.prod t h).pack x = s.pack fun i => (t i).pack fun j => x ⟨i,j⟩ := by
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  simp only [pack_eq, Fintype.sum_prod_type, prod_inc, comp_apply, map_sum]

theorem prod_box (U : (ι × κ) → C.Cut) :
    (s.prod t h).box U = s.box fun i => (t i).box fun j => U ⟨i,j⟩ :=
  eq_of_forall_ge_iff fun W => by
    simp only [box_le_iff, map_box_le_iff, prod_inc, Prod.forall]

theorem prod_lift (X : C.Ob) (f : (ι × κ) → C.Arr) :
    (s.prod t h).lift X f = s.lift X fun i => (t i).lift X fun j => f ⟨i,j⟩ :=
  Arr.ext rfl rfl fun x => by simp [lift_apply', prod_pack]

theorem prod_desc (Y : C.Ob) (f : (ι × κ) → C.Arr) :
    (s.prod t h).desc Y f = s.desc Y fun i => (t i).desc Y fun j => f ⟨i,j⟩ :=
  Arr.ext rfl rfl fun x => by
    let := Fintype.ofFinite ι
    let := Fintype.ofFinite κ
    simp [desc_apply', Fintype.sum_prod_type]

theorem prod_diag (s' : C.Stack ι) (t' : ι → C.Stack κ)
    (h' : ∀ i, s'.part i = (t' i).total) (f : (ι × κ) → C.Arr) :
    (s.prod t h).diag (s'.prod t' h') f =
      s.diag s' fun i => (t i).diag (t' i) fun j => f ⟨i,j⟩ :=
  Arr.ext rfl rfl fun x => by simp only [diag_apply, prod_pack, prod_pr, comp_apply]

theorem prod_ext {s' : C.Stack ι} (h' : ∀ i, s'.part i = (t i).total)
    (eq : s.prod t h = s'.prod t h') : s = s' := by
  have ht : s.total = s'.total := by simpa using congrArg Stack.total eq
  refine s.ext_inc s' (by rw [funext h, funext h']) ht (funext fun i => ?_)
  refine (t i).inc_ext (X := s.total) (by wt) (by wt) fun j => ?_
  simpa only [prod_inc] using congrArg (fun r => r.inc ⟨i,j⟩) eq

end

end Stack
end OAI.NumberTheory.BSD.RADCOM.Sheet
