module
public import Mathlib.Logic.Equiv.Sum
public import Mathlib.Logic.Equiv.Prod

/-!
# Equivalences on coordinates or labels of words

On renaming with `e : J ≃ I`, e.g., `renameCoord` sends coordinates forward,
`renameLabel` reads labels backward.
-/

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Word

variable {I J K : Type*}

section Rename
variable (e : J ≃ I) (α : Type*)

def renameCoord : J × α ≃ I × α := e.prodCongr (.refl α)

def renameLabel : (I → α) ≃ (J → α) := e.symm.arrowCongr (.refl α)

theorem renameCoord_apply (p : J × α) :
    renameCoord e α p = (e p.1, p.2) := rfl
@[simp] theorem renameLabel_apply (l : I → α) (j : J) :
    renameLabel e α l j = l (e j) := rfl

theorem renameCoord_symm : (renameCoord e α).symm = renameCoord e.symm α := rfl
theorem renameLabel_symm : (renameLabel e α).symm = renameLabel e.symm α := rfl

end Rename

section Unary
variable (α : Type*)

def unaryCoord : α ≃ Unit × α := (Equiv.uniqueProd α Unit).symm

def unaryLabel : (Unit → α) ≃ α := Equiv.funUnique Unit α

theorem unaryCoord_apply (x : α) : unaryCoord α x = ((), x) := rfl
theorem unaryLabel_apply (l : Unit → α) : unaryLabel α l = l () := rfl

theorem unaryCoord_symm_apply (p : Unit × α) : (unaryCoord α).symm p = p.2 := rfl
theorem unaryLabel_symm_apply (x : α) (i) : (unaryLabel α).symm x i = x := rfl

end Unary

section Split
variable (e : J ⊕ K ≃ I) (α : Type*)

def splitCoord : (J × α) ⊕ (K × α) ≃ I × α :=
  (Equiv.sumProdDistrib J K α).symm.trans (renameCoord e α)

def splitLabel : (I → α) ≃ (J → α) × (K → α) :=
  (renameLabel e α).trans (Equiv.sumArrowEquivProdArrow J K α)

theorem splitCoord_inl (p : J × α) :
    splitCoord e α (.inl p) = (e (.inl p.1), p.2) := rfl
theorem splitCoord_inr (p : K × α) :
    splitCoord e α (.inr p) = (e (.inr p.1), p.2) := rfl
@[simp] theorem splitLabel_fst (l : I → α) (j : J) :
    (splitLabel e α l).1 j = l (e (.inl j)) := rfl
@[simp] theorem splitLabel_snd (l : I → α) (k : K) :
    (splitLabel e α l).2 k = l (e (.inr k)) := rfl

@[simp] theorem splitLabel_symm_inl (l : (J → α) × (K → α)) (j : J) :
    (splitLabel e α).symm l (e (.inl j)) = l.1 j :=
  congrArg (fun p => p.1 j) ((splitLabel e α).apply_symm_apply l)
@[simp] theorem splitLabel_symm_inr (l : (J → α) × (K → α)) (k : K) :
    (splitLabel e α).symm l (e (.inr k)) = l.2 k :=
  congrArg (fun p => p.2 k) ((splitLabel e α).apply_symm_apply l)

end Split

section Append
variable (e : J ⊕ Unit ≃ I) (α : Type*)

def appendCoord : (J × α) ⊕ α ≃ I × α :=
  (Equiv.sumCongr (.refl _) (unaryCoord α)).trans (splitCoord e α)

def appendLabel : (I → α) ≃ (J → α) × α :=
  (splitLabel e α).trans (Equiv.prodCongr (.refl _) (unaryLabel α))

theorem appendCoord_inl (p : J × α) :
    appendCoord e α (.inl p) = (e (.inl p.1), p.2) := rfl
theorem appendCoord_inr (x : α) :
    appendCoord e α (.inr x) = (e (.inr ()), x) := rfl
@[simp] theorem appendLabel_fst (l : I → α) (j : J) :
    (appendLabel e α l).1 j = l (e (.inl j)) := rfl
@[simp] theorem appendLabel_snd (l : I → α) :
    (appendLabel e α l).2 = l (e (.inr ())) := rfl

@[simp] theorem appendLabel_symm_inl (l : (J → α) × α) (j : J) :
    (appendLabel e α).symm l (e (.inl j)) = l.1 j :=
  congrArg (fun p => p.1 j) ((appendLabel e α).apply_symm_apply l)
@[simp] theorem appendLabel_symm_inr (l : (J → α) × α) :
    (appendLabel e α).symm l (e (.inr ())) = l.2 :=
  congrArg (fun p => p.2) ((appendLabel e α).apply_symm_apply l)

end Append

section Pair
variable (e : Unit ⊕ Unit ≃ I) (α : Type*)

def pairCoord : α ⊕ α ≃ I × α :=
  (Equiv.sumCongr (unaryCoord α) (unaryCoord α)).trans (splitCoord e α)

def pairLabel : (I → α) ≃ α × α :=
  (splitLabel e α).trans (Equiv.prodCongr (unaryLabel α) (unaryLabel α))

theorem pairCoord_inl (x : α) :
    pairCoord e α (.inl x) = (e (.inl ()), x) := rfl
theorem pairCoord_inr (x : α) :
    pairCoord e α (.inr x) = (e (.inr ()), x) := rfl
@[simp] theorem pairLabel_fst (l : I → α) :
    (pairLabel e α l).1 = l (e (.inl ())) := rfl
@[simp] theorem pairLabel_snd (l : I → α) :
    (pairLabel e α l).2 = l (e (.inr ())) := rfl

@[simp] theorem pairLabel_symm_inl (l : α × α) :
    (pairLabel e α).symm l (e (.inl ())) = l.1 :=
  congrArg (fun p => p.1) ((pairLabel e α).apply_symm_apply l)
@[simp] theorem pairLabel_symm_inr (l : α × α) :
    (pairLabel e α).symm l (e (.inr ())) = l.2 :=
  congrArg (fun p => p.2) ((pairLabel e α).apply_symm_apply l)

end Pair

section Group
variable (e : J × K ≃ I) (α : Type*)

def groupCoord : J × (K × α) ≃ I × α :=
  (Equiv.prodAssoc J K α).symm.trans (renameCoord e α)

def groupLabel : (I → α) ≃ (J → K → α) :=
  (renameLabel e α).trans (Equiv.curry J K α)

theorem groupCoord_apply (p : J × (K × α)) :
    groupCoord e α p = (e (p.1, p.2.1), p.2.2) := rfl
@[simp] theorem groupLabel_apply (l : I → α) (j : J) (k : K) :
    groupLabel e α l j k = l (e (j, k)) := rfl

theorem groupCoord_symm_apply (p : I × α) :
    (groupCoord e α).symm p = ((e.symm p.1).1, (e.symm p.1).2, p.2) := rfl
@[simp] theorem groupLabel_symm_apply (l : J → K → α) (i : I) :
    (groupLabel e α).symm l i = l (e.symm i).1 (e.symm i).2 := rfl

end Group

end OAI.NumberTheory.BSD.RADCOM.C11.Word
