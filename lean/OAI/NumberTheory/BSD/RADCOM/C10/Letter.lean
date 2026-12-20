module

public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Perm

/-!
# Slot powers with a trailing coefficient
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

open scoped Classical
variable {I J K : Type*}

/-- Complement slots. -/
def Rest (e : I ↪ K) := {k : K // k ∉ Set.range e}

namespace Rest
variable (e : I ↪ K)

instance [Fintype K] : Fintype (Rest e) :=
  inferInstanceAs (Fintype {k : K // k ∉ Set.range e})

def emb : Rest e ↪ K := Function.Embedding.subtype _

def split : I ⊕ Rest e ≃ K :=
  (Equiv.sumCongr (Equiv.ofInjective _ e.injective) (Equiv.refl _)).trans
    (Equiv.Set.sumCompl (Set.range e))

@[simp] theorem split_inl (i : I) : (split e) (.inl i) = e i := rfl
@[simp] theorem split_inr (k : Rest e) : (split e) (.inr k) = emb e k := rfl

end Rest

namespace Sheet.Ob

open Finset
variable {C : Sheet} [C.Tensor]

/-- Ambient on slots and coefficient. -/
def letter (X : C.Ob) (I : Type*) [Fintype I] (Y : C.Ob) : C.Ob :=
  (univ.ten fun _ : I => X) * Y

variable [Fintype I] [Fintype J] [Fintype K]
variable (X : C.Ob)

/-- Reindex, contravariant. -/
def rename (e : I ≃ K) (Y : C.Ob) : C.Arr :=
  reTen (fun _ => X) e * Y.id

/-- Peel into two slot families and corresponding coefficients. -/
def peel (e : I ⊕ J ≃ K) (Y Z : C.Ob) : C.Arr :=
  (univ.ten fun _ : I => X).id * (univ.ten fun _ : J => X).swap Y * Z.id ⊚
    splitTen (fun _ => X) e * (Y * Z).id

/-- Expose an embedded subword; leave the whole coefficient on that side. -/
def extract (e : I ↪ K) (Y : C.Ob) : C.Arr :=
  X.peel (Rest.split e) Y 1

/-- Coefficient arrow acting in context. -/
def withCoeff (I : Type*) [Fintype I] (f : C.Arr) : C.Arr :=
  (univ.ten fun _ : I => X).id * f

@[simp, wt] theorem src_rename (e : I ≃ K) (Y : C.Ob) :
    (X.rename e Y).src = X.letter K Y := by simp [rename, letter]
@[simp, wt] theorem tgt_rename (e : I ≃ K) (Y : C.Ob) :
    (X.rename e Y).tgt = X.letter I Y := by simp [rename, letter]

@[simp, wt] theorem src_peel (e : I ⊕ J ≃ K) (Y Z : C.Ob) :
    (X.peel e Y Z).src = X.letter K (Y * Z) := by simp [peel, letter]
@[simp, wt] theorem tgt_peel (e : I ⊕ J ≃ K) (Y Z : C.Ob) :
    (X.peel e Y Z).tgt = X.letter I Y * X.letter J Z := by
  simp [peel, letter, mul_assoc]

@[simp, wt] theorem src_extract (e : I ↪ K) (Y : C.Ob) :
    (X.extract e Y).src = X.letter K Y := by simp [extract]
@[simp, wt] theorem tgt_extract (e : I ↪ K) (Y : C.Ob) :
    (X.extract e Y).tgt = X.letter I Y * X.letter (Rest e) 1 := by simp [extract]

@[simp, wt] theorem src_withCoeff (f : C.Arr) :
    (X.withCoeff I f).src = X.letter I f.src := by simp [withCoeff, letter]
@[simp, wt] theorem tgt_withCoeff (f : C.Arr) :
    (X.withCoeff I f).tgt = X.letter I f.tgt := by simp [withCoeff, letter]

theorem letter_def (I : Type*) [Fintype I] (Y : C.Ob) :
    X.letter I Y = (univ.ten fun _ : I => X) * Y := rfl

theorem letter_mul (I : Type*) [Fintype I] (Y Z : C.Ob) :
    X.letter I (Y * Z) = X.letter I Y * Z := (mul_assoc ..).symm

end Sheet.Ob
end OAI.NumberTheory.BSD.RADCOM
