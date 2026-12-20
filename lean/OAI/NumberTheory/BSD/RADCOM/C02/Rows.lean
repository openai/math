module
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

structure Rows (ι : Type*) where
  carrier : ι → Type
  [fin : ∀ i, Fintype (carrier i)]
  [ne : ∀ i, Nonempty (carrier i)]

attribute [instance] Rows.fin Rows.ne

namespace Rows

variable {ι : Type*}

instance : CoeFun (Rows ι) (fun _ => ι → Type) := ⟨carrier⟩

/-- Make a constant row set. -/
abbrev const (ι : Type*) (X : Type) [Fintype X] [Nonempty X] : Rows ι where
  carrier _ := X

abbrev unit (ι : Type*) : Rows ι := const ι Unit

abbrev prod (A B : Rows ι) : Rows ι where
  carrier i := A i × B i

abbrev sum (A B : Rows ι) : Rows ι where
  carrier i := A i ⊕ B i

abbrev Gate (A B : Rows ι) := ∀ i, A i ≃ B i


namespace Gate

variable {A B C D : Rows ι}

abbrev refl (A : Rows ι) : A.Gate A := fun _ => .refl _
abbrev symm (e : A.Gate B) : B.Gate A := fun i => (e i).symm
abbrev trans (e : A.Gate B) (f : B.Gate C) : A.Gate C := fun i => (e i).trans (f i)

abbrev prod (e : A.Gate B) (f : C.Gate D) : (A.prod C).Gate (B.prod D) :=
  fun i => .prodCongr (e i) (f i)

abbrev sum (e : A.Gate B) (f : C.Gate D) : (A.sum C).Gate (B.sum D) :=
  fun i => .sumCongr (e i) (f i)

abbrev swap (A B : Rows ι) : (A.prod B).Gate (B.prod A) := fun _ => .prodComm _ _

abbrev assoc (A B C : Rows ι) : ((A.prod B).prod C).Gate (A.prod (B.prod C)) :=
  fun _ => .prodAssoc _ _ _

abbrev runit (A : Rows ι) : (A.prod (unit ι)).Gate A :=
  fun _ => .prodPUnit _

end Gate

end Rows
end OAI.NumberTheory.BSD.RADCOM
