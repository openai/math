module
public import OAI.NumberTheory.BSD.RADCOM.C08.Split.Venue
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.ProductDefs

/-!
# Task: existence of venues on given colors
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Split
open Sheet

/-- Infinite divisibility property (we prove it via saturation). -/
def Tail (C : Sheet) [C.Tensor] [C.Length] : Prop :=
  ∀ E : ℕ → C.Ob, (∀ i, 0 < (E i).rk) →
  ∃ F : ℕ → C.Ob, 0 < (F 0).rk ∧ ∀ i, ∃ a : C.Arr,
    (a :ₒ E i * F (i + 1) ⟶ F i) ∧ a.Iso

class VenueTask : Prop where
  finite {C : Sheet} [C.Tensor] [C.Rectangle] [C.Length] [C.ProductLength]
      {ι : Type} [Finite ι] (X : ι → C.Ob) (h : ∀ i, 0 < (X i).rk) :
    ∃ V : Venue C ι, ∀ i, X i = V.w.obj {i}
  countable {C : Sheet} [C.Tensor] [C.Rectangle] [C.Length] [C.ProductLength]
      {ι : Type} [Countable ι] (X : ι → C.Ob) (h : ∀ i, 0 < (X i).rk) (c : Tail C) :
    ∃ V : Venue C ι, ∀ i, X i = V.w.obj {i}

end OAI.NumberTheory.BSD.RADCOM.Split
