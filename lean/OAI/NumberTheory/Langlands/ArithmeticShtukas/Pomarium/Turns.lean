module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bow

/-! # Turning a path past previous contacts -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium

open CategoryTheory

/-- At the contact arriving after `i` previous steps, we can use
a whole path arrow **first**. -/
def Turns {C : TriCat.{0}} (a : Bow C) : Prop :=
  ∀ (i j : ℕ) (X : C), Nonempty (
    Arrow.mk ((a ^ j).β.app ((a ^ i).T.obj X)) ≅
      Arrow.mk ((a ^ i).T.map ((a ^ j).β.app X)))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium
