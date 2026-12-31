module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Island
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RX.Mark
public import OAI.NumberTheory.Langlands.DoorWindow

/-!
# Trajectory mark convention for corridors
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications FieldSetup

variable {F : Type} [Field F] [NumberField F]
    {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}

/-- Use slot upper bound h₁ at either end. -/
abbrev Island.mark (i : Island l y) (e : Bool) : RX.Mark p :=
  ⟨i.v.a, i.z e, Cloud.normalize i.W, i.h₁⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas
