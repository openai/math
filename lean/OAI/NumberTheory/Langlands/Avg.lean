module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Purse
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle.Mean

/-!
# Averaged bank shifts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle

open LatticeModifications Sweep

/-- Same as `Worth.Mask S`. -/
abbrev Puddle {F : Type} [Field F] [NumberField F] (S : FieldSetup F) :=
  Jordan (Offset.Haar S.n F S.b)
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope

open ArithmeticShtukas.Mizzle

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}

variable (l : S.Scope p)

/-- `v` is the Ω-average of the shifted weights of `w`.
Positive-mass convention (`Mean.pos`). -/
def Avg (Ω : Puddle S) (w v : l.Weight) : Prop :=
  l.Bank w ∧ l.Bank v ∧
  ∃ f : Offset S.n F → l.Weight,
    ContinuousOn f (closure (Ω : Set _)) ∧
    (∀ x ∈ Ω, l.Bank (f x)) ∧
    (∀ x ∈ Ω, ∀ d, (f x).val d = w.val (l.geometry.shift d x)) ∧
    Mean Ω f v

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope
