module

public import OAI.NumberTheory.EffectiveVojta.ContactTest
public import OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.HeightCriterion

/-!
# Contact costs

A relation on encoded data specifies the contribution of finite places
to a possible counterexample in the proof search.
-/

@[expose] public section

open OAI.NumberTheory.Transcendence.Arith

namespace OAI.NumberTheory.EffectiveVojta

variable {F : Type} [Field F] [NumberField F]

/-- A charge that would cover the places of positive test. At infinite
places we don't care about the test, as the step is already zero. -/
def ContactReading (C : ContactCode) (β : F) (xs : List F) (h : ℝ) : Prop :=
  ∃ c : Place F →₀ ℝ,
    h = (∑ᶠ v : Place F, v.weight * c v) ∧
    0 ≤ c ∧
    ∀ v : Place F, C.Test β xs (fun a => v.abv a ≤ 1) → OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.step v ≤ c v

end OAI.NumberTheory.EffectiveVojta
