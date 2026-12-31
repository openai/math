module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.FieldMeso

/-! # Single-field existence with a passenger property -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

open OC Separation

/-- As FieldMeso, but with extra predicate. -/
def FieldGain (Q : Arith → Prop) : Prop :=
  ∃ P : ClassPred, UniformMeso P ∧
    ∀ (F : LField) [NumberField.IsTotallyComplex F] (s : Scale), Function.Injective s.K →
      ∃ (R : Arith) (_ : LengthComplete R.N), R.Full ∧ R.Trimmed ∧
        P R.N ∧ Q R ∧ ∃ d : Data s R, d.Good F

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
