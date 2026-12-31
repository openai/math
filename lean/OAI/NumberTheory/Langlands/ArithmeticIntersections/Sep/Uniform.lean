module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Sep
public import OAI.NumberTheory.Langlands.OCRealization
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full

/-! # Absolute thresholds on separating reduced arithmetics -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

def UniformAPI : Prop :=
  ∃ D : ℝ → ℕ, ∀ (R : Arith) [R.Full] (D'), R.SeparatesAbove D' →
    ∀ (s : OC.Scale) (F : LField) (d : OC.Data s R), d.Good F →
    R.SeparatesAbove D

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
