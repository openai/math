module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Unique
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormLip

/-! Affine and degree-preserving maps qualify for the based comparison lifts. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

variable {R S : Arith}

theorem AddMap.Affine.continuousForms {m : AddMap R S} {a b : ℝ} (h : m.Affine a b) :
    m.ContinuousForms :=
  fun X => (h.uniformContinuous_form X).continuous

theorem Map.continuousForms (m : Map R S) : m.ContinuousForms :=
  fun X => (m.uniformContinuous_form X).continuous

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
