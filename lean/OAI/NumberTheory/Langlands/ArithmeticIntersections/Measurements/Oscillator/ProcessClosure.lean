module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Process
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Helpers
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.DAG
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Plan.Price

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator

theorem process [Literal.Helpers] [Literal.DAGTheorem] : Process := by
  exact {
    valid := fun f d c _ _ hm ht ↦ Plan.valid_plain f d c hm ht
    validGate := fun f d c _ _ _ hm ht hg ↦ Plan.valid_gate f d c hm ht hg
    feedback := fun law d c _ _ _ hm ht hg _ _ _ u v sep ↦
      Plan.feedback d c hm ht hg u v sep law
    growth := fun law _ _ hm ht ↦ Plan.growth law hm ht
  }

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator
