module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Pave.Api
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Pave.RealizationProof
import OAI.NumberTheory.Langlands.Search.PayloadClosure

/-! Closure of Pavement theory. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Pave

theorem closure : Theory := by
  have := Search.payloadResults
  exact theory

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Pave
