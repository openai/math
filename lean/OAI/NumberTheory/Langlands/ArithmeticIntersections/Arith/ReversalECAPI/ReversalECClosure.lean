module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ConjugationAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TurnProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ScaleStrong
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ConjugationAPI.ConjugationClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReversalAPI.ReversalClosure

/-! # EC reversal closure -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

public theorem ReversalECAPI.proved : ReversalECAPI := by
  have := ConjugationAPI.proved
  have := ReversalAPI.proved
  exact ⟨fun {_ _} r {_} h => r.ec h,fun h t => h.scale t⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
