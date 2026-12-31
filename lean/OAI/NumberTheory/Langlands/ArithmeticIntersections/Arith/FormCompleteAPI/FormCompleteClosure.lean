module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormCompleteAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PoleComplete
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LimitsAPI.LimitsClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagonalAPI.DiagonalClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ECFormComplete

/-! # Form completeness -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

public theorem FormCompleteAPI.proved : FormCompleteAPI := by
  have := LimitsAPI.proved
  have := DiagonalAPI.proved
  exact ⟨fun l _ => l.formComplete,
    fun h => FormComplete.of_ec h (fun l => l.formComplete)⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
