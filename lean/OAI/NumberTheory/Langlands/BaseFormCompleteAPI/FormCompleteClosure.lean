module

public import OAI.NumberTheory.Langlands.FormComplete
import OAI.NumberTheory.Langlands.Base.Coherent
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormCompleteAPI.FormCompleteClosure

/-! Closure via form completeness for EC. -/

namespace OAI.NumberTheory.Langlands

open ArithmeticIntersections

public theorem BaseFormCompleteAPI.proved : BaseFormCompleteAPI := by
  have := Arith.FormCompleteAPI.proved
  exact ⟨fun B _ => Arith.FormCompleteAPI.ec B.exists_ec.choose_spec⟩

end OAI.NumberTheory.Langlands
