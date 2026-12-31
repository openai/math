module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.StructureAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.ReversalAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Structured
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Turns

/-! Emitter tape closure. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape

instance : ReversalAPI := by
  exact ReversalAPI.proved

instance : StructureAPI := by
  exact StructureAPI.proved

end OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape
