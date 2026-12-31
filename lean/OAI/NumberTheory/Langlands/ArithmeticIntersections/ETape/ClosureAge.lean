module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.API
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.ReverseAge
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReversalAPI.ReversalClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveReversePlaces.ReversePlaces
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.ViaPrimal
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveTapeDepth.Depth

/-! Emitter tape closure. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape

instance : AgeAPI := by
  have := Arith.ReversalAPI.proved
  have := HaveReversePlaces.proved
  have := HaveTapeDepth.proved
  exact via_age

instance : DepthAPI := by
  have := Arith.ReversalAPI.proved
  have := HaveReversePlaces.proved
  have := HaveTapeDepth.proved
  exact via_depth

end OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape
