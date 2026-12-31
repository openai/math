module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NarrowAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Narrow.Tower
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TileAPI.TileClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GoodModelClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LimitsAPI.LimitsClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagonalAPI.DiagonalClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeviationClosure

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

public theorem NarrowAPI.proved : NarrowAPI := by
  have := TileAPI.proved
  have := GoodModelAPI.proved
  have := LimitsAPI.proved
  have := DiagonalAPI.proved
  have := DeviationAPI.proof
  exact Narrow.proof

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
