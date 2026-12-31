module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Festival
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.BoundaryProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.RampClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveGroupingKit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.PaintClosure
import OAI.NumberTheory.Langlands.Jensen.GraphedClosure

/-! # Boundary principle closure -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta

attribute [local instance]
  Arith.haveGroupingKit Reel.paintAPI Jensen.GraphedAPI.proved rampAPI

public theorem boundaryPrinciple : BoundaryPrinciple := by
  exact boundaryOf Arith.HaveGroupingKit.grouping

public theorem festivalPrinciple : FestivalPrinciple := by
  exact festivalOf Arith.HaveGroupingKit.grouping

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta
