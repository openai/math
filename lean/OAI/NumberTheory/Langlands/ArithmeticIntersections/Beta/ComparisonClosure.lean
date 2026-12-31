module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Comparison
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.ComparisonProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.RampClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.ChamberClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveGroupingKit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveSolarGrouping.SolarRestrictionProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalClosure
import OAI.NumberTheory.Langlands.Digit.Closure
import OAI.NumberTheory.Langlands.Rack.TransferClosure
import OAI.NumberTheory.Langlands.Rack.Law

/-! # Blade comparison closure -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta

attribute [local instance]
  Arith.haveGroupingKit Arith.HaveSolarGrouping.proved Arith.EvalRank.proved
  Digit.api Rack.natTransferWorks Rack.transferAPI rampAPI

public theorem fineBladePrinciple : FineBladePrinciple := by
  exact fineBladeOf Arith.HaveGroupingKit.grouping

public theorem bladePrinciple : BladePrinciple := by
  exact fineBladePrinciple.blade chambers

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta
