module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.PricingAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.BillingMixed
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.EpochClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.EnergizationClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveHorizonFrob
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveGroupingKit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ModesClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.ArchPrice

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Price

theorem pricingTheory : PricingTheory := by
  have := Arith.EvalRank.proved
  have := epochTheory
  have := Packet.energization
  have := haveHorizonFrob
  have := Arith.haveGroupingKit
  have := modesTheory.{0}
  have := archPriceTheory
  exact pricingTheory_of fun _ => inferInstance

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Price
