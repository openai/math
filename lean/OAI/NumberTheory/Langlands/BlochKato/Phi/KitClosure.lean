module

public import OAI.NumberTheory.Langlands.BlochKato.Phi.Book
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Pricing
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.ArchPrice
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReadKit.ReadKitClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveCanSpec.CanSpecClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveGroupingKit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.SlotLossAPI.SlotLossClosure

/-!
# Closure of theory inputs for the winding formula
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Phi

open ArithmeticIntersections Price

theorem kit : Kit := by
  have := Arith.HaveCanSpec.proved
  have := Arith.haveGroupingKit
  have := pricingTheory
  have := archPriceTheory
  have : PriceKit := {}
  have := SlotLossAPI.proved
  have := Arith.ReadKit.proved
  exact {}

end OAI.NumberTheory.Langlands.BlochKato.Phi
