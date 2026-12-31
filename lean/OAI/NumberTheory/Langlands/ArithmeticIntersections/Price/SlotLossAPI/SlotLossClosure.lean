module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.SlotLossAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.FromRead
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReadKit.ReadKitClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.PrimeSlotAPI.PrimeSlotClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveCanSpec.CanSpecClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveGroupingKit

/-!
# Closure for SlotLossAPI
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Price

theorem SlotLossAPI.proved : SlotLossAPI := by
  have := Arith.HaveCanSpec.proved
  have := Arith.haveGroupingKit
  have := PrimeSlotAPI.proved
  have := Arith.ReadKit.proved
  exact slot_loss_api

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Price
