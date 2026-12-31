module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.PrimeAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.FromRead
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveCanSpec.CanSpecClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveGroupingKit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.PriceClosureAperture

/-!
# Closure for PrimeSlotAPI
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Price

theorem PrimeSlotAPI.proved : PrimeSlotAPI := by
  have := Arith.HaveCanSpec.proved
  have := Arith.haveGroupingKit
  have := apertureTheory
  exact prime_slot_api

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Price
