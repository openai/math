module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.ColorAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.PricingAPI
public import OAI.NumberTheory.Langlands.PriceArchAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ApertureAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Spindle.Places
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveGroupingKit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.ScalarOffset.ScalarClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.ColorTheory.ClosesProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Structured

/-!
# Offset color theory closure
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open scoped Ac
open Arith

open Price

instance [PricingTheory] [ArchPriceTheory] [ApertureTheory] : ColorTheory := by
  have := Spindle.botPlaces
  have := Spindle.projKit
  have := haveGroupingKit
  have := ETape.StructureAPI.proved
  have := ScalarOffset.proved
  exact ColorTheory.of_price HaveGroupingKit.grouping

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
