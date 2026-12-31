module

public import OAI.NumberTheory.Langlands.BlochKato.Motif.Law
import OAI.NumberTheory.Langlands.BlochKato.Motif.Counter.Settlement
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.DivisorTheoryClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MatchPriceClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.PricingClosure

/-!
Closure: D6 crop + price theorem.
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Motif

open ArithmeticIntersections

theorem pricing : Pricing := by
  let := Packet.divisorTheory
  let := Packet.matchPricing
  let := Packet.stabilization
  exact Counter.pricing

end OAI.NumberTheory.Langlands.BlochKato.Motif
