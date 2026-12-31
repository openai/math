module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Pricing
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Stage.PriceAssembly
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Forum.SeedStrong
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MatchPriceClosure

/-!
# Stabilization through price and seams
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

theorem stabilization : Stabilization := by
  let := matchPricing
  constructor
  intro G _ _ _ _ _ _ _ _ ι _ _ _ _ S T h
  exact T.priced_seed h (T.forum.seeded T.strong)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
