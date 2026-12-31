module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MatchPrice
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Forum.CoinResidual

/-!
# Closure: column and match pricing
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

theorem columnLaw : ColumnLaw := by
  constructor
  intro G _ _ _ _ _ _ _ _ ι _ _ _ S T j B Z b p a f hf h
  exact T.forum.column b a hf h

theorem matchPricing : MatchPricing := by
  constructor
  intro G _ _ _ _ _ _ _ _ ι _ _ _ S T gen j p z Y D h
  obtain ⟨P⟩ := Forum.Probe.nonempty T.strong.weak j p z
  suffices k : P.Balance Y D from k.bid
  induction h with
  | flat f a => exact P.balance_flat f a
  | tri hq w hf m a b => exact P.balance_chart gen hq w hf m a b
  | sup _ _ x y => exact x.sup y

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
