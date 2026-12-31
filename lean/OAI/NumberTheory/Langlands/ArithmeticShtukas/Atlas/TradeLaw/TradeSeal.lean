module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Atlas.Trade
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Atlas.Transaction
import OAI.NumberTheory.Langlands.Price.MultiPullClosure
import OAI.NumberTheory.Langlands.Probe.Closure
import OAI.NumberTheory.Langlands.Price.BrodyProof
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.CloseWinch
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.CloseInk
import OAI.NumberTheory.Langlands.LatticeModifications.SealClose
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera.ResolveLaw.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.SummerLaw
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Carousel.Closure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.SlotLaw.OpenSlot
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.ArchLaw.Warm
import OAI.NumberTheory.Langlands.LatticeModifications.ClosePrism
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Rollout.ToolsProof
import OAI.NumberTheory.Langlands.ULPlan.Complete

/-!
Activation of `transaction`.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Atlas

open LatticeModifications

attribute [local instance]
  Podium.SlotLaw.proved Podium.ArchLaw.proved Galley.strapLaw
  Emission.Years.SummerLaw.proved havePrismLaw
  Price.multiPullAPI_closed sealLaw Carousel.seatLaw
  Galley.winchLaw Galley.inkLaw Price.brody_closed
  PIT.Rollout.tools Camera.ResolveLaw.proved

public theorem TradeLaw.proved : TradeLaw := by
  constructor
  intro K _ _ S r a o e g Λ _ u p _ s d x y _ _ _ X Y sx sy
  have : LengthComplete a.br.Ws.C := inferInstanceAs (LengthComplete a.br.deck.cat)
  exact transaction sx sy

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Atlas
