module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.SlotsEmitterAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Aperture.EmitterRich
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReversalAPI.ReversalClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveReversePlaces.ReversePlaces
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Closure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeTrivial
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.SlotLaws.TapeLoss
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.RadTransferProof
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Slot
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.SetupAPI.Setup
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.QLProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TotalProof
import OAI.NumberTheory.Langlands.PNT.Hecke

/-!
# Closure: emitter slot-validity APIs
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape

open FundamentalCurve

theorem slotRichAPI : SlotRichAPI := by
  have := Arith.ReversalAPI.proved
  have := Arith.HaveTiltTrick.proved
  have := HaveReversePlaces.proved
  have := PNT.primeTheorem
  have := Jet.SlotAPI.proved
  have := Jet.SetupAPI.proved
  have : Aperture.JetInput := by
    constructor
    intro R _ P L t h f
    have := Arith.Bundle.haveQLoss R
    have := Arith.TotalKit.proved R
    have j := (h.trivial_phase Unit).jetSetup
    have s := j.slotLaws f
    exact ⟨_, j.label, s.toPacketLaws.radWindow (s.radLoss h j.label _)⟩
  exact Aperture.richAPI

theorem slotValidAPI : SlotValidAPI :=
  slotRichAPI.toSlotValidAPI

end OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape
