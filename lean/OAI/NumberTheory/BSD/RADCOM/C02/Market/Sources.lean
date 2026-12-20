module
public import OAI.NumberTheory.RankCircuits.Prism
public import OAI.NumberTheory.BSD.RADCOM.C02.Market.Supply
public import OAI.NumberTheory.RankCircuits.WAPI
import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Payload
import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Cut
import OAI.NumberTheory.RankCircuits.Sharp.Gates
import OAI.NumberTheory.RankCircuits.Sharp.Payload.Complete
import OAI.NumberTheory.RankCircuits.Sharp.Payload.Supply
import OAI.NumberTheory.RankCircuits.Rectangle.Probe.Rebate
import OAI.NumberTheory.RankCircuits.W.Layers
import OAI.NumberTheory.RankCircuits.Analytic.Step
import OAI.NumberTheory.RankCircuits.DeskTheory.Soil
import OAI.NumberTheory.RankCircuits.DeskTheory.Graft
import OAI.NumberTheory.RankCircuits.W.Rules
import OAI.NumberTheory.RankCircuits.Spindle.Prism
import OAI.NumberTheory.RankCircuits.Analytic.Zeta.PNT

open OAI.NumberTheory.RankCircuits Real NumberField
open DeskTheory Proof Sharp Protocols

namespace OAI.NumberTheory.BSD.RADCOM.Rostrum

public theorem prism : PrismAPI := OAI.NumberTheory.RankCircuits.prismAPI
public theorem wapi [PrismAPI] : Spectrum.WAPI := Spectrum.wapi_of_prism

-- Harvest part of RC's Bloom, reorganized to lighten imports.
private theorem harvest [PrismAPI] [Spectrum.WAPI]
    {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {S : Scene} (P : Setup K S) [Laws P] :
    Harvest P := by
  exact {
    high := fun _ _ s _ t => Fieldwork.high Zeta.basic s t
    highSub := Fieldwork.highSub Zeta.basic
    low := fun _ _ s _ t _ h => Fieldwork.low Zeta.basic s t h
  }

public theorem supplied [PrismAPI] [Spectrum.WAPI] : Supplied := by
  obtain ⟨C, hC, produce⟩ := gates Tint.encoderLocal Encoder.digitSupply Encoder.layouts
  refine ⟨paint (Studio.cutRate C hC) + 1, ?_, ?_⟩
  · unfold paint; linarith [Studio.cutRate_pos C hC]
  intro K _ _ _ S t P laws
  have := harvest P
  obtain ⟨ga, de⟩ := Analytic.analyticStep K S P laws inferInstance WPrism.rebates
  refine ⟨inferInstance, ?_⟩
  intro F _ _ _ _ ι
  have h : Studio P ι C := ⟨hC, produce K S t P laws ι⟩
  have payload := h.cut.payload (Studio.cutRate_pos ..) le_rfl
  refine ⟨HR.rad F, ?_⟩
  intro b narrow m pos w hw B ne small g hg
  have wide : HR.rad F ≤ exp w := hw.trans (by linarith [add_one_le_exp w])
  obtain ⟨x, tag, uses, e, bound⟩ := payload b narrow m pos w wide B ne small g hg
  refine ⟨x, tag, uses, e, bound.trans ?_⟩
  have := b.mu_pos
  unfold load
  gcongr 5
  nlinarith only [(disc m).2, rdLog_nonneg F]

end OAI.NumberTheory.BSD.RADCOM.Rostrum
