module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Garden.Booking
public import OAI.NumberTheory.Langlands.FundamentalCurve.Garden.Income
public import OAI.NumberTheory.Langlands.FundamentalCurve.Garden.Spring
public import OAI.NumberTheory.Langlands.FundamentalCurve.Garden.Voting
public import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.KitProof
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExistAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagonalAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LandingExists

/-! # Vertical renewal theorem -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Garden

open ArithmeticIntersections Arith ED
open scoped Ac

variable [Division] [Division.Laws] [PencilExtension.{0}]
variable [ProvisionAPI] [Jet.SetupAPI]
variable [SetupPricesAPI] [HaveTapeExact] [HaveTapeDepth]
variable [RatesAPI]
variable [FormCompleteAPI] [FormTorsionCompleteAPI]
variable [TapeMap.PhaseAPI] [LimitSpecAPI]
variable [EvalMPAPI] [LimitsAPI] [DiagonalAPI]
variable [KernelAPI]
variable [Jet.SpecializationAPI] [SlotsAPI] [Jet.ExtendedDegreeAPI]
variable [RelAPI] [Voucher.BookingAPI] [DeviationAPI] [Mix.FairAPI]

theorem vertical : VerticalRenewal := by
  intro G _ _ _ _ _ L I U R P t _ l m s _ h hs
  let := h.ambient
  have src := terrain h hs
  refine {
    limit := ?_
    diagonal := fun {_} u =>
      letI := ambient h u
      ⟨inferInstance,FormCompleteAPI.limit u,DiagonalAPI.wide u⟩
    places := fun diag _ a => vote_places diag a
    ballot := fun diag _ valid eq => vote h hs diag valid eq
    primavera := ?_ }
  · obtain ⟨_,u,_⟩ := LimitsAPI.wide U (fun _ => R)
    exact ⟨_,⟨u⟩⟩
  intro S u φ Q t' l' m' s' _ b
  have tgt := terrain b.fair b.right_valid
  have r := b.fair_rates
  refine ⟨src,tgt,r,?_,?_⟩
  · intro w f hf
    have hf' : l'.SlotOK 0 f := r.slotOK ▸ hf
    rw [tgt.prices.deg (hf'.all_width w),src.prices.deg (hf.all_width w),
      r.cost hf.eligible]
  intro d _ X seed
  let := RelAPI.lifts u.pass
  obtain ⟨F,J,a,eq,j,⟨e⟩⟩ := book b (Voucher.kit h) seed
  exact ⟨F,spring h.provision tgt r u.exists_lands (gala tgt a) eq j e⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Garden
