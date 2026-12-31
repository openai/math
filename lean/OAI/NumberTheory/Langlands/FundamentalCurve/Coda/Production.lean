module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Coda.Applause
public import OAI.NumberTheory.Langlands.FundamentalCurve.RenewalBesselAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormCompleteAPI

/-! # Fixed renewal -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Coda

open ArithmeticIntersections Arith ED
open scoped Ac

open Renewal Filter Cardinal

variable [Division] [Division.Laws] [PencilExtension.{0}]
variable [SetupPricesAPI] [ProvisionAPI] [RatesAPI] [SlotsAPI]
variable [HaveTapeExact] [HaveTapeDepth] [Jet.SetupAPI]
variable [DanceFloorAPI] [HeightAPI] [PennantAPI] [ParadeAPI] [ParadeLiftAPI]
variable [TapeMap.PhaseAPI] [EvalMPAPI]
variable [VerticalAPI] [BesselAPI] [FixedAPI] [RunnerMorphAPI] [RunnerAPI]
variable [RelAPI] [FormCompleteAPI]

theorem curtain
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
      [IsCompactLie G]
    {L : ℝ}
    {R : Arith} {P : PrimePlaces R} {t : Tape P L}
    {l : t.Label G} {m : PrimeMotion P G} {s : Scalar R}
    [R.Full] (ec : ∃ Λ, R.EC Λ) (h : l.RunSetup m) (hs : s.Valid) :
    Curtain l m s := by
  have fix := FixedAPI.claims ec h hs
  have here := venue h hs
  refine ⟨h,here.turf,fix.height,train fix,?_,?_⟩
  · intro d _ v
    obtain ⟨_,hv⟩ := fix.parade v
    exact ⟨_,here.number hv⟩
  · intro U free S Lg _ _ j φ a diag
    have : U.CI := ⟨id,tendsto_id'.mpr free⟩
    have := FormCompleteAPI.limit a
    refine ⟨RunnerAPI.forward h hs diag,?_⟩
    intro Q t' l' m' s' run
    have there := venue run.right run.right_valid
    have := (BesselAPI.claims h hs).separable false
    exact ⟨opening free here there run fix run.toRunner.rates,
      fun large ret => finale free here there run large ret⟩

theorem production [LimitsAPI] [DiagonalAPI] : FixedRenewal := by
  intro R _ Λ ec
  have := ec.full
  constructor
  · have large := ec.large.cof_gt
    obtain ⟨_,_,_,_,_,full,tr,_,diag,ret⟩ := ec.smallLimit UFrame.omega
      (mk_le_aleph0.trans_lt (aleph0_lt_continuum.trans large))
    exact ⟨_,_,_,_,_,_,_,UFrame.omega_le_atTop,full,tr,diag,large,ret⟩
  · exact fun h hs => curtain ⟨_,ec⟩ ⟨h,ec.full,ec.trimmed,FormCompleteAPI.ec ec⟩ hs

end OAI.NumberTheory.Langlands.FundamentalCurve.Coda
