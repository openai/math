module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Renewal.BesselBound
public import OAI.NumberTheory.Langlands.FundamentalCurve.Renewal.Host.Encore
public import OAI.NumberTheory.Langlands.HostSetup
public import OAI.NumberTheory.Langlands.FundamentalCurve.RenewalBesselAPI
import OAI.NumberTheory.Langlands.Recurrence
import OAI.NumberTheory.Langlands.HilbRep.Precompact

/-! # Bessel, recurrence, fixed renewal -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith ED Renewal

section

variable [Division] [SetupPricesAPI]
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable [R.NeutralTensor]
variable {l : t.Label G} {m : PrimeMotion P G} {s : Scalar R}

theorem recurrent_of_bessel (h : l.RunSetup m) (c : Bool)
    (k : ∀ {f}, l.RegularLSC f → (m.heightRep s c).Bessel f (l.slotCost f)) :
    (m.heightRep s c).Recurrent := by
  obtain ⟨g, tip⟩ := h.exists_tip 1
  have echo (z) (hz : ∀ t, Commute z t) :=
    (m.heightRep s c).recurrent_of_compact_means
      (m.unitary_heightRep s c) hz g tip.pos
      (fun i => (k (tip.regular i)).isCompactOperator) tip.support
  exact ⟨(echo 1 (fun t => Commute.one_left t)).1, fun z hz => (echo z hz).2⟩

end

variable [Division] [Division.Laws] [PencilExtension.{0}]
variable [LimitsAPI] [DiagonalAPI] [RelAPI] [DeviationAPI]
variable [DanceFloorAPI] [HeightAPI] [SetupPricesAPI]
variable [RunnerAPI] [VerticalAPI]

theorem BesselAPI.of_renewal [FormCompleteAPI] [StageAPI] : BesselAPI where
  claims h hs := {
    bessel := bessel_bound h hs
    separable c := (recurrent_of_bessel h c (bessel_bound h hs c)).separable }

theorem FixedAPI.of_bessel [PennantAPI] [ParadeAPI] [ParadeLiftAPI] [BesselAPI] : FixedAPI where
  claims ec h hs := (h.host hs).fixedClaims
    (fun c => recurrent_of_bessel h c ((BesselAPI.claims h hs).bessel c)) ec

end OAI.NumberTheory.Langlands.FundamentalCurve
