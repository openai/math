module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Bower.Bough
public import OAI.NumberTheory.Langlands.FundamentalCurve.BallotAPI.RenewalBallotAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Renewal.Stage
public import OAI.NumberTheory.Langlands.FundamentalCurve.Garden.Voting
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExistAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagonalAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RelAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeviationAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SourceAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.OptimizationAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.CoreAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.VerticalProof
import OAI.NumberTheory.Langlands.FundamentalCurve.Renewal.TourStage
import OAI.NumberTheory.Langlands.BallroomSetup
import OAI.NumberTheory.Langlands.UFrame.NSABasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Renewal.DrillExists
import OAI.NumberTheory.Langlands.FundamentalCurve.Renewal.DrillBeat
import OAI.NumberTheory.Langlands.FundamentalCurve.Renewal.BeatTour
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Phase.PhaseChapter

/-!
# Bessel over ambient arithmetics

For an ambient which is also form-complete, on its actual horizontal
height, we prove the estimate by the same method as in the full trimmed
case. We once again renew drilled lists and use the sharp test. This time
we renew in a wide ultrapower; we can use `BallotAPI` for the renewal.
Then we pass to models for a general ambient.
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Bower

open ArithmeticIntersections Arith ED Extension Renewal

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable [R.Ambient]
variable {l : t.Label G} {m : PrimeMotion P G} {s : Scalar R}

local notation "U" => UFrame.omega

variable [LimitsAPI] [DiagonalAPI] [FormCompleteAPI] [LimitSpecAPI]
variable [FormTorsionCompleteAPI] [TapeMap.PhaseAPI]

private lemma canopy (h : l.UnitPhase m) (hs : s.Valid) :
    ∃ (S : Arith) (p : Passage U (fun _ => R) S) (f : Map R S)
      (Q : PrimePlaces S) (t' : Tape Q L) (l' : t'.Label G),
      ∃ m' s', S.FormComplete ∧ ScalarBallot p f l m s l' m' s' := by
  obtain ⟨S,u,_⟩ := LimitsAPI.wide U (fun _ => R)
  obtain ⟨_,⟨dg⟩⟩ := DiagonalAPI.wide u
  obtain ⟨Q,v,eq,_⟩ := Garden.vote_places dg h.tape.places
  obtain ⟨_,_,_,_,b⟩ := Garden.vote ⟨h,inferInstance⟩ hs dg v eq
  exact ⟨_,_,_,_,_,_,_,_,FormCompleteAPI.limit u,b⟩

variable [Division] [Division.Laws] [PencilExtension.{0}]
variable [BasedLifts] [BasedTestAPI] [BasedUniqueAPI] [RelAPI] [BallotAPI]
variable [DeviationAPI] [HeightAPI] [ProvisionAPI]
variable [StageAPI] [SetupPricesAPI] [EvalMPAPI] [RatesAPI]

-- Compare `Renewal.bessel_bound` and `bessel_of_tour`.
private theorem complete [R.FormComplete]
    (h : l.UnitPhase m) (hs : s.Valid) (g) (hg : l.RegularLSC g) :
    (m.heightRep s true).Bessel g (l.slotCost g) := by
  obtain ⟨S,p,f,Q,t',l',m',s',-,b⟩ := canopy h hs
  let := b.ambient
  rw [b.fair_rates.cost hg.eligible]
  refine (StageAPI.fair b.right b.right_valid).bessel_of_stage ?_
    (b.fair_rates.regularLSC ▸ hg)
  intro d _ v
  -- Drill the list and produce a tour.
  have prov (c) := ProvisionAPI.get ⟨h,inferInstance⟩ c (fun _ => inferInstance)
  have floor : DanceFloor m :=
    ⟨inferInstance,(prov true).optimizer,(prov true).regular,
      fun c => (prov c).horiz, fun c => (prov c).compatible, fun c => (prov c).translate⟩
  have ball := floor.ballroom h inferInstance hs true
  obtain ⟨q,A,drill⟩ := ball.drill v
  have beat := (drill.mono UFrame.omega_le_atTop).beat ball (P.place ⟨2,Nat.prime_two⟩)
  have pitch : Pitch p s s' := ⟨hs,b.right_valid,
    fun r => (b.diag.some.unit_mor _).trans (b.scalar r)⟩
  obtain ⟨_,tour,_⟩ := beat.tour pitch
  -- Renew.
  have code (D : Raise ℕ m false d) (valid : D.Valid p s') : ∃ F, D.Renews p l' m' s' F := by
    obtain ⟨_,F,_,_,k,_⟩ := BallotAPI.many b (fun _ : Unit => D) (fun _ => valid)
      D.v D.c (fun _ => rfl) (fun _ => rfl)
    exact ⟨F (),k ()⟩
  obtain ⟨F,hf⟩ := vertical_of_code floor code tour.valid
  exact ⟨F,_,tour.stage hf,tour.norm⟩

variable [Resolutions] [HaveTapeSource] [OptimizationAPI] [TapeMap.CoreMapAPI]

public theorem overstory (h : l.UnitPhase m) (hs : s.Valid)
    (models : ∀ c, ∃ M : Model m.D, Valid m.D c M ∧
      M.R.Coherent ∧ M.R.Trimmed ∧ M.R.IsDense) :
    BowerLevel l m s := by
  obtain ⟨_,_,_,_,_,_,_,_,form,b⟩ := canopy h hs
  let := b.ambient
  refine under_bough b ?_ (complete b.right b.right_valid) models
  apply h.toPhase.carries_cosparse b.right.toPhase b.strong
  have hm : m.retained ∈ cosparse := h.motion.sparse
  filter_upwards [hm] with p hp using ⟨b.place p,b.motion hp⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Bower
