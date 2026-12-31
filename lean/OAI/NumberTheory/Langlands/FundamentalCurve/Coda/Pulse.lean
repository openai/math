module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Coda.AllDressed
public import OAI.NumberTheory.Langlands.FundamentalCurve.Coda.Venue
public import OAI.NumberTheory.Langlands.FundamentalCurve.Renewal.BeatTour
public import OAI.NumberTheory.Langlands.FundamentalCurve.Renewal.DrillBeat
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReturnDiagram
import OAI.NumberTheory.Langlands.ED.IsScore.ScoreOps

/-! # Training for renewal and pairing the probes -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Coda

open ArithmeticIntersections Arith ED
open scoped Ac

open Renewal Filter Topology
open scoped InnerProductSpace
attribute [local instance] InnerProductSpace.complexToReal

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable {S : Arith} {Q : PrimePlaces S} {t' : Tape Q L}
variable {l : t.Label G} {m : PrimeMotion P G} {s : Scalar R}
variable {l' : t'.Label G} {m' : PrimeMotion Q G} {s' : Scalar S}
variable {φ : Map R S}
variable [R.Full] [S.Full]
variable {U : UFrame ℕ} {p : Passage U (fun _ => R) S}
variable [Division]
variable {d : Type} [Fintype d]
variable {v : ListOf m s d}
variable {A : ℕ → Diagram d (m.horiz false).R.B}
local notation "V" => m.heightRep s false
local notation "J" => (fun _ : ℕ => encoder m s false 1)

theorem train (h : FixedClaims l m s) (v : ListOf m s d) : ∃ A, Trains m s v A :=
  h.approximates false 0 _ (fun x => (v x).2)

omit [MeasurableSpace G] [BorelSpace G] [IsCompactLie G] in
theorem drill (a : Trains m s v A) :
    Drill atTop m s false v 1 A where
  central i := fun _ => Commute.one_right _
  horizontal := a.horizontal
  peaks W := by
    have h := a.peaks W
    rw [(isScore_score _).zero] at h
    simp only [sub_zero] at h
    exact h
  marks x := by
    apply tendsto_subtype_rng.mpr
    refine (a.vec x).congr (fun n => ?_)
    simp only [Pi.one_apply, map_one]
    exact (m.D.sub.coe_hvec s false (a.horizontal n) x).symm

variable [Division.Laws] [PencilExtension.{0}] [LiftRules p]
variable (free : U.f ≤ atTop)
variable (here : Venue l m s) (there : Venue l' m' s')
variable (run : ScalarRunner p φ l m s l' m' s')
include free here run

omit [S.Full] in
theorem probe (a : Trains m s v A) (w : Place R)
    {y : V} {B : Diagram Unit R.B} (hb : s.Horizontal B) (e : s.vec B 1 = y.val) :
    TourTest p s' V v (drillRaise v A w) y (s'.vec (B.post φ.bundleAF) 1) := by
  have e₁ : GaussRat.toComplex ∘ (1 : Unit → GaussRat) = 1 := by ext; simp
  rw [← e₁]
  apply (((drill a).mono free).beat (here.ball false) w).test (pitch_of_runner run)
  rw [e₁]
  exact ⟨(similarity run.runnerMorph).horiz hb,
    _,⟨run.diag.some.fieldPass_iso .refl,fun _ => hb⟩, (fun _ => y), tendsto_const_nhds,
    fun _ => e.trans (encoder_one y).symm⟩

include there

theorem opening [VerticalAPI] [U.CI]
    (fix : FixedClaims l m s) (rates : SameRates l l') :
    Opening l m s l' m' s' p := by
  refine ⟨here.turf,there.turf,rates,fix.height,train fix,?_⟩
  intro d _ v A a w
  have beat := ((drill a).mono free).beat (here.ball false) w
  obtain ⟨_,tour,_⟩ := beat.tour (pitch_of_runner run)
  obtain ⟨_,ren⟩ := VerticalAPI.renewal run tour.valid
  exact ⟨tour.valid,_,ren,there.gala ren.toValid⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Coda
