module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection.Realization
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.Criterion
public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Generation

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection

/-!
# Flag generation from geometric Hodge detectors
-/

open Matrix
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.NumberTheory.Transcendence.Groups (FI)
open Transport HodgeMetric Availability Period Nonstandard

variable [Tangent.Current]

open FlagRealization DegreeEstimates

variable [HodgeMetric.Rules]

theorem generationCriterion [CurveDetection.CurveCriterion] (R : Predicate) (c : Criterion R) :
    CurveDetection.GenerationCriterion (Native R) := by
  refine ⟨fun _ _ => DetectorFamily, fun _ _ _ h => CurveDetection.CurveCriterion.detectorFamily h, ?_⟩
  intro i X gw hx u hu
  constructor
  · unfold Native
    eventually M =>
    have := ‡AutWorld.event
    have := ‡TwoAdic.event
    exact (‡c ☆(SystemData.mk i X) False (by transfer; exact hx)
      (‡(limitedSize_fixed ⟨i,X⟩ hx))
      (by apply ‡(DetectorFamily.hasDetectors ⟨i,X⟩ hx gw u hu False False.elim))).1
  · intro t ht
    unfold Native
    eventually M =>
    have := ‡AutWorld.event
    have := ‡TwoAdic.event
    have h := (‡c ☆(SystemData.mk i X) True (by transfer; exact hx)
      (‡(limitedSize_fixed ⟨i,X⟩ hx))
      (by apply ‡(DetectorFamily.hasDetectors ⟨i,X⟩ hx gw u hu True (fun _ => ⟨t,ht⟩)))).2 trivial
    refine Eq.mp (congrArg (fun Z => R Z) ?_) h
    transfer; rfl
