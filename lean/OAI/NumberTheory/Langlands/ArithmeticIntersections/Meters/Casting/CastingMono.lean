module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Casting
public import OAI.NumberTheory.Langlands.RayDefs
import OAI.NumberTheory.Langlands.IsGeoLine.ParallelTest

/-! # Parallelism tests -/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Casting

variable {K : LabelKit} {C : Ac.{0}} [Tensor C] [Rows C]
    {S : Script K} {p : Nat.Primes} {T : LMS C} {F : SGFun K.groupoid (Row.core C)}
    {P : Casting S p T F} {rate : Lab K → ℝ} {m : ℝ}

/-- The thermal calibration condition. -/
structure Line (P : Casting S p T F) (rate : Lab K → ℝ) (m : ℝ) : Prop where
  zero (A) : P.anchor A 0 = 0
  line (A) : IsGeoLine (P.anchor A)
  speed (A) : dist (P.anchor A 1) 0 ^ 2 = m * rate A

variable (h : P.GoodAt rate m .always) (hl : P.Line rate m)
include h hl

theorem sample_sq (i) :
    dist (P.sample i) 0 ^ 2 = m * S.samples.sq i := by
  have H : dist (P.sample i) (P.anchor _ 0) ^ 2 = _ := h (.sample i 0)
  simpa [hl.zero] using H

theorem shot_sq (i t) :
    dist (P.shot i t) 0 ^ 2 = m * ((t:ℝ)^2 * S.shots.mass i) := by
  have H : dist (P.shot i t) (P.anchor _ 0) ^ 2 = _ := h (.shot i t 0)
  simpa [hl.zero] using H

theorem parallel_sample (i) :
    GeoParallel (P.anchor _) (P.sample i) := by
  have H (u) : dist (P.sample i) (P.anchor _ u) ^ 2 = _ := h (.sample i u)
  rw [(hl.line _).parallel_test]
  intro t; rw [H, H, H, hl.zero, hl.speed]
  ring

theorem parallel_shot (i t) :
    GeoParallel (P.anchor _) (P.shot i t) := by
  have H (u) : dist (P.shot i t) (P.anchor _ u) ^ 2 = _ := h (.shot i t u)
  rw [(hl.line _).parallel_test]
  intro t; rw [H, H, H, hl.zero, hl.speed]
  ring

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Casting
