module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalProfileAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalProfileSlope
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Slope multiplicativity from length pairing

A local convolution formula for evaluated length implies the same for
truncated length (truncate the second input). Hence slope multiplicativity
by taking right derivatives.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac Topology
open Set Filter MeasureTheory

attribute [local instance] SlopeKit.proved

section

variable {R : Arith} {v : Place R} (e : v.Eval)

private theorem truncated (Y) (s u : ℝ) (h : 0 < s) :
    e.slope (v.reduce (-u) 0 Y) s =
      if s < u then e.slope Y s else 0 := by
  split_ifs with a
  · have eq (t : ℝ) (ht : t < u) :
        e.trace (v.reduce (-u) 0 Y) t = e.trace Y t := by
      rw [e.trace_reduce, zero_sub, neg_neg, min_eq_left ht.le]
    rw [Place.Eval.slope, Place.Eval.slope, max_eq_left h.le]
    exact Filter.EventuallyEq.derivWithin_eq
      (((eventually_lt_nhds a).filter_mono nhdsWithin_le_nhds).mono eq) (eq _ a)
  · rw [← e.done_iff]
    apply iSup_le
    intro t
    apply ENNReal.ofReal_le_ofReal
    rw [e.trace_reduce, e.trace_reduce, zero_sub, neg_neg, min_eq_right (not_lt.mp a)]
    exact e.trace_mono Y (min_le_right ..)

variable (pair : ∀ {X Y}, v.IsLocal X → v.IsLocal Y →
  e.len (X ⊗ₒ Y) = ∫ t in Ioi 0, e.slope X t * e.slope Y t)
include pair

private theorem clipped {X} (hx : v.IsLocal X) (Y) (u : ℝ) (hu : 0 ≤ u) :
    e.trace (X ⊗ₒ Y) u = ∫ t in (0:ℝ)..u, e.slope X t * e.slope Y t := by
  have cut (Z) : v.Killed u (v.reduce (-u) 0 Z) := by
    simpa only [width, zero_sub, neg_neg, max_eq_left hu] using v.killed_reduce (-u) 0 Z
  have eq : e.trace (X ⊗ₒ Y) u = e.len (X ⊗ₒ v.reduce (-u) 0 Y) := by
    change e.len (v.reduce (-u) 0 (X ⊗ₒ Y)) = _
    rw [← e.trace_eq_len (cut ..), ← e.trace_eq_len ((cut Y).tensor_left X)]
    exact e.trace_iso (tAssoc X Y (v.window (-u) 0)) u
  have g : EqOn (fun s => e.slope X s * e.slope (v.reduce (-u) 0 Y) s)
      ((Iio u).indicator (fun s => e.slope X s * e.slope Y s)) (Ioi 0) := by
    intro s hs
    beta_reduce
    rw [truncated e _ _ _ hs]
    simp [indicator, mul_ite]
  rw [eq, pair hx (v.isLocal_reduce ..), setIntegral_congr_fun measurableSet_Ioi g,
    setIntegral_indicator measurableSet_Iio,
    intervalIntegral.integral_of_le hu, integral_Ioc_eq_integral_Ioo]
  rfl

private theorem mult {X} (hx : v.IsLocal X) (Y) (t : ℝ) :
    e.slope (X ⊗ₒ Y) t = e.slope X t * e.slope Y t := by
  have cut (Z) : e.slope Z t = e.slope Z (max t 0) := by
    unfold Place.Eval.slope
    rw [max_eq_left (le_max_right t 0)]
  rw [cut (X ⊗ₒ Y), cut X, cut Y]
  generalize hm : max t 0 = a
  have ha : 0 ≤ a := hm ▸ le_max_right t 0
  let f := fun s => e.slope X s * e.slope Y s
  have fm : Antitone f := fun _ _ h => mul_le_mul
    (e.slope_anti X h) (e.slope_anti Y h) (e.slope_nonneg ..) (e.slope_nonneg ..)
  have g : HasDerivWithinAt (fun u => ∫ s in (0:ℝ)..u, f s) (f a) (Ici a) a :=
    intervalIntegral.integral_hasDerivWithinAt_right fm.intervalIntegrable
      fm.measurable.stronglyMeasurable.stronglyMeasurableAtFilter
      ((e.slope_right X a).mul (e.slope_right Y a))
  have g' := g.congr_of_mem (fun x h => clipped e pair hx Y x (ha.trans h)) self_mem_Ici
  rw [Place.Eval.slope, max_eq_left ha]
  exact (g'.mono Ioi_subset_Ici_self).derivWithin (uniqueDiffWithinAt_Ioi a)

end

public theorem SlopeTensor.of_pair (R : Arith)
    (pair : ∀ {v : Place R} (e : v.Eval) {X Y}, v.IsLocal X → v.IsLocal Y →
      e.len (X ⊗ₒ Y) = ∫ t in Ioi 0, e.slope X t * e.slope Y t) :
    SlopeTensor R :=
  SlopeTensor.of_local R (fun e _ Y t h _ => mult e (pair e) h Y t)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
