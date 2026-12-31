module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Scope.SunAPI
import OAI.NumberTheory.Langlands.RankedMoments
import OAI.Geometry.Langlands.RelativeDisplacement
import OAI.NumberTheory.Langlands.BTBasic

/-!
# Clamp test

Compare an element of a sunny room with the sunny element scaled
by a nonnegative factor. Norm comparison follows by integrating gaps;
tests at rational strikes suffice.
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Section.Scope

open Geometry.Langlands

open MeasureTheory Set

variable {L W : Type} [CompleteLattice L] [Ranked L] [CutOK L] [Lattice W]
    [SunAPI] {R : Scope L W} (h : R.Valid)

include h

theorem Valid.sun_call (X : Score2 L) {m} (hm : 0 ≤ m) (t : ℝ) :
    gap (R.sun (X.scale m)) (shift 0 (m*t)) = m * ∫ v, max (v - t) 0 ∂X.law := by
  rw [← integral_max_displacement, h.sf.sun_law, Score2.toScore_scale, (X.toScore.realizes.scale hm).law, Score.law_grid,
    integral_map (by fun_prop) (by fun_prop), ← integral_const_mul]
  simp_rw [mul_max_of_nonneg _ _ hm, mul_sub, mul_zero]

theorem Valid.dist_le_of_call {X : Score2 L} {m} (hm : 0 ≤ m) {y : R.Room} (hy : 0 ≤ y)
    (test : ∀ t : ℚ, (0 : ℝ) ≤ t → gap y (shift 0 (m*t)) ≤ m * ∫ v, max (v - t) 0 ∂X.law) :
    dist y 0 ≤ m * dist X 0 := by
  rcases hm.eq_or_lt with he|hm'
  · subst m
    have : gap y 0 ≤ 0 := by simpa using test 0 (by simp)
    rw [hy.antisymm' (gap_eq_zero.mp (le_antisymm this (gap_nonneg ..)))]
    simp
  let z := R.sun (X.scale m)
  have step (t : ℝ) : gap y (shift 0 (m * max t 0)) ≤ gap z (shift 0 (m * max t 0)) := by
    induction t using (Rat.denseRange_cast (𝕜 := ℝ)).induction_on with
    | hp => exact isClosed_le ((continuous_gap_shift y 0).comp (by fun_prop)) ((continuous_gap_shift z 0).comp (by fun_prop))
    | ih t =>
      rw [h.sun_call X hm]
      simpa using test (max t 0) (by simp)
  calc
    dist y 0 ≤ dist z 0 := by
      rw [dist_eq_d₂, dist_eq_d₂, d₂, d₂]
      refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by norm_num))
      · refine setIntegral_mono_on (BT.integrable_gap ..) (BT.integrable_gap ..)
          measurableSet_Ici (fun t ht => ?_)
        have le : 0 ≤ shift y t := (shift_zero _).symm.trans_le (shift_mono hy ht)
        exact (gap_eq_zero.mpr le).trans_le (gap_nonneg ..)
      · refine setIntegral_mono_on (BT.integrable_gap ..) (BT.integrable_gap ..)
          measurableSet_Ici (fun t ht => ?_)
        have := step (t / m)
        rwa [max_eq_left (div_nonneg ht hm), mul_div_cancel₀ _ hm'.ne'] at this
    _ = m * dist X 0 := by
      rw [h.sf.sun_norm]
      simpa only [Score2.dist_eq, Score2.toScore_zero, Score2.toScore_scale, Score.zero_scale]
        using Score.d2_scale X.toScore 0 hm

end OAI.NumberTheory.Langlands.BlochKato.Section.Scope
