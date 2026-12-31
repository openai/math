module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello.Jet
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# The critical-mass free layer

A smooth unit-mass profile as in II `TR:free-profile`, with
parameters chosen to make the simplex contribution small even after
crude exponential overcounts of packing states/faces.

Work in leaf units. We use an up-step which is Lipschitz in the
coordinate exp(-x); this avoids probability mixtures. Take a long
plateau to achieve a tiny relative constant.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello

open scoped ContDiff
open Real MeasureTheory

namespace Free

def T : ℝ := 10000 * Jet.stepBound 1 * Real.exp 2 + 10

lemma T_ge : 10 ≤ T := by
  have : 0 ≤ Jet.stepBound 1 := zero_le_one.trans (Jet.stepBound_ge _)
  unfold T
  exact le_add_of_nonneg_left (by positivity)

def up (x : ℝ) := smoothTransition (2 - Real.exp (2-x))

def raw (x : ℝ) := up x * smoothTransition (T - x)

lemma smooth_raw : ContDiff ℝ ∞ raw := by
  unfold raw up
  fun_prop

lemma up_nonneg (x : ℝ) : 0 ≤ up x := smoothTransition.nonneg _

lemma nonneg_raw (x : ℝ) : 0 ≤ raw x :=
  mul_nonneg (up_nonneg x) (smoothTransition.nonneg _)

lemma focus_raw {x : ℝ} (hx : raw x ≠ 0) : x ∈ Set.Icc 1 T := by
  constructor
  · by_contra! h
    exact hx (by
      unfold raw up
      rw [smoothTransition.zero_of_nonpos (by linarith [Real.add_one_le_exp (2-x)]), zero_mul])
  · by_contra! h
    exact hx (by
      unfold raw
      rw [smoothTransition.zero_of_nonpos (by linarith), mul_zero])

lemma compact_raw : HasCompactSupport raw :=
  .of_support_subset_isCompact isCompact_Icc fun _ => focus_raw

lemma plateau_raw {x : ℝ} (hx : x ∈ Set.Icc 2 (T-1)) : raw x = 1 := by
  have he := Real.exp_le_one_iff.mpr (sub_nonpos.mpr hx.1)
  unfold raw up
  rw [smoothTransition.one_of_one_le (by linarith),
    smoothTransition.one_of_one_le (by linarith [hx.2]), one_mul]

def area : ℝ := ∫ x, raw x

lemma area_ge : T - 3 ≤ area := by
  have hc : 2 ≤ T - 1 := by linarith [T_ge]
  calc
    _ = ∫ _ : ℝ in Set.Icc 2 (T-1), (1:ℝ) := by
      rw [setIntegral_const, Real.volume_real_Icc_of_le hc]
      simp
      ring
    _ = ∫ x in Set.Icc 2 (T-1), raw x :=
      setIntegral_congr_fun measurableSet_Icc (fun _ h => (plateau_raw h).symm)
    _ ≤ area := setIntegral_le_integral
      (smooth_raw.continuous.integrable_of_hasCompactSupport compact_raw)
      (.of_forall nonneg_raw)

lemma area_pos : 0 < area := by linarith [T_ge, area_ge]

def leaf (x : ℝ) := raw x / area

lemma smooth : ContDiff ℝ ∞ leaf := smooth_raw.div_const area

lemma nonneg (x : ℝ) : 0 ≤ leaf x := div_nonneg (nonneg_raw _) area_pos.le

lemma focus {x : ℝ} (hx : leaf x ≠ 0) : x ∈ Set.Icc 1 T :=
  focus_raw (fun h => hx (by rw [leaf, h, zero_div]))

lemma compact : HasCompactSupport leaf :=
  .of_support_subset_isCompact isCompact_Icc fun _ => focus

lemma mass : (∫ x, leaf x) = 1 := (integral_div _ raw).trans (div_self area_pos.ne')

def thick (x : ℝ) := Real.exp x * leaf x

lemma thick_nonneg (x : ℝ) : 0 ≤ thick x := mul_nonneg (Real.exp_pos _).le (nonneg _)

lemma thick_vanish {x : ℝ} (hx : x < 1) : thick x = 0 := by
  have hl : leaf x = 0 := not_ne_iff.mp fun h => hx.not_ge (focus h).1
  rw [thick, hl, mul_zero]

private lemma shift_raw (x : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    raw x - raw (x-d) ≤ Jet.stepBound 1 * (Real.exp (2-x) * (Real.exp d - 1)) := by
  have e : |2 - Real.exp (2-x) - (2 - Real.exp (2 - (x-d)))| =
      Real.exp (2-x) * (Real.exp d - 1) := by
    rw [show 2 - (x-d) = 2-x+d by ring, Real.exp_add,
      abs_of_nonneg (by
        nlinarith [Real.one_le_exp hd, Real.exp_pos (2-x)])]
    ring
  have hf := smoothTransition.monotone (show T - x ≤ T - (x-d) by linarith)
  calc
    _ ≤ (up x - up (x-d)) * smoothTransition (T - x) := by
      unfold raw
      rw [sub_mul]
      exact sub_le_sub_left (mul_le_mul_of_nonneg_left hf (up_nonneg _)) _
    _ ≤ |up x - up (x-d)| * smoothTransition (T - x) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (smoothTransition.nonneg _)
    _ ≤ |up x - up (x-d)| :=
      mul_le_of_le_one_right (abs_nonneg _) (smoothTransition.le_one _)
    _ ≤ _ := by rw [← e]; exact (Jet.step 1).lipschitz le_rfl _ _

/-- Shift of reference time. -/
lemma shift (x : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    thick x - Real.exp d * thick (x-d) ≤ (Real.exp d - 1) / 10000 := by
  calc
    _ = Real.exp x * (raw x - raw (x-d)) / area := by
      unfold thick leaf
      rw [← mul_assoc (Real.exp d), ← Real.exp_add, add_sub_cancel]
      ring
    _ ≤ Real.exp x * (Jet.stepBound 1 * (Real.exp (2-x) * (Real.exp d - 1))) / area :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (shift_raw x hd) (Real.exp_pos _).le)
        area_pos.le
    _ = Jet.stepBound 1 * Real.exp 2 * (Real.exp d - 1) / area := by
      have e : Real.exp x * Real.exp (2-x) = Real.exp 2 := by
        rw [← Real.exp_add, add_sub_cancel]
      rw [← e]
      ring
    _ ≤ _ := by
      have hc : 10000 * Jet.stepBound 1 * Real.exp 2 ≤ area := by
        have := area_ge
        unfold T at this
        linarith
      rw [div_le_iff₀ area_pos]
      linarith [mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr (Real.one_le_exp hd))]

end Free

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello
