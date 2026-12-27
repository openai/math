module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Window.WindowOps
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
Pocket geometry parameters: the free profile and the vertices.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket
open Stars Real

structure Profile where
  T : ℝ
  f : Window
  T_ge : 64 ≤ T
  supp : tsupport f ⊆ Set.Icc (1 / 2) T
  shift (x : ℝ) {d : ℝ} (hd : 0 ≤ d) : f x - exp d * f (x - d) ≤ 4 * (exp d - 1)
  b_ge' : T / 2 ≤ ∫ x, exp (-x) * f x

def Profile.b (P : Profile) : ℝ := ∫ x, exp (-x) * P.f x

lemma Profile.b_ge (P : Profile) : P.T / 2 ≤ P.b := P.b_ge'

lemma Profile.b_pos (P : Profile) : 0 < P.b := by linarith [P.T_ge, P.b_ge]

structure Yard extends Profile where
  V : Finset ℝ
  large : 1000000 ≤ V.card

namespace Yard
variable (Y : Yard)
def n : ℕ := Y.V.card
def σ : ℝ := 1 / (Y.n : ℝ) ^ 18

lemma n_pos : 0 < Y.n := Nat.lt_of_lt_of_le (by decide) Y.large
lemma σ_pos : 0 < Y.σ := by unfold σ; have := Y.n_pos; positivity
end Yard


open scoped ContDiff

private def cdf (v : ℝ) : ℝ := smoothTransition (v - 5/2)
private lemma cdf_smooth : ContDiff ℝ ∞ cdf :=
  smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
private def ramp (y : ℝ) : ℝ := ∫ v in 2..y, cdf v

private lemma ramp_smooth : ContDiff ℝ ∞ ramp := by
  have h := cdf_smooth.continuous
  have hd (y : ℝ) : HasDerivAt ramp (cdf y) y :=
    intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
      h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt
  rw [contDiff_infty_iff_deriv, show deriv ramp = cdf from funext fun y => (hd y).deriv]
  exact ⟨fun y => (hd y).differentiableAt,cdf_smooth⟩

private lemma ramp_zero {y : ℝ} (hy : y ≤ 2) : ramp y = 0 := by
  trans ∫ _v in (2:ℝ)..y, (0:ℝ)
  · exact intervalIntegral.integral_congr (by
      rw [Set.uIcc_of_ge hy]
      exact fun v hv => smoothTransition.zero_of_nonpos (by linarith [hv.2]))
  · simp

private lemma ramp_nonneg (y : ℝ) : 0 ≤ ramp y := by
  rcases le_total y 2 with h | h
  · exact (ramp_zero h).ge
  · exact intervalIntegral.integral_nonneg h (fun _ _ => smoothTransition.nonneg _)

private lemma ramp_sub (y z : ℝ) : ramp y - ramp z = ∫ v in z..y, cdf v :=
  sub_eq_iff_eq_add'.mpr (intervalIntegral.integral_add_adjacent_intervals
    (cdf_smooth.continuous.intervalIntegrable _ _)
    (cdf_smooth.continuous.intervalIntegrable _ _)).symm

private lemma ramp_le {y z : ℝ} (h : z ≤ y) : ramp y - ramp z ≤ y-z := by
  rw [ramp_sub]
  trans ∫ _v in z..y, (1:ℝ)
  · exact intervalIntegral.integral_mono_on h (cdf_smooth.continuous.intervalIntegrable _ _)
      intervalIntegrable_const (fun _ _ => smoothTransition.le_one _)
  · simp

private lemma le_ramp (y : ℝ) : y-4 ≤ ramp y := by
  rcases le_total y 4 with h | h
  · linarith [ramp_nonneg y]
  have : ramp y - ramp 4 = ∫ _v in (4:ℝ)..y, (1:ℝ) := by
    rw [ramp_sub]
    exact intervalIntegral.integral_congr (by
      rw [Set.uIcc_of_le h]
      exact fun v hv => smoothTransition.one_of_one_le (by linarith [hv.1]))
  simp at this
  linarith [ramp_nonneg 4]

variable (T : ℝ)

private def free (x : ℝ) : ℝ := smoothTransition (T-x) * ramp (exp x)

private lemma supp_free : tsupport (free T) ⊆ Set.Icc (1/2) T := by
  refine closure_minimal (fun x hx => ⟨?_,?_⟩) isClosed_Icc
  · by_contra! h
    apply right_ne_zero_of_mul hx
    exact ramp_zero ((exp_le_exp.mpr h.le).trans
      ((exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)))
  · by_contra! h
    exact left_ne_zero_of_mul hx (smoothTransition.zero_of_nonpos (by linarith))

private lemma free_shift (x : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    free T x - exp d * free T (x-d) ≤ 4*(exp d-1) := by
  have he : 0 ≤ exp d - 1 := sub_nonneg.mpr (one_le_exp hd)
  have hp : ramp (exp x) - exp d * ramp (exp (x-d)) ≤ 4*(exp d-1) := by
    have hz : exp (x-d) ≤ exp x := exp_le_exp.mpr (by linarith)
    have hm : exp d * exp (x-d) = exp x := by rw [← exp_add, add_sub_cancel]
    linarith [ramp_le hz, mul_le_mul_of_nonneg_left (le_ramp (exp (x-d))) he]
  calc
    _ ≤ smoothTransition (T-x) * (ramp (exp x) - exp d * ramp (exp (x-d))) := by
      rw [mul_sub, mul_left_comm _ (exp d)]
      unfold free
      have := ramp_nonneg (exp (x-d))
      gcongr
      exact smoothTransition.monotone (by linarith)
    _ ≤ _ := (mul_le_mul_of_nonneg_left hp (smoothTransition.nonneg _)).trans
      (mul_le_of_le_one_left (by positivity) (smoothTransition.le_one _))

private def freeWindow : Window where
  toFun := free T
  nonneg' _ := mul_nonneg (smoothTransition.nonneg _) (ramp_nonneg _)
  smooth' := (smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)).mul
    (ramp_smooth.comp contDiff_id.exp)
  compact' := isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (supp_free T)

open MeasureTheory in
theorem exists_profile (hT : 64 ≤ T) : ∃ P : Profile, P.T = T := by
  refine ⟨⟨T, freeWindow T, hT, supp_free T, free_shift T, ?_⟩, rfl⟩
  let f := freeWindow T
  have hg : Continuous (fun x => exp (-x) * f x) :=
    continuous_id.neg.rexp.mul f.continuous
  have hc : Continuous (fun x => 1-4*exp (-x)) := by fun_prop
  have ha : 2 ≤ T-1 := by linarith
  calc
    _ ≤ T-3-4*exp (-2) := by
      have : exp (-2) ≤ 1 := exp_le_one_iff.mpr (by norm_num)
      linarith
    _ ≤ ∫ x in (2:ℝ)..T-1, 1-4*exp (-x) := by
      have d (x : ℝ) : HasDerivAt (fun x => x + 4*exp (-x)) (1-4*exp (-x)) x := by
        simpa [sub_eq_add_neg] using! (hasDerivAt_id' x).add ((hasDerivAt_id' x).neg.exp.const_mul 4)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => d x)
        (hc.intervalIntegrable _ _)]
      linarith [exp_pos (-(T-1))]
    _ ≤ ∫ x in (2:ℝ)..T-1, exp (-x) * f x := by
      apply intervalIntegral.integral_mono_on ha (hc.intervalIntegrable _ _)
        (hg.intervalIntegrable _ _)
      intro x hx
      have h : f x = ramp (exp x) := by
        change free T x = _
        rw [free, smoothTransition.one_of_one_le (by linarith [hx.2]), one_mul]
      rw [h]
      have : exp (-x) * exp x = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
      linarith [mul_le_mul_of_nonneg_left (le_ramp (exp x)) (exp_pos (-x)).le]
    _ ≤ _ := by
      rw [intervalIntegral.integral_of_le ha]
      exact setIntegral_le_integral
        (hg.integrable_of_hasCompactSupport f.compact.mul_left)
        (.of_forall fun _ => mul_nonneg (exp_pos _).le (f.nonneg _))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket
