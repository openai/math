module

public import OAI.Analysis.Langlands.FourierDefs
public import Mathlib.Analysis.SpecialFunctions.Exp
import OAI.Analysis.Langlands.FourierBasic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# A left pulse

Piecewise calculation for the one-sided scalar null function (P1 wave:left).
Our `leftProfile x` is exactly H*(exp(-x)); we write it as all terms minus twice
the even terms. This simplifies the zeta calculation later.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Analysis.Langlands

open Real MeasureTheory

/-- Single summand in time form. -/
def leftSeed (x : ℝ) : ℝ :=
  exp x * max (1 - exp x) 0

/-- Sum over positive integers, in time form. -/
def leftSum (x : ℝ) : ℝ :=
  ∑' n : ℕ, leftSeed (x + log (n+1))

/-- Alternating profile `H*(exp(-x))`. -/
def leftProfile (x : ℝ) : ℝ :=
  leftSum x - 2 * leftSum (x + log 2)

/-- The corresponding signal. -/
def leftSignal (x : ℝ) : ℝ :=
  exp (x/2) * leftProfile x

lemma continuous_leftSeed : Continuous leftSeed := by unfold leftSeed; fun_prop

lemma leftSeed_nonneg (x : ℝ) : 0 ≤ leftSeed x := by unfold leftSeed; positivity

lemma leftSeed_le (x : ℝ) : leftSeed x ≤ exp x :=
  mul_le_of_le_one_right (exp_pos _).le (max_le (by simp [exp_nonneg]) zero_le_one)

lemma leftSeed_zero {x : ℝ} (hx : 0 ≤ x) : leftSeed x = 0 := by
  simp [leftSeed, max_eq_right (sub_nonpos.mpr (one_le_exp hx))]

lemma leftSum_eq_sum {x : ℝ} {N : ℕ} (hh : exp (-x) ≤ N+1) :
    leftSum x = ∑ n ∈ Finset.range N, leftSeed (x + log (n+1)) := by
  apply tsum_eq_sum
  intro n hn
  have : (N:ℝ) ≤ n := by exact_mod_cast (not_lt.mp (mt Finset.mem_range.mpr hn))
  have e := (Real.le_log_iff_exp_le (by positivity)).mpr (hh.trans (add_le_add_left this 1))
  exact leftSeed_zero (by linarith)

lemma continuous_leftSum : Continuous leftSum := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (exp (-x))
  refine ContinuousAt.congr_of_eventuallyEq ?_
    (((continuous_exp.comp continuous_neg).continuousAt.eventually
      (ge_mem_nhds (show exp (-x) < N+1 by linarith))).mono (fun t ht => leftSum_eq_sum ht))
  exact (continuous_finsetSum _ (fun _ _ =>
    continuous_leftSeed.comp (continuous_id.add continuous_const))).continuousAt

lemma continuous_leftProfile : Continuous leftProfile :=
  continuous_leftSum.sub (continuous_const.mul
    (continuous_leftSum.comp (continuous_id.add continuous_const)))

lemma continuous_leftSignal : Continuous leftSignal :=
  (continuous_exp.comp (continuous_id.div_const _)).mul continuous_leftProfile

private lemma left_partial {x : ℝ} (N : ℕ) (hl : N ≤ exp (-x)) :
    exp (-x)^2 * (∑ n ∈ Finset.range N, leftSeed (x + log (n+1))) =
      N * (N+1:ℝ) * (3 * exp (-x) - 2*N - 1) / 6 := by
  induction N with
  | zero => simp
  | succ N ih =>
    push_cast at *
    rw [Finset.sum_range_succ, mul_add, ih (by linarith)]
    rw [leftSeed, exp_add, exp_log (by positivity)]
    rw [exp_neg, ← one_div] at hl
    rw [max_eq_left (sub_nonneg.mpr ((le_div_iff₀' (exp_pos _)).mp hl))]
    rw [exp_neg]
    field_simp
    ring

lemma leftSum_piece {x : ℝ} {N : ℕ} (hl : N ≤ exp (-x)) (hh : exp (-x) ≤ N+1) :
    exp (-x)^2 * leftSum x = N * (N+1:ℝ) * (3 * exp (-x) - 2*N - 1) / 6 := by
  rw [leftSum_eq_sum hh]
  exact left_partial N hl

private lemma profile_piece {x : ℝ} {N j : ℕ}
    (hl : N ≤ exp (-x)) (hh : exp (-x) ≤ N+1)
    (jl : 2*(j:ℝ) ≤ exp (-x)) (jh : exp (-x) ≤ 2*j+2) :
    exp (-x)^2 * leftProfile x =
      N * (N+1:ℝ) * (3 * exp (-x) - 2*N - 1) / 6 -
      8 * (j * (j+1:ℝ) * (3 * (exp (-x)/2) - 2*j - 1) / 6) := by
  have e : exp (-(x+log 2)) = exp (-x)/2 := by rw [neg_add', exp_sub, exp_log]; norm_num
  rw [← e, ← leftSum_piece (N := j) (by rw [e]; linarith) (by rw [e]; linarith), e]
  rw [leftProfile, mul_sub, leftSum_piece hl hh]
  ring

lemma leftProfile_even {x : ℝ} {j : ℕ}
    (hl : 2*(j:ℝ) ≤ exp (-x)) (hh : exp (-x) ≤ 2*j+1) :
    exp (-x)^2 * leftProfile x = j * (2*j+1 - exp (-x)) := by
  rw [profile_piece (N := 2*j) (by simpa) (by simpa) hl (by linarith)]
  push_cast
  ring

lemma leftProfile_odd {x : ℝ} {j : ℕ}
    (hl : 2*(j:ℝ)+1 ≤ exp (-x)) (hh : exp (-x) ≤ 2*j+2) :
    exp (-x)^2 * leftProfile x = (j+1:ℝ) * (exp (-x) - (2*j+1)) := by
  rw [profile_piece (N := 2*j+1) (by simpa) (by push_cast; linarith) (by linarith) hh]
  push_cast
  ring

private lemma profile_bounds (x : ℝ) :
    0 ≤ exp (-x)^2 * leftProfile x ∧ exp (-x)^2 * leftProfile x ≤ exp (-x) := by
  let j := ⌊exp (-x)/2⌋₊
  have jl : j ≤ exp (-x)/2 := Nat.floor_le (by positivity)
  have ju : exp (-x)/2 < j+1 := Nat.lt_floor_add_one _
  rcases le_total (exp (-x)) (2*j+1) with h|h
  · rw [leftProfile_even (by linarith) h]
    refine ⟨mul_nonneg (by positivity) (by linarith), ?_⟩
    refine (mul_le_of_le_one_right (by positivity) (by linarith)).trans ?_
    linarith
  · rw [leftProfile_odd h (by linarith)]
    refine ⟨mul_nonneg (by positivity) (by linarith), ?_⟩
    refine (mul_le_of_le_one_right (by positivity) (by linarith)).trans ?_
    linarith

lemma leftProfile_nonneg (x : ℝ) : 0 ≤ leftProfile x :=
  nonneg_of_mul_nonneg_right (profile_bounds x).1 (by positivity)

lemma leftProfile_le (x : ℝ) : leftProfile x ≤ exp x := by
  apply le_of_mul_le_mul_left _ (by positivity : 0 < exp (-x)^2)
  exact (profile_bounds x).2.trans_eq (by rw [exp_neg]; field_simp)

lemma leftProfile_zero {x : ℝ} (hx : 0 ≤ x) : leftProfile x = 0 := by
  simpa [ne_of_gt (exp_pos (-x))] using leftProfile_even (x := x) (j := 0)
    (by simpa using (exp_pos (-x)).le) (by simpa)

lemma leftProfile_pos {x : ℝ} (hx : x < 0) (hne : ∀ n : ℕ, exp (-x) ≠ n) :
    0 < leftProfile x := by
  have e : 1 < exp (-x) := by simpa
  let j := ⌊exp (-x)/2⌋₊
  have jl : j ≤ exp (-x)/2 := Nat.floor_le (by positivity)
  have ju : exp (-x)/2 < j+1 := Nat.lt_floor_add_one _
  apply pos_of_mul_pos_right _ (by positivity : 0 ≤ exp (-x)^2)
  have ne : exp (-x) ≠ 2*j+1 := by simpa using hne (2*j+1)
  rcases lt_or_gt_of_ne ne with h|h
  · rw [leftProfile_even (by linarith) h.le]
    exact mul_pos (by linarith) (by linarith)
  · rw [leftProfile_odd h.le (by linarith)]
    exact mul_pos (by positivity) (by linarith)

lemma ae_leftProfile_pos : ∀ᵐ x ∂volume, x < 0 → 0 < leftProfile x := by
  let s := Set.range fun n : ℕ => -log n
  filter_upwards [ae_iff.mpr (show volume {x | ¬ x ∉ s} = 0 by
    simpa using (Set.countable_range _ : s.Countable).measure_zero volume)] with x hx hx0
  exact leftProfile_pos hx0 (fun n e => hx ⟨n, by dsimp; rw [← e, log_exp, neg_neg]⟩)

lemma leftSignal_nonneg (x : ℝ) : 0 ≤ leftSignal x :=
  mul_nonneg (exp_pos _).le (leftProfile_nonneg _)

lemma leftSignal_zero {x : ℝ} (hx : 0 ≤ x) : leftSignal x = 0 := by
  simp [leftSignal, leftProfile_zero hx]

lemma leftSignal_le (x : ℝ) : leftSignal x ≤ exp (3/2*x) := by
  rw [show 3/2*x = x/2 + x by ring, exp_add]
  exact mul_le_mul_of_nonneg_left (leftProfile_le _) (exp_pos _).le

lemma leftExpIntegrable {c : ℝ} {f : ℝ → ℝ} {z : ℂ}
    (fc : Continuous f) (fn : ∀ x, 0 ≤ f x)
    (fz : ∀ {x}, 0 ≤ x → f x = 0) (fb : ∀ x, f x ≤ exp (c*x))
    (hz : -c < z.re) :
    LaplaceIntegrable (fun x => (f x : ℂ)) z := by
  rw [laplaceIntegrable_iff]
  have i := (integrable_indicator_iff measurableSet_Iic).mpr
    (integrableOn_exp_mul_Iic (by linarith : 0 < z.re+c) 0)
  refine ⟨(Complex.continuous_ofReal.comp fc).aestronglyMeasurable,
    i.mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)⟩
  simp only [Complex.norm_real, norm_eq_abs, abs_of_nonneg (fn x), abs_mul,
    abs_of_pos (exp_pos _)]
  by_cases hx : x ∈ Set.Iic 0
  · rw [Set.indicator_of_mem hx, add_mul, exp_add]
    exact mul_le_mul_of_nonneg_left (fb _) (exp_pos _).le
  · simp [hx, fz (le_of_not_ge hx)]

lemma leftSignal_integrable {z : ℂ} (hz : -(3/2) < z.re) :
    LaplaceIntegrable (fun x => (leftSignal x : ℂ)) z :=
  leftExpIntegrable continuous_leftSignal leftSignal_nonneg leftSignal_zero leftSignal_le hz

lemma leftProfile_integrable {z : ℂ} (hz : -1 < z.re) :
    LaplaceIntegrable (fun x => (leftProfile x : ℂ)) z :=
  leftExpIntegrable continuous_leftProfile leftProfile_nonneg leftProfile_zero
    (by simpa using leftProfile_le) hz

lemma leftSeed_integrable {z : ℂ} (hz : -1 < z.re) :
    LaplaceIntegrable (fun x => (leftSeed x : ℂ)) z :=
  leftExpIntegrable continuous_leftSeed leftSeed_nonneg leftSeed_zero
    (by simpa using leftSeed_le) hz

end OAI.NumberTheory.Langlands.ArithmeticIntersections
