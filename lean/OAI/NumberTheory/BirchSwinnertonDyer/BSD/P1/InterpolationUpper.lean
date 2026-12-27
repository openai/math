module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.DecayBasic
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Convolution


public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1

open MeasureTheory Filter Metric Set
open scoped ContDiff Convolution

namespace HullAux

private def φ : ContDiffBump (0 : ℝ) := ⟨1/8, 1/4, by norm_num, by norm_num⟩

private def k := φ.normed volume

private def preHull (f : ℝ → ℝ) (x : ℝ) : ℝ := sSup (f '' ball x (1/4))

private def hull (f : ℝ → ℝ) := k ⋆[ContinuousLinearMap.mul ℝ ℝ] preHull f

private lemma smooth_k : ContDiff ℝ ∞ k := φ.contDiff_normed

private lemma compact_k : HasCompactSupport k := φ.hasCompactSupport_normed
private lemma support_k {x : ℝ} (h : k x ≠ 0) : dist x 0 < 1/4 :=
  (φ.support_normed_eq (μ := volume)).subset h

private lemma int_k : Integrable k := smooth_k.continuous.integrable_of_hasCompactSupport compact_k
private lemma nonneg_k (x : ℝ) : 0 ≤ k x := φ.nonneg_normed x
private lemma const_k (m : ℝ) : ∫ y, k y * m = m := by
  rw [integral_mul_const, show ∫ y, k y = 1 from φ.integral_normed, one_mul]

variable {f : ℝ → ℝ} {x y M : ℝ}

private lemma preHull_ne (f : ℝ → ℝ) (x : ℝ) : (f '' ball x (1/4)).Nonempty :=
  (nonempty_ball.mpr (by norm_num)).image f

private lemma preHull_le (h : ∀ z, dist z x < 1/4 → f z ≤ M) : preHull f x ≤ M := by
  apply csSup_le (preHull_ne ..)
  rintro _ ⟨z, hz, rfl⟩
  exact h z hz

variable (hf : ∃ M, ∀ x, |f x| ≤ M)
include hf

private lemma le_preHull (hy : dist y x < 1/4) : f y ≤ preHull f x := by
  refine le_csSup ?_ ⟨y, hy, rfl⟩
  obtain ⟨m, hm⟩ := hf
  use m
  rintro _ ⟨z, _, rfl⟩
  exact le_trans (le_abs_self _) (hm z)

private lemma abs_preHull_le (h : ∀ z, dist z x < 1/4 → |f z| ≤ M) : |preHull f x| ≤ M :=
  abs_le.mpr ⟨by
    have h0 : dist x x < 1/4 := by rw [dist_self]; norm_num
    exact (abs_le.mp (h x h0)).1.trans (le_preHull hf h0),
    preHull_le fun z hz => (abs_le.mp (h z hz)).2⟩

private lemma meas_preHull : Measurable (preHull f) := by
  apply LowerSemicontinuous.measurable
  intro x m hm
  obtain ⟨_, ⟨y, hy, rfl⟩, h⟩ := exists_lt_of_lt_csSup (preHull_ne f x) hm
  filter_upwards [isOpen_ball.mem_nhds (mem_ball'.mpr hy)] with z hz
  exact h.trans_le (le_preHull hf (mem_ball'.mp hz))

private lemma loc_preHull : LocallyIntegrable (preHull f) volume := by
  obtain ⟨m, hm⟩ := hf
  apply (locallyIntegrable_const m).mono (meas_preHull ⟨m, hm⟩).aestronglyMeasurable
  exact Eventually.of_forall (fun _ =>
    le_trans (abs_preHull_le ⟨m, hm⟩ (fun _ _ => hm _)) (le_abs_self m))

private lemma int_preHull (x : ℝ) : Integrable (fun y => k y * preHull f (x - y)) :=
  compact_k.convolutionExists_left (ContinuousLinearMap.mul ℝ ℝ)
    smooth_k.continuous (loc_preHull hf) x

private lemma contDiff_hull : ContDiff ℝ ∞ (hull f) :=
  compact_k.contDiff_convolution_left _ smooth_k (loc_preHull hf)

private lemma le_hull (x : ℝ) : f x ≤ hull f x := by
  refine (const_k (f x)).symm.le.trans
    (integral_mono (int_k.mul_const _) (int_preHull hf x) (fun y => ?_))
  by_cases h : k y = 0
  · simp [h]
  · refine mul_le_mul_of_nonneg_left (le_preHull hf ?_) (nonneg_k _)
    simpa [dist_eq_norm_sub] using support_k h

omit hf in
private lemma near {z : ℝ} (hy : dist y 0 ≤ 1/4) (hz : dist z (x - y) < 1/4) :
    dist z x < 1 := by
  have hxy : dist (x - y) x ≤ 1/4 := by simpa using hy
  linarith [dist_triangle z (x-y) x]

private lemma hull_le (h : ∀ z, dist z x < 1 → f z ≤ M) : hull f x ≤ M := by
  refine le_trans (integral_mono (int_preHull hf x) (int_k.mul_const M) ?_) (const_k M).le
  intro y
  by_cases hy : k y = 0
  · simp [hy]
  · refine mul_le_mul_of_nonneg_left (preHull_le ?_) (nonneg_k _)
    exact fun z hz => h z (near (support_k hy).le hz)

omit hf in
private lemma smooth_iter (n : ℕ) : ContDiff ℝ ∞ (iteratedDeriv n k) := by
  induction n with
  | zero => simpa using smooth_k
  | succ n ih => rw [iteratedDeriv_succ]; exact ContDiff.deriv' (by simpa using ih)

omit hf in
private lemma compact_iter (n : ℕ) : HasCompactSupport (iteratedDeriv n k) := by
  induction n with
  | zero => simpa using compact_k
  | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv

omit hf in
private lemma support_iter (n : ℕ) :
    tsupport (iteratedDeriv n k) ⊆ closedBall 0 (1/4) := by
  induction n with
  | zero =>
    rw [iteratedDeriv_zero]
    exact closure_minimal (fun _ h => (support_k h).le) isClosed_closedBall
  | succ n ih =>
    rw [iteratedDeriv_succ]
    exact tsupport_deriv_subset.trans ih

private lemma iter_hull (n : ℕ) : iteratedDeriv n (hull f) =
    iteratedDeriv n k ⋆[ContinuousLinearMap.mul ℝ ℝ] preHull f := by
  induction n with
  | zero => simp only [iteratedDeriv_zero, hull]
  | succ n ih =>
    rw [iteratedDeriv_succ, ih, iteratedDeriv_succ]
    ext x
    exact ((compact_iter n).hasDerivAt_convolution_left _
      ((smooth_iter n).of_le (by simp)) (loc_preHull hf) x).deriv

private def cost (n : ℕ) := ∫ y : ℝ, ‖iteratedDeriv n k y‖

omit hf in
private lemma cost_nonneg (n : ℕ) : 0 ≤ cost n := integral_nonneg (fun _ => norm_nonneg _)

private lemma iter_le (n : ℕ) (h : ∀ z, dist z x < 1 → |f z| ≤ M) :
    ‖iteratedDeriv n (hull f) x‖ ≤ cost n * M := by
  rw [iter_hull hf, cost, ← integral_mul_const]
  apply norm_integral_le_of_norm_le
    (((smooth_iter n).continuous.integrable_of_hasCompactSupport
      (compact_iter n)).norm.mul_const M)
  refine Eventually.of_forall (fun y => ?_)
  change ‖iteratedDeriv n k y * preHull f (x - y)‖ ≤ _
  by_cases hy : iteratedDeriv n k y = 0
  · simp [hy]
  · rw [norm_mul]
    refine mul_le_mul_of_nonneg_left (abs_preHull_le hf ?_) (norm_nonneg _)
    exact fun z hz => h z (near (support_iter n (subset_closure hy)) hz)

omit hf in
private lemma dist_rescale {r z : ℝ} (hr : 0 < r) (hz : dist z (r⁻¹ * x) < 1) :
    dist (r * z) x < r := by
  calc
    dist (r * z) x = r * dist z (r⁻¹ * x) := by
      rw [Real.dist_eq, Real.dist_eq, ← abs_of_pos hr, ← abs_mul, abs_of_pos hr, mul_sub,
        mul_inv_cancel_left₀ hr.ne']
    _ < r := by simpa using mul_lt_mul_of_pos_left hz hr

private lemma rescale_bd (r : ℝ) : ∃ M, ∀ x, |f (r * x)| ≤ M :=
  hf.imp fun _ h _ => h _

end HullAux

open HullAux

/-- Smooth majorant, using the supremum on a small ball followed by a mollifier.
For bounded `f` (no continuity required) and `r > 0`. -/
def smoothHull (r : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  hull (fun y => f (r * y)) (r⁻¹ * x)

/-- Universal order-`k` constant in smooth hull estimates. -/
def hullCost (k : ℕ) : ℝ := ∑ n ∈ Finset.range (k + 1), cost n

lemma hullCost_nonneg (k : ℕ) : 0 ≤ hullCost k :=
  Finset.sum_nonneg fun _ _ => cost_nonneg _

section

variable {f : ℝ → ℝ} {x M r : ℝ}
  (hf : ∃ M, ∀ x, |f x| ≤ M) (hr : 0 < r)
include hf

lemma contDiff_smoothHull (r : ℝ) : ContDiff ℝ ∞ (smoothHull r f) :=
  (contDiff_hull (rescale_bd hf r)).comp (contDiff_const.mul contDiff_id)

include hr

lemma le_smoothHull (x : ℝ) : f x ≤ smoothHull r f x := by
  simpa [smoothHull, mul_inv_cancel_left₀ hr.ne'] using le_hull (rescale_bd hf r) (r⁻¹ * x)

lemma smoothHull_le (h : ∀ z, dist z x < r → f z ≤ M) : smoothHull r f x ≤ M :=
  hull_le (rescale_bd hf r) (fun _ hz => h _ (dist_rescale hr hz))

lemma smoothHull_iteratedDeriv_le {n k : ℕ} (hn : n ≤ k)
    (h : ∀ z, dist z x < r → |f z| ≤ M) :
    ‖iteratedDeriv n (smoothHull r f) x‖ ≤ hullCost k * r⁻¹ ^ n * M := by
  unfold smoothHull
  rw [iteratedDeriv_comp_const_mul
    ((contDiff_hull (rescale_bd hf r)).of_le (WithTop.coe_le_coe.mpr le_top)), norm_mul,
    Real.norm_of_nonneg (by positivity : 0 ≤ r⁻¹ ^ n), mul_comm (hullCost k), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (iter_le (rescale_bd hf r) n (fun _ hz => h _ (dist_rescale hr hz))).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ ((abs_nonneg _).trans (h x (by simpa)))
  exact Finset.single_le_sum (f := cost) (fun _ _ => cost_nonneg _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))

lemma smoothHull_support (h : smoothHull r f x ≠ 0) :
    ∃ z, dist z x < r ∧ f z ≠ 0 := by
  by_contra! hn
  apply h
  refine le_antisymm (smoothHull_le hf hr (fun z hz => (hn z hz).le)) ?_
  exact (hn x (by simpa)).ge.trans (le_smoothHull hf hr x)

end

/-- Weighted bound. Input need not be smooth. -/
lemma decay_smoothHull {J : Type*} {f : J → ℝ → ℝ} {a M r : ℝ}
    (hf : ∀ j x, Real.exp (a * |x|) * |f j x| ≤ M)
    (ha : 0 ≤ a) (hM : 0 ≤ M) (hr : 0 < r) :
    HasDecay a (fun j => smoothHull r (f j)) ∧
      ∀ k, decayNorm a k (fun j => smoothHull r (f j)) ≤
        hullCost k * (max 1 r⁻¹)^k * Real.exp (a * r) * M := by
  have hf' (j) : ∃ M, ∀ x, |f j x| ≤ M := by
    refine ⟨M, fun x => le_trans ?_ (hf j x)⟩
    exact le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp (by positivity))
  refine hasDecay_and_norm_le _ ?_ (fun j => contDiff_smoothHull (hf' j) r) ?_
  · intro k
    have := hullCost_nonneg k
    positivity
  intro k n hn j x
  let u := Real.exp (a * r) * M
  have hu (z) (hz : dist z x < r) : |f j z| ≤ u / Real.exp (a * |x|) := by
    rw [le_div_iff₀' (Real.exp_pos _)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hf j z) (Real.exp_nonneg (a*r)))
    rw [← mul_assoc, ← Real.exp_add, ← mul_add]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
    refine mul_le_mul_of_nonneg_left ?_ ha
    rw [dist_comm, Real.dist_eq] at hz
    simpa using (abs_sub_le x z 0).trans (add_le_add_left hz.le _)
  refine (mul_le_mul_of_nonneg_left (smoothHull_iteratedDeriv_le (hf' j) hr hn hu)
    (Real.exp_nonneg _)).trans ?_
  rw [← mul_div_assoc, mul_div_cancel₀ _ (Real.exp_ne_zero _), mul_assoc _ _ M]
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (Real.exp_nonneg _) hM)
  refine mul_le_mul_of_nonneg_left ?_ (hullCost_nonneg _)
  exact (pow_le_pow_left₀ (by positivity) (le_max_right 1 _) n).trans
    (pow_le_pow_right₀ (le_max_left ..) hn)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
