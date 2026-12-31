module

public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Exponential moment estimates

Tools for the lower bound in P1 realization Q:recover. Normalize by
the price before truncating. Comparing successive truncations requires
only the call bound, and the resulting linear bound suffices for doubling.
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Seam

open MeasureTheory Filter Topology Real

variable {μ : Measure ℝ} {J q : ℝ}

/-- Clipped exponential. -/
def clip (J q : ℝ) (n : ℕ) (t : ℝ) := min (exp (t / J) / q) (exp n)

def clipped (J q : ℝ) (n : ℕ) (μ : Measure ℝ) := ∫ t, clip J q n t ∂μ

theorem continuous_clip (J q) (n) : Continuous (clip J q n) :=
  (((continuous_id'.div_const J).rexp).div_const q).min continuous_const

theorem clip_nonneg (J : ℝ) (hq : 0 < q) (n t) : 0 ≤ clip J q n t :=
  le_min (by positivity) (by positivity)

theorem abs_clip (J : ℝ) (hq : 0 < q) (n t) : |clip J q n t| ≤ exp n := by
  rw [abs_of_nonneg (clip_nonneg J hq ..)]
  exact min_le_right ..

variable [IsProbabilityMeasure μ]

theorem integrable_clip (J : ℝ) (hq : 0 < q) (n) : Integrable (clip J q n) μ :=
  (integrable_const (exp n)).mono' (continuous_clip ..).aestronglyMeasurable
    (Eventually.of_forall fun t => by simpa using abs_clip J hq n t)

theorem clipped_conv (J : ℝ) (hq : 0 < q) (n) :
    clipped J q n μ ^ 2 ≤ clipped J (q*q) (n+n) (μ ∗ μ) := by
  have m : AEMeasurable (fun z : ℝ × ℝ => z.1 + z.2) (μ.prod μ) := by fun_prop
  have i : Integrable (clip J (q*q) (n+n)) (μ ∗ μ) := integrable_clip J (mul_pos hq hq) _
  unfold clipped Measure.conv
  rw [sq, ← integral_prod_mul, integral_map m i.aestronglyMeasurable]
  exact integral_mono ((integrable_clip J hq _).mul_prod (integrable_clip J hq _))
    (i.comp_aemeasurable m) (fun z => by
      refine le_min ?_ ?_
      · rw [add_div, exp_add, ← div_mul_div_comm]
        exact mul_le_mul (min_le_left ..) (min_le_left ..) (clip_nonneg J hq ..)
          (by positivity)
      · rw [Nat.cast_add, exp_add]
        exact mul_le_mul (min_le_right ..) (min_le_right ..) (clip_nonneg J hq ..)
          (by positivity))

/-- A linear bound on the truncated moments from the call bound on both tails. -/
theorem clipped_le (hJ : 0 < J) (hq : 0 < q)
    (hi : Integrable (fun t => t) μ)
    (hc : ∀ r, ∫ t, max (t - r) 0 ∂μ ≤ 2 * (J * (exp (-r / J) * q))) (n : ℕ) :
    clipped J q n μ ≤ 1 + n * (2 * exp 2) := by
  induction n with
  | zero =>
    have h : clipped J q 0 μ ≤ ∫ _, (exp (0 : ℕ)) ∂μ :=
      integral_mono (integrable_clip J hq _) (integrable_const _) (fun _ => min_le_right ..)
    simpa using h
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
    apply le_trans _ (add_le_add ih le_rfl)
    let r := ((n : ℝ) - 1 + log q) * J
    let a := exp ((n : ℝ) + 1) / J
    have ha : 0 < a := by unfold a; positivity
    have h₁ : clipped J q (n+1) μ ≤ clipped J q n μ + a * ∫ t, max (t-r) 0 ∂μ := by
      have i : Integrable (fun t => a * max (t-r) 0) μ :=
        ((hi.sub (integrable_const r)).sup (integrable_const 0)).const_mul a
      unfold clipped
      rw [← integral_const_mul, ← integral_add (integrable_clip J hq n) i]
      apply integral_mono (integrable_clip J hq _) ((integrable_clip J hq _).add i)
      intro t
      change clip _ _ _ _ ≤ clip J q n t + a * max (t-r) 0
      by_cases h : exp (t/J) / q ≤ exp n
      · unfold clip
        rw [min_eq_left h]
        exact (min_le_left ..).trans (le_add_of_nonneg_right (by positivity))
      have k : exp ((n : ℝ) + log q) < exp (t/J) := by
        rw [exp_add, exp_log hq]
        exact (lt_div_iff₀ hq).mp (not_le.mp h)
      rw [exp_lt_exp, lt_div_iff₀ hJ] at k
      apply le_trans _ (le_add_of_nonneg_left (clip_nonneg J hq ..))
      have d : J ≤ t-r := by unfold r; linarith
      apply le_trans _ (mul_le_mul_of_nonneg_left (d.trans (le_max_left ..)) ha.le)
      rw [clip, Nat.cast_add, Nat.cast_one]
      unfold a
      rw [div_mul_cancel₀ _ hJ.ne']
      exact min_le_right ..
    refine h₁.trans (add_le_add le_rfl ((mul_le_mul_of_nonneg_left (hc r) ha.le).trans_eq ?_))
    have e : exp ((n:ℝ) + 1) * exp (-r/J) * q = exp 2 := by
      nth_rw 1 [← exp_log hq]
      rw [← exp_add, ← exp_add]
      unfold r
      rw [neg_div, mul_div_cancel_right₀ _ hJ.ne']
      ring_nf
    rw [← e]
    unfold a
    field_simp

def ExpBound (μ : Measure ℝ) (J q : ℝ) : Prop :=
  Integrable (fun t => exp (t/J)) μ ∧ ∫ t, exp (t/J) ∂μ ≤ q

theorem expBound_of_clipped (hq : 0 < q) (h : ∀ n : ℕ, 0 < n → clipped J q n μ ≤ 1) :
    ExpBound μ J q := by
  let f n t := q * clip J q n t
  have hi n : Integrable (f n) μ := (integrable_clip J hq n).const_mul q
  have hf n : 0 ≤ᵐ[μ] f n := Eventually.of_forall fun t =>
    mul_nonneg hq.le (clip_nonneg J hq ..)
  have ht (t : ℝ) : Tendsto (fun n => f n t) atTop (𝓝 (exp (t/J))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (exp (t/J)/q))] with n hn
    unfold f clip
    simp only [Function.comp_apply] at hn
    rw [min_eq_left hn, mul_div_cancel₀ _ hq.ne']
  have hm (t : ℝ) : Monotone (fun n => ENNReal.ofReal (f n t)) := by
    intro a b hab
    unfold f clip
    apply ENNReal.ofReal_le_ofReal
    gcongr
  have he : 0 ≤ᵐ[μ] (fun t => exp (t/J)) := Eventually.of_forall fun _ => exp_nonneg _
  have l : ∫⁻ t, ENNReal.ofReal (exp (t/J)) ∂μ ≤ ENNReal.ofReal q := by
    apply le_of_tendsto (lintegral_tendsto_of_tendsto_of_monotone
      (fun n => (hi n).aemeasurable.ennreal_ofReal) (Eventually.of_forall hm)
      (Eventually.of_forall fun t => ENNReal.tendsto_ofReal (ht t)))
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (hf n)]
    unfold f
    rw [integral_const_mul]
    exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right hq.le (h n hn))
  have i : Integrable (fun t => exp (t/J)) μ :=
    ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal he).mpr (l.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal i he, ENNReal.ofReal_le_ofReal_iff hq.le] at l
  exact ⟨i,l⟩

/-- A doubling bootstrap. -/
theorem growth {X : Type*} (m : X → ℕ → ℝ) (next : X → X) (C : ℝ)
    (bound : ∀ x n, m x n ≤ 1 + n * C)
    (step : ∀ x n, m x n ^ 2 ≤ m (next x) (n+n)) (x n) (hn : 0 < n) :
    m x n ≤ 1 := by
  by_contra! h
  have hn' : 0 < (n : ℝ) := by positivity
  let c := (m x n - 1) / n
  have c0 : 0 < c := div_pos (sub_pos.mpr h) hn'
  have bad (k : ℕ) : ∃ y i, 0 < i ∧ 1 + i * (c + k * (c^2/2)) ≤ m y i := by
    induction k with
    | zero =>
      refine ⟨x,n,hn,?_⟩
      simp [c, mul_div_cancel₀ _ hn'.ne']
    | succ k ih =>
      obtain ⟨y,i,hi,hy⟩ := ih
      refine ⟨next y, i+i, by omega, ?_⟩
      apply le_trans _ ((pow_le_pow_left₀ (by positivity) hy 2).trans (step y i))
      push_cast
      have gi : (1:ℝ) ≤ i := by exact_mod_cast hi
      have t : c^2 ≤ i * (c + k * (c^2/2))^2 :=
        le_trans (pow_le_pow_left₀ c0.le (le_add_of_nonneg_right (by positivity)) _)
          (le_mul_of_one_le_left (sq_nonneg _) gi)
      linear_combination (i:ℝ)*t
  obtain ⟨k,hk⟩ := exists_nat_gt (C / (c^2/2))
  obtain ⟨y,i,hi,hy⟩ := bad k
  have g : C < c + k * (c^2/2) :=
    ((div_lt_iff₀ (by positivity)).mp hk).trans (lt_add_of_pos_left _ c0)
  exact (hy.trans (bound y i)).not_gt (by gcongr)

/-! ## Extracting a lower bound to second order -/

private theorem lower (x : ℝ) :
    x^2 * exp (-|x|) ≤ 2 * (exp x - 1 - x) := by
  rcases le_total 0 x with h | h
  · have g := sum_le_exp_of_nonneg h 3
    norm_num [Finset.sum_range_succ, Nat.factorial] at g
    apply (mul_le_of_le_one_right (sq_nonneg x)
      (exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg x)))).trans
    linarith
  · have m : Monotone (fun a => (a-1) * exp a - a * a / 2) := by
      apply monotone_of_hasDerivAt_nonneg (f' := fun a => a * (exp a - 1))
      · intro a
        convert! (((hasDerivAt_id' a).sub_const 1).mul (hasDerivAt_exp a)).sub
          (((hasDerivAt_id' a).mul (hasDerivAt_id' a)).div_const 2) using 1
        ring
      · intro a
        rcases le_total a 0 with ha|ha
        · exact mul_nonneg_of_nonpos_of_nonpos ha (sub_nonpos.mpr (exp_le_one_iff.mpr ha))
        · exact mul_nonneg ha (sub_nonneg.mpr (one_le_exp_iff.mpr ha))
    have g := m (neg_nonneg.mpr h)
    simp only [exp_zero] at g
    rw [abs_of_nonpos h, neg_neg]
    have e : exp x * exp (-x) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    linear_combination 2 * exp x * g - 2 * (1+x) * e

private theorem norm_bound (J t : ℝ) :
    ‖t^2 * exp (-|t/J|)‖ ≤ t^2 := by
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (sq_nonneg _)
    (exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _)))

/-- A convergent lower bound on the second-order term. -/
def half (μ : Measure ℝ) (J : ℝ) :=
  (∫ t, t^2 * exp (-|t/J|) ∂μ) / 2

omit [IsProbabilityMeasure μ] in
theorem tendsto_half (hi : Integrable (fun t => t^2) μ) :
    Tendsto (half μ) atTop (𝓝 ((∫ t, t^2 ∂μ) / 2)) := by
  unfold half
  apply Tendsto.div_const
  refine tendsto_integral_filter_of_dominated_convergence _
    (Eventually.of_forall fun _ => by fun_prop)
    (Eventually.of_forall fun J => Eventually.of_forall (norm_bound J)) hi
    (Eventually.of_forall ?_)
  intro t
  have h : Tendsto (fun J => t/J) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  simpa using h.abs.neg.rexp.const_mul (t^2)

theorem ExpBound.half_le (h : ExpBound μ J q) (hJ : 0 < J)
    (hi : Integrable (fun t => t) μ) (his : Integrable (fun t => t^2) μ) :
    half μ J ≤ J^2 * (q - 1 - (∫ t, t ∂μ)/J) := by
  have il : Integrable (fun t => t^2 * exp (-|t/J|)) μ :=
    his.mono' (by fun_prop) (Eventually.of_forall (norm_bound J))
  have ir := ((h.1.sub (integrable_const 1)).sub (hi.div_const J)).const_mul (J^2 * 2)
  have e : (∫ t, t^2 * exp (-|t/J|) ∂μ) ≤
      ∫ t, J^2 * 2 * (exp (t/J) - 1 - t/J) ∂μ := by
    refine integral_mono il ir (fun t => ?_)
    dsimp
    rw [mul_assoc (J^2)]
    apply le_trans _ (mul_le_mul_of_nonneg_left (lower (t/J)) (sq_nonneg J))
    rw [← mul_assoc, div_pow, mul_div_cancel₀ _ (by positivity)]
  rw [integral_const_mul, integral_sub, integral_sub, integral_const, integral_div] at e
  · simp only [probReal_univ, one_smul] at e
    unfold half
    linear_combination e / 2 + J^2 * h.2
  · exact h.1
  · exact integrable_const _
  · exact h.1.sub (integrable_const _)
  · exact hi.div_const _

end OAI.ArithmeticGeometry.Langlands.Seam
