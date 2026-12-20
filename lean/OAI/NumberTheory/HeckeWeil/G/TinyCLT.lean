module
public import OAI.NumberTheory.HeckeWeil.G.MomentOrder

/-!
# Gaussian identification under arbitrarily fine root decomposition

If for every positive integer n we can write a probability law of mean
zero and finite variance as convolution of n identical increments
(mean zero, variance divided by n), with increment law dominated
in symmetric calls by a C/√n scale centered Gaussian (fixed C),
it is itself Gaussian.

Uses the third absolute moment bound in a characteristic function
expansion.
-/

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G.Third

open Filter Topology MeasureTheory ProbabilityTheory

lemma gauss_third_int (s : ℝ) :
    Integrable (fun x => |x| ^ 3) (gauss s) := by
  have h : MemLp id ↑(3 : ℕ) (gauss s) :=
    memLp_id_gaussianReal' _ (by norm_num)
  exact h.integrable_norm_pow'

lemma gauss_third_scale {c : ℝ} (hc : 0 ≤ c) (s : ℝ) :
    (∫ x, |x| ^ 3 ∂(gauss (c * s))) = c ^ 3 * ∫ x, |x| ^ 3 ∂(gauss s) := by
  rw [← gauss_scale, integral_map (by fun_prop) (by fun_prop), ← integral_const_mul]
  simp_rw [abs_mul, abs_of_nonneg hc, mul_pow]

lemma exp_error' (a : ℝ) :
    let z : ℂ := a * Complex.I
    ‖Complex.exp z - (1 + z + z ^ 2 / 2)‖ ≤ 4 * ‖z‖ ^ 3 := by
  intro z
  by_cases h : ‖z‖ ≤ 1
  · have h0 := Complex.exp_bound h (show 0 < 3 by decide)
    norm_num [Finset.sum_range_succ, Nat.factorial] at h0
    exact h0.trans (by nlinarith [pow_nonneg (norm_nonneg z) 3])
  calc
    _ ≤ ‖Complex.exp z‖ + ((‖(1 : ℂ)‖ + ‖z‖) + ‖z ^ 2 / 2‖) :=
      (norm_sub_le ..).trans (by
        gcongr
        exact (norm_add_le ..).trans (by gcongr; exact norm_add_le ..))
    _ ≤ _ := by
      rw [Complex.norm_exp, show z.re = 0 by simp [z]]
      norm_num
      have hz : ‖z‖ ≤ ‖z‖ ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hz (norm_nonneg z)]

/-- Quadratic Taylor polynomial for exp applied to i·t·x. -/
def pol (t x : ℝ) : ℂ :=
  1 + (t * Complex.I) * x - ((t : ℂ) ^ 2 / 2) * ↑(x ^ 2 : ℝ)

lemma exp_error (t x : ℝ) :
    ‖Complex.exp (t * x * Complex.I) - pol t x‖ ≤ 4 * |t| ^ 3 * |x| ^ 3 := by
  have e : pol t x = 1 + t * x * Complex.I + (t * x * Complex.I) ^ 2 / 2 := by
    rw [mul_pow ((t : ℂ) * x), Complex.I_sq]
    unfold pol
    push_cast
    ring
  rw [e, mul_assoc (4 : ℝ)]
  simpa [mul_pow] using exp_error' (t * x)

/-- A convolution root via characteristic functions, with symmetric
call domination and variance bookkeeping. -/
structure Root (ρ : Measure ℝ) (n : ℕ) (σ C : ℝ) where
  /-- Increment law. -/
  μ : Measure ℝ
  [prob : IsProbabilityMeasure μ]
  mean_int : Integrable (fun x => x) μ
  mean : (∫ x, x ∂μ) = 0
  var_int : Integrable (fun x => x ^ 2) μ
  var : n * (∫ x, x ^ 2 ∂μ) = σ ^ 2
  both_le (t) (ht : 0 < t) : both μ t ≤ both (gauss ((√n)⁻¹ * C)) t
  pow (t) : charFun ρ t = charFun μ t ^ n

attribute [instance] Root.prob

variable {ρ : Measure ℝ} {n : ℕ} {σ C : ℝ}

lemma Root.error (g : Root ρ n σ C) (t : ℝ) :
    dist (n * (charFun g.μ t - 1)) (-((σ : ℂ) * t) ^ 2 / 2) ≤
      (4 * |t| ^ 3 * (∫ x, |x| ^ 3 ∂(gauss C))) * (√n)⁻¹ := by
  obtain ⟨i3, b3⟩ := transfer g.mean_int (gauss_int _) (gauss_third_int _) g.both_le
  rw [gauss_third_scale (by positivity)] at b3
  have e1 : Integrable (fun x : ℝ => (t * Complex.I) * x) g.μ :=
    g.mean_int.ofReal.const_mul _
  have e2 := (integrable_const (1 : ℂ)).add e1
  have e3 : Integrable (fun x => ((t : ℂ) ^ 2 / 2) * ↑(x ^ 2 : ℝ)) g.μ :=
    g.var_int.ofReal.const_mul _
  have pe : (n : ℂ) * ((∫ x, pol t x ∂g.μ) - 1) = -((σ : ℂ) * t) ^ 2 / 2 := by
    unfold pol
    rw [integral_sub _ e3, integral_add (integrable_const _) e1]
    swap; · exact e2
    rw [integral_const_mul, integral_complex_ofReal, g.mean,
      integral_const_mul, integral_complex_ofReal, mul_pow (σ : ℂ),
      ← show ((σ ^ 2 : ℝ) : ℂ) = (σ : ℂ) ^ 2 by rw [Complex.ofReal_pow],
      ← g.var, Complex.ofReal_mul]
    simp
    ring
  have ie : Integrable (fun x : ℝ => Complex.exp (t * x * Complex.I)) g.μ :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop)
      (Eventually.of_forall fun x => by simp [Complex.norm_exp])
  have ip : Integrable (pol t) g.μ := e2.sub e3
  rw [← pe, dist_eq_norm, ← mul_sub, sub_sub_sub_cancel_right, norm_mul,
    Complex.norm_natCast, charFun_apply_real, ← integral_sub ie ip]
  have p : (n : ℝ) * (√n)⁻¹ ^ 3 = (√n)⁻¹ := by
    rcases n.eq_zero_or_pos with h | h
    · simp [h]
    field_simp
    exact (Real.sq_sqrt (by positivity)).symm
  have b := norm_integral_le_of_norm_le
    (f := fun x : ℝ => Complex.exp (t * x * Complex.I) - pol t x)
    (g := fun x => 4 * |t| ^ 3 * |x| ^ 3)
    (i3.const_mul _) (Eventually.of_forall (exp_error t))
  rw [integral_const_mul] at b
  refine (mul_le_mul_of_nonneg_left
    (b.trans (mul_le_mul_of_nonneg_left b3 (by positivity))) (by positivity)).trans_eq ?_
  conv_rhs => rw [← p]
  ring

theorem of_roots [IsFiniteMeasure ρ]
    (h : ∀ n, 0 < n → Nonempty (Root ρ n σ C)) : ρ = gauss σ := by
  apply Measure.ext_of_charFun
  funext t
  let g (n : ℕ) := if p : 0 < n then charFun (h n p).some.μ t - 1 else 0
  have hg : Tendsto (fun n : ℕ => n * g n) atTop (𝓝 (-((σ : ℂ) * t) ^ 2 / 2)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have H := (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
      tendsto_natCast_atTop_atTop)).const_mul (4 * |t| ^ 3 * (∫ x, |x| ^ 3 ∂(gauss C)))
    rw [mul_zero] at H
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ H
    filter_upwards [eventually_gt_atTop 0] with n hn
    unfold g; rw [dite_eq_left hn]
    exact Root.error ..
  rw [charFun_gauss]
  refine tendsto_nhds_unique
    ((tendsto_const_nhds (x := charFun ρ t)).congr' ?_)
    (Complex.tendsto_one_add_pow_exp_of_tendsto hg)
  filter_upwards [eventually_gt_atTop 0] with n hn
  unfold g; rw [dite_eq_left hn, add_comm 1, sub_add_cancel]
  exact Root.pow ..

end OAI.NumberTheory.HeckeWeil.G.Third
