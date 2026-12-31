module

public import OAI.Analysis.Langlands.LaplacePlancherel
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.Inversion

/-!
# Bilateral Laplace transforms: Plancherel after contour shift, polynomial-growth version

A mild extension of `HasLaplaceStrip.plancherel`: assuming polynomial growth
(rather than integrability along vertical lines), we obtain the same equality of
nonnegative integrals. See theorem `plancherel_poly` at the bottom.

We multiply on the transform side by a Gaussian
`exp((s-c)^2 / (4 * N))`, with center `c` free. On the time side this corresponds
to a *weighted* Gaussian smoothing. The result follows by limits using Fatou, with a
different choice of center according to which inequality we are proving.
-/

noncomputable section

namespace OAI.Analysis.Langlands

open MeasureTheory Set Filter
open Complex (I)
open scoped Topology Real


open scoped ENNReal

namespace LaplaceProof

private def ker (N : ℝ) (z : ℂ) (x : ℝ) : ℂ :=
  ((π / (N : ℂ)) ^ (1 / 2 : ℂ))⁻¹ * Complex.exp (-N * x ^ 2 + z * x)

private def damp (N : ℝ) (z : ℂ) : ℂ := Complex.exp (z ^ 2 / (4 * N))

private def weight (f : ℝ → ℂ) (z : ℂ) (x : ℝ) : ℂ := f x * Complex.exp (z * x)

private def smooth (N c : ℝ) (f : ℝ → ℂ) : ℝ → ℂ :=
  convolution f (ker N (-c)) (ContinuousLinearMap.mul ℂ ℂ) volume

variable {N : ℝ}

private lemma ker_cont (N : ℝ) (z : ℂ) : Continuous (ker N z) := by
  unfold ker
  fun_prop

private lemma ker_integrable (hN : 0 < N) (z : ℂ) : Integrable (ker N z) := by
  apply Integrable.const_mul
  simpa [← Complex.ofReal_pow] using GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (b := (N : ℂ)) (by simpa using hN) z (1 : ℝ)

private lemma ker_integral (hN : 0 < N) (z : ℂ) :
    ∫ x, ker N z x = damp N z := by
  unfold ker
  rw [integral_const_mul, inv_mul_eq_iff_eq_mul₀ (Complex.cpow_ne_zero_iff.mpr
    (.inl (div_ne_zero (by exact_mod_cast Real.pi_ne_zero) (by exact_mod_cast hN.ne'))))]
  simpa [damp, ← Complex.ofReal_pow] using GaussianFourier.integral_cexp_neg_mul_sq_norm_add
    (b := (N : ℂ)) (by simpa using hN) z (1 : ℝ)

private lemma ker_bdd (hN : 0 < N) (z : ℂ) :
    BddAbove (range fun x => ‖ker N z x‖) := by
  let A := ((π / (N : ℂ)) ^ (1 / 2 : ℂ))⁻¹
  refine ⟨‖A‖ * Real.exp (z.re ^ 2 / (4 * N)), ?_⟩
  rintro _ ⟨x, rfl⟩
  change ‖ker N z x‖ ≤ _
  rw [ker, norm_mul, Complex.norm_exp]
  gcongr
  simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
    Complex.ofReal_re, Complex.ofReal_im, sq]
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (z.re - 2 * N * x)]

private lemma weight_smooth (N c : ℝ) (f : ℝ → ℂ) (z : ℂ) :
    weight (smooth N c f) z = convolution (weight f z) (ker N (z - c))
      (ContinuousLinearMap.mul ℂ ℂ) volume := by
  funext x
  rw [weight, smooth, convolution_def, convolution_def, ← integral_mul_const]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  change f t * ker N (-c) (x - t) * _ = _ * ker N (z - c) (x - t)
  rw [ker, weight, ker, mul_assoc (f t) (Complex.exp _), mul_left_comm (Complex.exp _)]
  simp only [mul_assoc, ← Complex.exp_add]
  push_cast
  ring_nf

variable {f : ℝ → ℂ} {c : ℝ}

private lemma smooth_cont (hN : 0 < N) {z : ℂ} (hi : Integrable (weight f z)) (c : ℝ) :
    Continuous (smooth N c f) := by
  have h : Continuous (weight (smooth N c f) z) := by
    rw [weight_smooth]
    exact (ker_bdd hN _).continuous_convolution_right_of_integrable _ hi (ker_cont _ _)
  refine (h.mul (show Continuous (fun x : ℝ => Complex.exp (-(z * x))) by fun_prop)).congr ?_
  intro x
  simp [weight, mul_assoc, ← Complex.exp_add]

private lemma smooth_tendsto (hf : Continuous f) (hi : Integrable (weight f c)) (x : ℝ) :
    Tendsto (fun N => smooth N c f x) atTop (𝓝 (f x)) := by
  suffices h : Tendsto (fun N => weight (smooth N c f) c x) atTop (𝓝 (weight f c x)) by
    simpa only [weight, mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
      using h.mul_const (Complex.exp (-((c : ℂ) * x)))
  have hc : Continuous (weight f c) := hf.mul (by fun_prop)
  refine ((Real.tendsto_integral_gaussian_smul' hi (hc.continuousAt (x := x))).comp
    (tendsto_id.atTop_div_const (show 0 < π ^ 2 by positivity))).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  rw [weight_smooth, sub_self, convolution_def, Function.comp_apply]
  refine integral_congr_ae (.of_forall fun w ↦ ?_)
  have ha : Complex.arg ((π : ℂ) / N) ≠ π := by
    rw [← Complex.ofReal_div, Complex.arg_ofReal_of_nonneg (by positivity)]
    exact Real.pi_ne_zero.symm
  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  change _ = weight f c w * ker N 0 (x - w)
  rw [ker, ← Complex.inv_cpow _ _ ha, mul_comm (weight f c w)]
  simp only [smul_eq_mul]
  congr 1
  simp [← Complex.ofReal_pow]
  congr 2 <;> push_cast <;> field_simp

private lemma ker_mass (hN : 0 < N) :
    ∫⁻ x, ‖ker N 0 x‖ₑ = 1 := by
  have pos (x : ℝ) : ‖ker N 0 x‖ = (ker N 0 x).re := by
    let r := ((π / N) ^ (1 / 2 : ℝ))⁻¹ * Real.exp (-N * x ^ 2)
    have hr : ker N 0 x = r := by
      unfold r
      rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_cpow (by positivity)]
      simp [ker]
    rw [hr, Complex.norm_of_nonneg (by unfold r; positivity), Complex.ofReal_re]
  rw [← ofReal_integral_norm_eq_lintegral_enorm (ker_integrable hN _)]
  simp_rw [pos]
  change ENNReal.ofReal (∫ x, RCLike.re (ker N 0 x)) = 1
  rw [integral_re (ker_integrable hN _), ker_integral hN]
  simp [damp]

private lemma holder {a b : ℝ → ℝ≥0∞} (ha : Measurable a) (hb : Measurable b)
    (h : ∫⁻ x, b x = 1) :
    (∫⁻ x, a x * b x) ^ 2 ≤ ∫⁻ x, a x ^ 2 * b x := by
  have H := ENNReal.lintegral_mul_norm_pow_le (μ := volume)
    ((ha.pow_const 2).mul hb).aemeasurable hb.aemeasurable
    (p := 1 / 2) (q := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  rw [h, ENNReal.one_rpow, mul_one] at H
  have id (x y : ℝ≥0∞) : (x ^ 2 * y) ^ (1 / 2 : ℝ) * y ^ (1 / 2 : ℝ) = x * y := by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), mul_assoc,
      ← pow_two, ← mul_pow, ← ENNReal.rpow_natCast_mul]
    norm_num
  simp only [Pi.mul_apply, id] at H
  refine (pow_le_pow_left' H 2).trans_eq ?_
  rw [← ENNReal.rpow_mul_natCast]
  norm_num

private lemma smooth_contraction (hN : 0 < N) (hf : Continuous f) (c : ℝ) :
    ∫⁻ x, ‖weight (smooth N c f) c x‖ₑ ^ 2 ≤ ∫⁻ x, ‖weight f c x‖ₑ ^ 2 := by
  rw [weight_smooth, sub_self]
  have hc : Measurable (weight f c) := (hf.mul (by fun_prop)).measurable
  have hk := (ker_cont N 0).measurable
  calc
    _ ≤ ∫⁻ x, ∫⁻ t, ‖weight f c t‖ₑ ^ 2 * ‖ker N 0 (x - t)‖ₑ := by
      refine lintegral_mono fun x ↦ ?_
      rw [convolution_def]
      change ‖∫ t, weight f c t * ker N 0 (x - t)‖ₑ ^ 2 ≤ _
      refine (pow_le_pow_left' (enorm_integral_le_lintegral_enorm _) 2).trans ?_
      simp only [enorm_mul]
      exact holder hc.enorm (by fun_prop)
        ((lintegral_sub_left_eq_self (fun y ↦ ‖ker N 0 y‖ₑ) x).trans (ker_mass hN))
    _ = _ := by
      rw [lintegral_lintegral_swap]
      · refine lintegral_congr fun t ↦ ?_
        rw [lintegral_const_mul _ (by fun_prop),
          lintegral_sub_right_eq_self (fun y ↦ ‖ker N 0 y‖ₑ),
          ker_mass hN, mul_one]
      · unfold Function.uncurry
        fun_prop

variable {F : ℂ → ℂ} {a b d σ : ℝ}

private structure Strip (f : ℝ → ℂ) (F : ℂ → ℂ) (a b d : ℝ) : Prop where
  continuous : Continuous f
  mem : d ∈ Icc a b
  initial : ∀ z : ℂ, z.re = d → Integrable (weight f z) ∧ F z = ∫ x, weight f z x
  hol : DifferentiableOn ℂ F {z | z.re ∈ Icc a b}
  poly : ∃ (k : ℤ) (T : ℝ), ∀ z : ℂ, z.re ∈ Icc a b → T ≤ |z.im| → ‖F z‖ ≤ |z.im| ^ k

private lemma norm_damp (N : ℝ) (z : ℂ) :
    ‖damp N z‖ = Real.exp (z.re ^ 2 / (4 * N)) * Real.exp (- (4 * N)⁻¹ * z.im ^ 2) := by
  rw [damp, Complex.norm_exp, ← Real.exp_add]
  congr 1
  rw [show 4 * (N : ℂ) = ((4 * N : ℝ) : ℂ) by push_cast; rfl, Complex.div_ofReal_re, sq,
    Complex.mul_re]
  ring

private lemma bound (h : Strip f F a b d) (hN : 0 < N) (c : ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∃ T, ∀ z : ℂ, z.re ∈ Icc a b → T ≤ |z.im| →
      ‖F z * damp N (z - c)‖ ≤ ε * Real.exp (-((4 * N)⁻¹ / 2) * z.im ^ 2) := by
  let p := (4 * N)⁻¹ / 2
  have hp : 0 < p := by unfold p; positivity
  obtain ⟨k, T, hT⟩ := h.poly
  obtain ⟨K, hK⟩ := isCompact_Icc.bddAbove_image
    (show ContinuousOn (fun x => Real.exp ((x - c) ^ 2 / (4 * N))) (Icc a b) by fun_prop)
  have ht : Tendsto (fun x : ℝ => x ^ k * Real.exp (-p * x) * K) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero k p hp).mul_const K
  obtain ⟨S, hS⟩ := eventually_atTop.1 (ht.eventually (ge_mem_nhds hε))
  refine ⟨max T (max S 1), fun z hz hTS ↦ ?_⟩
  simp only [max_le_iff] at hTS
  rw [norm_mul, norm_damp, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
    Complex.ofReal_im, sub_zero, show (4 * N)⁻¹ = p + p from (add_halves _).symm,
    neg_add, add_mul, Real.exp_add, mul_comm (Real.exp ((z.re - c) ^ 2 / (4 * N)))]
  rw [show (p + p) / 2 = p by ring, mul_right_comm (Real.exp _) (Real.exp _),
    ← mul_assoc, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ (hS _ hTS.2.1)) (by positivity)
  have sq : |z.im| ≤ z.im ^ 2 := by
    rw [← sq_abs]
    nlinarith [hTS.2.2]
  exact mul_le_mul (mul_le_mul (hT _ hz hTS.1)
    (Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left sq (by linarith)))
    (by positivity) (by positivity)) (hK ⟨_, hz, rfl⟩) (by positivity) (by positivity)

private lemma strip_smooth (h : Strip f F a b d) (hN : 0 < N) (c : ℝ) :
    HasLaplaceStrip (smooth N c f) (fun z ↦ F z * damp N (z - c)) a b := by
  have hi := (h.initial d rfl).1
  have hol : DifferentiableOn ℂ (fun z ↦ F z * damp N (z - c)) {z | z.re ∈ Icc a b} :=
    h.hol.mul (by unfold damp; fun_prop)
  refine ⟨smooth_cont hN hi c, ⟨d, h.mem, ?_, ?_⟩, hol, ?_, ?_⟩
  · change Integrable (weight (smooth N c f) d)
    rw [weight_smooth]
    exact hi.integrable_convolution _ (ker_integrable hN _)
  · intro z hz
    change F z * _ = ∫ x, weight (smooth N c f) z x
    rw [weight_smooth, integral_convolution _ (h.initial z hz).1 (ker_integrable hN _),
      ker_integral hN, (h.initial z hz).2]
    rfl
  · intro σ hσ
    obtain ⟨T, hT⟩ := bound h hN c 1 zero_lt_one
    have hc := hol.continuousOn.comp_continuous
      (show Continuous (fun t : ℝ => (σ : ℂ) + t * I) by fun_prop)
      (fun t ↦ by simpa using hσ)
    rw [← integrableOn_univ, ← union_compl_self (Icc (-T) T)]
    refine IntegrableOn.union hc.integrableOn_Icc ?_
    refine ((integrable_exp_neg_mul_sq (show 0 < (4 * N)⁻¹ / 2 by positivity)).integrableOn).mono'
      hc.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc.compl] with t ht
    have : T ≤ |t| := le_of_not_gt fun h ↦ ht (abs_le.mp h.le)
    simpa using hT ((σ : ℂ) + t * I) (by simpa using hσ) (by simpa using this)
  · intro ε hε
    obtain ⟨T, hT⟩ := bound h hN c ε hε
    refine ⟨T, fun z hz ht ↦ (hT z hz ht).trans (mul_le_of_le_one_right hε.le ?_)⟩
    rw [neg_mul, Real.exp_le_one_iff, neg_nonpos]
    positivity

private def energy (f : ℝ → ℂ) : ℝ≥0∞ := ∫⁻ x, ‖f x‖ₑ ^ 2

private lemma energy_lim (g : ℝ → ℝ → ℂ) (B : ℝ → ℝ≥0∞) {L : ℝ≥0∞}
    (hc : ∀ N > 0, Continuous (g N)) (ht : ∀ x, Tendsto (fun N => g N x) atTop (𝓝 (f x)))
    (hb : ∀ N > 0, energy (g N) ≤ B N) (hB : Tendsto B atTop (𝓝 L)) :
    energy f ≤ L := by
  let M : ℕ → ℝ := fun n => n + 1
  have hM : Tendsto M atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hp (n) : 0 < M n := by unfold M; positivity
  calc
    _ = ∫⁻ x, liminf (fun n => ‖g (M n) x‖ₑ ^ 2) atTop := lintegral_congr fun x =>
      (ENNReal.Tendsto.pow ((ht x).comp hM).enorm).liminf_eq.symm
    _ ≤ liminf (fun n => energy (g (M n))) atTop :=
      lintegral_liminf_le fun n => (hc _ (hp n)).measurable.enorm.pow_const _
    _ ≤ liminf (B ∘ M) atTop := liminf_le_liminf (.of_forall fun n => hb _ (hp n))
    _ = L := (hB.comp hM).liminf_eq

private def line (σ t : ℝ) : ℂ := σ + (↑(2 * π * t) : ℂ) * I

private lemma cont_line (h : Strip f F a b d) (hσ : σ ∈ Ioo a b) :
    Continuous (F ∘ line σ) :=
  h.hol.continuousOn.comp_continuous (by unfold line; fun_prop)
    (fun t ↦ by simpa [line] using Ioo_subset_Icc_self hσ)

private lemma energy_weight (f : ℝ → ℂ) (σ : ℝ) :
    energy (weight f σ) = ∫⁻ x, ‖f x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (2 * σ * x)) := by
  refine lintegral_congr fun x ↦ ?_
  rw [weight, enorm_mul, mul_pow, mul_assoc, two_mul, Real.exp_add,
    ENNReal.ofReal_mul (Real.exp_pos _).le, ← ofReal_norm (Complex.exp _)]
  simp [Complex.norm_exp, sq]

private lemma energy_eq (h : Strip f F a b d) (hN : 0 < N) (hσ : σ ∈ Ioo a b) (c : ℝ) :
    energy (weight (smooth N c f) σ) =
      energy (fun t => (F ∘ line σ) t * damp N (line σ t - c)) := by
  rw [energy_weight]
  exact (strip_smooth h hN c).plancherel hσ

private lemma damp_tendsto (z : ℂ) : Tendsto (fun N => damp N z) atTop (𝓝 1) := by
  simpa [damp, div_eq_mul_inv] using (tendsto_inv_atTop_zero.ofReal.mul_const
    (4 : ℂ)⁻¹).const_mul (z ^ 2) |>.cexp

private lemma forward (h : Strip f F a b d) (hσ : σ ∈ Ioo a b) :
    energy (weight f σ) ≤ energy (F ∘ line σ) := by
  refine energy_lim (fun N ↦ weight (smooth N d f) σ)
    (fun N ↦ energy (F ∘ line σ) * ‖damp N (σ - d)‖ₑ ^ 2) ?_ ?_ ?_ ?_
  · intro N hN
    exact (strip_smooth h hN d).continuous.mul (by fun_prop)
  · intro x
    exact (smooth_tendsto h.continuous (h.initial d rfl).1 x).mul_const _
  · intro N hN
    rw [energy_eq h hN hσ]
    unfold energy
    rw [← lintegral_mul_const _ ((cont_line h hσ).measurable.enorm.pow_const _)]
    refine lintegral_mono fun t ↦ ?_
    dsimp only
    rw [enorm_mul, mul_pow]
    gcongr
    rw [← ofReal_norm, ← ofReal_norm, norm_damp, norm_damp]
    have hline : (line σ t).re = σ := by simp [line]
    simp only [Complex.sub_re, Complex.ofReal_re, hline, Complex.sub_im,
      Complex.ofReal_im, sub_zero]
    gcongr 3
    rw [neg_mul, zero_pow (by decide), mul_zero, neg_nonpos]
    positivity
  · simpa using ENNReal.Tendsto.const_mul (a := energy (F ∘ line σ))
      (ENNReal.Tendsto.pow (n := 2) (damp_tendsto (σ - d)).enorm) (.inl (by simp))

private lemma reverse (h : Strip f F a b d) (hσ : σ ∈ Ioo a b) :
    energy (F ∘ line σ) ≤ energy (weight f σ) := by
  refine energy_lim (fun N t ↦ (F ∘ line σ) t * damp N (line σ t - σ))
    _ ?_ ?_ ?_ tendsto_const_nhds
  · exact fun N _ => (cont_line h hσ).mul (by unfold line damp; fun_prop)
  · intro t
    simpa using (damp_tendsto (line σ t - σ)).const_mul ((F ∘ line σ) t)
  · intro N hN
    rw [← energy_eq h hN hσ]
    exact smooth_contraction hN h.continuous σ

end LaplaceProof

open LaplaceProof

/-- Weighted Plancherel after shifting bilateral Laplace contour.

Here `F` is holomorphic with polynomial growth on a vertical strip, and on one
line given by an absolutely convergent integral involving the continuous function
`f`. On another, interior line, there is an equality of nonnegative integrals, finite
or infinite. Frequencies are measured in turns.
-/
public theorem plancherel_poly {f : ℝ → ℂ} {F : ℂ → ℂ} {a b d σ : ℝ}
    (hf : Continuous f) (hd : d ∈ Icc a b)
    (hi : ∀ z : ℂ, z.re = d →
      Integrable (fun x : ℝ => f x * Complex.exp (z * x)) ∧
      F z = ∫ x : ℝ, f x * Complex.exp (z * x))
    (hF : DifferentiableOn ℂ F {z | z.re ∈ Icc a b})
    (hp : ∃ (k : ℤ) (T : ℝ), ∀ z : ℂ, z.re ∈ Icc a b → T ≤ |z.im| → ‖F z‖ ≤ |z.im| ^ k)
    (hσ : σ ∈ Ioo a b) :
    (∫⁻ x, ‖f x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (2 * σ * x))) =
      ∫⁻ t : ℝ, ‖F (σ + ↑(2 * π * t) * I)‖ₑ ^ 2 := by
  have h : Strip f F a b d := ⟨hf, hd, hi, hF, hp⟩
  rw [← energy_weight]
  exact (forward h hσ).antisymm (reverse h hσ)

end OAI.Analysis.Langlands
