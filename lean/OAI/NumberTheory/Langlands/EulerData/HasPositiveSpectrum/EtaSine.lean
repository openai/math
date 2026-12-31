module

public import OAI.NumberTheory.Langlands.EulerData.HasPositiveSpectrum.EtaShift

/-!
# Sine identity and horizontal correction

We express the imaginary part (analytically, `imagPart`) of the centered
spectral zeta function of nonreal parameters, initially on `Re u > 1`, as a
sine times the desired ordinate eta function plus correction (`sine`). For
this we use conjugate-reflection symmetry twice: once to extract the sine as
a phase difference in complex powers, and once to cancel linear terms in a
binomial expansion. The correction inside the sine factor vanishes identically
in the critical case.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.EulerData

open Set Filter Complex
open scoped Topology Real ComplexConjugate

open ZetaReg Mellin

namespace HasPositiveSpectrum

variable {K : Type} [Field K] [NumberField K] {D : EulerData K} {m : ℂ → ℕ} {b : ℝ → ℕ}
  (sp : D.HasPositiveSpectrum m b) (hD : D.Tempered)
def height (z : ℂ) : ℂ := ((|z.im| : ℝ) : ℂ) / (2*π)
def weight (z : ℂ) : ℂ := Real.sign z.im
def horizontal (z : ℂ) : ℂ := I * weight z * ((1/2 - z.re)/(2*π))

private def refl : ℂ ≃ ℂ := (show Function.Involutive (fun z : ℂ ↦ 1-conj z) from by
  intro z; simp).toPerm

variable {z : ℂ}

private lemma weight_sq (hz : z.im ≠ 0) : weight z ^ 2 = 1 := by
  rcases lt_or_gt_of_ne hz with h|h
  · norm_num [weight, Real.sign_of_neg h]
  · simp [weight, Real.sign_of_pos h]

private lemma norm_weight (z : ℂ) : ‖weight z‖ ≤ 1 := by
  by_cases hz : z.im = 0
  · simp [weight, hz]
  have := congrArg norm (weight_sq hz)
  rw [norm_pow, norm_one] at this
  nlinarith

@[simp] private lemma refl_im (z : ℂ) : (refl z).im = z.im := by
  change (1-conj z).im = _
  simp

@[simp] private lemma refl_re (z : ℂ) : (refl z).re = 1-z.re := by
  change (1-conj z).re = _
  simp

@[simp] private lemma height_refl (z : ℂ) : height (refl z) = height z := by simp [height]
@[simp] private lemma weight_refl (z : ℂ) : weight (refl z) = weight z := by simp [weight]

@[simp] private lemma horizontal_refl (z : ℂ) : horizontal (refl z) = -horizontal z := by
  simp [horizontal]
  ring

private lemma height_pos (hz : z.im ≠ 0) : 0 < (height z).re := by
  rw [height, ← ofReal_ofNat, ← ofReal_mul, div_ofReal_re, ofReal_re]
  positivity

private lemma shifted_pos (hz : z.im ≠ 0) : 0 < (height z + horizontal z).re := by
  simpa [horizontal, weight, div_im] using height_pos hz

private lemma factor (hz : z.im ≠ 0) :
    freq (1/2) z = (-I * weight z) * (height z + horizontal z) := by
  rcases lt_or_gt_of_ne hz with h|h
  · simp [weight, height, horizontal, freq, Real.sign_of_neg h, abs_of_neg h]
    apply Complex.ext <;> simp [div_re, div_im]
  · simp [weight, height, horizontal, freq, Real.sign_of_pos h, abs_of_pos h]
    apply Complex.ext <;> simp [div_re, div_im]
    ring

private lemma power (hz : z.im ≠ 0) (u : ℂ) :
    freq (1/2) z ^ (-u) =
      exp (I * (π*u/2) * weight z) * (height z + horizontal z) ^ (-u) := by
  have hn : -I * weight z ≠ 0 := by
    refine mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (fun h ↦ ?_)
    simpa [h] using weight_sq hz
  have hr : 0 ≤ (-I * weight z).re := by simp [weight]
  have hl : log (-I * weight z) = -((π : ℂ)/2) * I * weight z := by
    rcases lt_or_gt_of_ne hz with h|h
    · rw [weight, Real.sign_of_neg h, ofReal_neg, ofReal_one, neg_mul_neg, mul_one, log_I]
      ring
    · rw [weight, Real.sign_of_pos h, ofReal_one, mul_one, log_neg_I, mul_one]
  rw [factor hz, mul_cpow hn hr (shifted_pos hz), cpow_def_of_ne_zero hn, hl]
  ring_nf

private lemma power_sine (hz : z.im ≠ 0) (u : ℂ) :
    (freq (1/2) z ^ (-u) - conj (freq (1/2) (refl z) ^ (-conj u))) / (2*I) =
      sin (π*u/2) * weight z * (height z + horizontal z) ^ (-u) := by
  have harg : (height z + horizontal z).arg ≠ π := by
    have := abs_arg_lt_pi_div_two_iff.mpr (.inl (shifted_pos hz))
    linarith [abs_lt.mp this, Real.pi_pos]
  have hc : conj ((height z + -horizontal z) ^ (-conj u)) = (height z + horizontal z) ^ (-u) := by
    have h := cpow_conj _ (-conj u) harg
    simpa [height, horizontal, weight, map_ofNat] using h.symm
  have he : conj (exp (I * (π*conj u/2) * weight z)) = exp (-(I * (π*u/2)*weight z)) := by
    simp [← exp_conj, weight, map_ofNat]
  rw [power hz, power (z := refl z) (by simpa), height_refl, horizontal_refl,
      weight_refl, map_mul, he, hc, ← sub_mul, ← div_mul_eq_mul_div]
  congr 1
  set x := (π : ℂ)*u/2
  rw [show I*x*weight z = (x*weight z)*I by ring, ← neg_mul, exp_mul_I, exp_mul_I,
    cos_neg, sin_neg]
  have hs : sin (x * weight z) = sin x * weight z := by
    rcases lt_or_gt_of_ne hz with h|h
    · simp [weight, Real.sign_of_neg h]
    · simp [weight, Real.sign_of_pos h]
  rw [hs, div_eq_iff (mul_ne_zero (by norm_num) I_ne_zero)]
  ring

include sp

private lemma nonreal_refl (z : ℂ) : nonreal m (refl z) = nonreal m z := by
  have h : m (refl z) = m z := sp.symmetry z
  simp [nonreal, h]

private lemma seqHeight : SequenceHyp (nonreal m) height where
  count := sp.nonreal_count.of_le (A := 1) (B := 2*π) (fun z hz ↦ by
    have h := sp.strip z (nonreal_support hz).1
    rw [id, height, norm_div, norm_real, Real.norm_eq_abs, abs_abs, ← ofReal_ofNat, ← ofReal_mul,
      norm_real, Real.norm_of_nonneg (by positivity), mul_div_cancel₀ _ (by positivity)]
    exact (norm_le_abs_re_add_abs_im z).trans (by rw [abs_of_pos h.1]; gcongr; exact h.2.le))
  ne _ hz := ne_of_apply_ne re (height_pos (nonreal_support hz).2).ne'
  re _ hz := (height_pos (nonreal_support hz).2).le

private lemma hor_bound (z : ℂ) (hz : nonreal m z ≠ 0) : ‖horizontal z‖ ≤ 1 := by
  have h := sp.strip z (nonreal_support hz).1
  rw [horizontal, norm_mul, norm_mul, norm_I, one_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (norm_weight z)).trans ?_
  have he : (1/2 - (z.re : ℂ))/(2*π) = (↑((1/2-z.re)/(2*π)) : ℂ) := by push_cast; rfl
  rw [he, norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < 2*π),
      div_le_one (by positivity), abs_le]
  constructor <;> linarith [Real.two_le_pi]

variable {u : ℂ}

omit sp in
def ordinate (m : ℂ → ℕ) (u : ℂ) : ℂ :=
  ∑' z, nonreal m z * weight z * height z ^ (-u)

omit sp in
def correction (m : ℂ → ℕ) (u : ℂ) : ℂ :=
  ∑' z, nonreal m z * weight z * rem 2 (height z) (horizontal z) u

private lemma ordinate_series (hu : 1 < u.re) :
    SeriesAt (fun z v ↦ nonreal m z * weight z * height z ^ (-v)) u := by
  simpa [rem] using sp.seqHeight.weighted_rem norm_weight (a := fun _ ↦ 0)
    (by simpa using sp.seqHeight.ne) (A := 0) (by simp) (k := 0) (u := u) (by simpa using hu)

lemma analytic_ordinate (hu : 1 < u.re) : AnalyticAt ℂ (ordinate m) u :=
  (sp.ordinate_series hu).analytic

lemma hasSum_ordinate (hu : 1 < u.re) :
    HasSum (fun z ↦ m z * weight z * height z ^ (-u)) (ordinate m u) := by
  refine (sp.ordinate_series hu).hasSum.congr_fun (fun z ↦ ?_)
  by_cases hz : z.im = 0
  · simp [weight, hz]
  · simp [nonreal, hz]

private lemma correction_series (hu : -1 < u.re) :
    SeriesAt (fun z v ↦ nonreal m z * weight z * rem 2 (height z) (horizontal z) v) u :=
  sp.seqHeight.weighted_rem norm_weight
    (fun _ hz ↦ ne_of_apply_ne re (shifted_pos (nonreal_support hz).2).ne')
    sp.hor_bound (by push_cast; linarith)

lemma analytic_correction (hu : -1 < u.re) : AnalyticAt ℂ (correction m) u :=
  (sp.correction_series hu).analytic

omit sp in
lemma correction_zero (m : ℂ → ℕ) : correction m 0 = 0 := by simp [correction, rem_two_zero]

omit sp in
lemma correction_eq_zero (h : ∀ z, m z ≠ 0 → z.re = 1/2) : correction m = 0 := by
  ext u : 1
  unfold correction
  have he (z : ℂ) : nonreal m z * weight z * rem 2 (height z) (horizontal z) u = 0 := by
    by_cases hz : nonreal m z = 0
    · simp [hz]
    simp [horizontal, h z (nonreal_support hz).1, rem_two]
  simp [he]

omit sp in
private lemma hasSum_negate {f : ℂ → ℂ} {s : ℂ} (hf : HasSum f s)
    (he : ∀ z, f (refl z) = -f z) : s = 0 := by
  have hneg : s = -s := (refl.hasSum_iff.mpr hf).unique (hf.neg.congr_fun he)
  linear_combination hneg/2

omit sp in
def imagPart (f : ℂ → ℂ) (u : ℂ) : ℂ := (f u - conj (f (conj u))) / (2*I)

lemma sine {g : ℂ → ℂ} (hg : HasZeta (nonreal m) (freq (1/2)) g) (hu : 1 < u.re) :
    imagPart (zeta g) u = sin (π*u/2) * (ordinate m u + correction m u) := by
  let s := sin (π*u/2)
  have h :
      HasSum (fun z ↦ s * (nonreal m z * weight z * (height z + horizontal z)^(-u)))
        (imagPart (zeta g) u) := by
    refine (((hg.hasSum u hu).sub
      ((refl.hasSum_iff.mpr (hg.hasSum (conj u) hu)).map conj continuous_conj)).div_const
      (2*I)).congr_fun (fun z ↦ ?_)
    simp only [Function.comp_apply, map_mul, map_natCast, sp.nonreal_refl]
    by_cases hz : nonreal m z = 0
    · simp [hz]
    rw [← mul_sub, mul_div_assoc, power_sine (nonreal_support hz).2]
    dsimp only [s]
    ring
  have hdiff : HasSum (fun z ↦
      -(s * (nonreal m z * weight z * (u * (horizontal z * height z ^ (-(u+1)))))))
      (imagPart (zeta g) u - s * (ordinate m u + correction m u)) := by
    refine (h.sub (((sp.ordinate_series hu).hasSum.add
      (sp.correction_series (by linarith)).hasSum).mul_left s)).congr_fun (fun z ↦ ?_)
    rw [rem_two]
    ring
  exact sub_eq_zero.mp (hasSum_negate hdiff (fun z ↦ by simp [sp.nonreal_refl]))

end HasPositiveSpectrum
end OAI.NumberTheory.Langlands.EulerData
