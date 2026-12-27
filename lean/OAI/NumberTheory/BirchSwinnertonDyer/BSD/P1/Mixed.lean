module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Weil
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.FourierTransform
import OAI.NumberTheory.BirchSwinnertonDyer.Test
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Inversion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Correlation
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Mixed form and distant shifts

Consequences of the signed explicit formula. In particular, after
scaling down at a distant shift only one mass interaction survives:
all signed spectral points are strictly interior to the strip and so
each contributes negligibly (and dominated convergence applies).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1

open Common Filter Set MeasureTheory
open scoped Topology Real Matrix Matrix.Norms.Frobenius ComplexConjugate

section

variable {G : Type} [Finite G] {f : G → ℝ → ℝ}

omit [Finite G] in
lemma BVTest.shift_right (hf : BVTest f) (t : ℝ) :
    BVTest (fun g x ↦ f g (x - t)) := by
  simpa only [sub_eq_add_neg] using hf.comp_add (-t)

lemma mass_shift_right (f : G → ℝ → ℝ) (t a : ℝ) :
    mass (fun g x ↦ f g (x - t)) a = Real.exp (a * t) * mass f a := by
  let := Fintype.ofFinite G
  rw [mass_def, mass_def, mul_left_comm _ (Nat.card G : ℝ)⁻¹]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [← integral_add_right_eq_self _ t, ← integral_const_mul]
  simp only [add_sub_cancel_right, ← mul_assoc, ← Real.exp_add, mul_add, add_comm (a * t)]

variable [Group G] (r : Irr G) (f h : G → ℝ → ℝ)

lemma weilH_shift_first (t : ℝ) (s : ℂ) :
    weilH r (fun g x ↦ f g (x - t)) h s =
      Complex.exp ((s - 1/2) * t) * weilH r f h s := by
  rw [weilH, weilH, fourier_shift, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

end

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {f h : Gal(K/ℚ) → ℝ → ℝ}

variable (K) in
/-- Orientation for use with `corr L f h t`: the Fourier matrix of
`h` in the non-adjoint slot. -/
def yPair (f h : Gal(K/ℚ) → ℝ → ℝ) : ℝ :=
  ∑ r : Irr Gal(K/ℚ),
    (∫ y, weilH r h f (center y) * archLogDeriv r (center y)).re / (2 * π)

lemma tendsto_yPair_right (f h : Gal(K/ℚ) → ℝ → ℝ) :
    Tendsto (fun t ↦ yPair K f (fun g x ↦ h g (x - t))) (cocompact ℝ) (𝓝 0) := by
  unfold yPair
  rw [← Finset.sum_const_zero (s := (Finset.univ : Finset (Irr Gal(K/ℚ))))]
  refine tendsto_finsetSum _ fun r _ ↦ ?_
  have lim := ((Complex.continuous_re.tendsto _).comp (tendsto_laplace_cocompact
    (fun y ↦ weilH r h f (center y) * archLogDeriv r (center y)))).div_const (2 * π)
  simp only [Complex.zero_re, zero_div] at lim
  apply lim.congr
  intro t
  have he (y : ℝ) : (center y - 1/2) * t = Complex.I * t * y := by
    unfold center; ring
  simp only [Function.comp_apply, laplace, weilH_shift_first, he, mul_assoc]

lemma tendsto_yPair_left (f h : Gal(K/ℚ) → ℝ → ℝ) :
    Tendsto (fun t ↦ yPair K (fun g x ↦ f g (x - t)) h) (cocompact ℝ) (𝓝 0) := by
  refine ((tendsto_yPair_right f h).comp (show Tendsto Neg.neg _ _ from
    (Homeomorph.neg ℝ).map_cocompact.le)).congr fun t ↦ ?_
  have e (r : Irr Gal(K/ℚ)) (s : ℂ) :
      weilH r h (fun g x ↦ f g (x - t)) s =
      weilH r (fun g x ↦ h g (x - -t)) f s := by
    rw [← weilH_shift _ _ _ (-t)]
    simp
  simp only [Function.comp_apply, yPair, e]

namespace BVTest

lemma yTerm_add (hf : BVTest f) (hh : BVTest h) :
    yTerm K (f + h) = yTerm K f + yTerm K h + yPair K f h + yPair K h f := by
  simp only [yTerm, yPair, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have i₁ := hf.integrable_arch hf r
  have i₂ := hh.integrable_arch hh r
  have i₃ := hh.integrable_arch hf r
  have i₄ := hf.integrable_arch hh r
  rw [← (hf.add hh).re_integral_arch, ← hf.re_integral_arch, ← hh.re_integral_arch]
  simp only [← add_div, ← Complex.add_re]
  rw [← integral_add' i₁ i₂, ← integral_add' (i₁.add i₂) i₃,
    ← integral_add' ((i₁.add i₂).add i₃) i₄]
  congr 2
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp only [Pi.add_apply, weilH, hf.fourier_add hh, Matrix.conjTranspose_add, add_mul, mul_add, Matrix.trace_add]
  ring

lemma mixed_formula [Places K] (hf : BVTest f) (hh : BVTest h) :
    weil K (f + h) - weil K f - weil K h =
      mass f (1/2) * mass h (-1/2) + mass h (1/2) * mass f (-1/2)
        + yPair K f h + yPair K h f - pSum K univ f h - pSum K univ h f := by
  rw [(hf.add hh).weil_eq, hf.weil_eq, hh.weil_eq, hf.mass_add hh, hf.mass_add hh,
    hf.yTerm_add hh]
  simp only [pTerm, ← pSum_univ, hf.pSum_add_left hh (hf.add hh),
    hf.pSum_add_right hf hh, hh.pSum_add_right hf hh]
  ring

private lemma tendsto_weilSum (hf : BVTest f) (hh : BVTest h) (r : Irr Gal(K/ℚ)) :
    Tendsto (fun t ↦ (Real.exp (-t/2) : ℂ) *
      weilSum r (fun g x ↦ h g (x - t)) f) atTop (𝓝 0) := by
  let z := fun s ↦ (signedOrder r s : ℂ) * weilH r h f s
  have hs : Summable z := (hh.hasSum_weilSum hf r).summable
  suffices lim : Tendsto (fun t : ℝ ↦ ∑' s : ℂ, Complex.exp ((s - 1) * t) * z s)
      atTop (𝓝 0) by
    apply lim.congr
    intro t
    rw [weilSum, ← tsum_mul_left]
    refine tsum_congr fun s ↦ ?_
    rw [weilH_shift_first, Complex.ofReal_exp,
      show (s - 1) * t = ↑(-t/2 : ℝ) + (s - 1/2) * t by push_cast; ring, Complex.exp_add]
    dsimp only [z]
    ring
  rw [← tsum_zero (α := ℂ) (β := ℂ)]
  apply tendsto_tsum_of_dominated_convergence hs.norm
  · intro s
    by_cases hs : signedOrder r s = 0
    · simp [z, hs]
    rw [← zero_mul (z s)]
    refine Tendsto.mul_const _ (tendsto_zero_iff_norm_tendsto_zero.mpr ?_)
    simp only [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, Complex.sub_re, Complex.one_re]
    exact Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
      (sub_neg.mpr (inStrip_of_signedOrder_ne_zero hs).2))
  · filter_upwards [eventually_ge_atTop 0] with t ht s
    by_cases hs : signedOrder r s = 0
    · simp [z, hs]
    rw [norm_mul, Complex.norm_exp]
    apply mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr ?_)
    simpa using mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (inStrip_of_signedOrder_ne_zero hs).2.le) ht

private lemma tendsto_mixed_weil (hf : BVTest f) (hh : BVTest h) :
    Tendsto (fun t ↦
      let h' := fun g x ↦ h g (x - t)
      Real.exp (-t/2) * (weil K (f + h') - weil K f - weil K h'))
      atTop (𝓝 0) := by
  have lim := tendsto_finsetSum Finset.univ (fun r _ ↦ hf.tendsto_weilSum hh r)
  rw [Finset.sum_const_zero] at lim
  rw [Complex.isometry_ofReal.isEmbedding.tendsto_nhds_iff, Complex.ofReal_zero]
  refine lim.congr fun t ↦ ?_
  simp only [Function.comp_apply, ← Finset.mul_sum, Complex.ofReal_mul, Complex.ofReal_sub]
  rw [hf.weil_add (hh.shift_right t), sum_weilSum_swap K f]
  ring

variable [Places K]

lemma tendsto_scaled_pSum (hf : BVTest f) (hh : BVTest h) :
    Tendsto (fun t ↦ Real.exp (-t/2) * pSum K univ f (fun g x ↦ h g (x - t)))
      atTop (𝓝 (mass f (-1/2) * mass h (1/2))) := by
  have l : Tendsto (fun t ↦ Real.exp (-t/2)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.atBot_div_const (by norm_num))
  have main := ((l.mul (
    ((l.mul_const (mass f (1/2) * mass h (-1/2))).add
      ((tendsto_yPair_right f h).mono_left atTop_le_cocompact)).add
      ((tendsto_yPair_left h f).mono_left atTop_le_cocompact))).sub
      (hf.tendsto_mixed_weil hh)).add_const (mass f (-1/2) * mass h (1/2))
  rw [zero_mul, sub_self, zero_add] at main
  obtain ⟨R, hR⟩ := hh.corr_eq_zero_outside hf
  apply main.congr'
  filter_upwards [eventually_ge_atTop R] with t ht
  have hz : pSum K univ (fun g x ↦ h g (x - t)) f = 0 := by
    rw [pSum_univ]
    rw [← tsum_zero (α := ℝ) (β := PrimeIndex)]
    refine tsum_congr fun j ↦ ?_
    rw [pCorr, corr_shift_left, hR, mul_zero]
    exact lt_of_lt_of_le (by linarith [primeTime_pos j]) (le_abs_self _)
  dsimp only
  rw [hf.mixed_formula (hh.shift_right t), hz, mass_shift_right, mass_shift_right]
  have he : Real.exp (-t/2) * Real.exp (1/2 * t) = 1 := by
    rw [← Real.exp_add, show -t/2 + 1/2 * t = 0 by ring, Real.exp_zero]
  rw [show -1/2 * t = -t/2 by ring]
  linear_combination - mass f (-1/2) * mass h (1/2) * he

end BVTest

def firstPrimes (S : Set Nat.Primes) : Set PrimeIndex :=
  {j | j.2 = 1 ∧ j.1 ∈ S}

private lemma summable_scaled_compl {S : Set Nat.Primes} (hS : S ∈ cofinite) :
    Summable (fun j : ↥(firstPrimes S)ᶜ ↦
      Real.exp (-primeTime j / 2) * primeWeight j) := by
  let T : Set PrimeIndex := {j | 3 ≤ (j.2 : ℕ) ∨ j.1 ∉ S}
  have hT := summable_primeWeight_of_finite (S := T) (p := Sᶜ) hS
    (fun _ hj h ↦ Or.resolve_left hj (not_le_of_gt h))
  let e (j : ↥(firstPrimes S)ᶜ) : T :=
    ⟨(j.val.1, j.val.2 + j.val.2), by
      by_cases hj : j.val.2 = 1
      · exact .inr fun h ↦ j.prop ⟨hj, h⟩
      · left
        have : (j.val.2 : ℕ) ≠ 1 := fun h ↦ hj (Subtype.ext h)
        have := j.val.2.pos
        show 3 ≤ (j.val.2 : ℕ) + (j.val.2 : ℕ)
        omega⟩
  have inj : Function.Injective e := by
    intro j k eq
    have h₁ := congrArg (fun t : T ↦ t.val.1) eq
    have h₂ := congrArg (fun t : T ↦ (t.val.2 : ℕ)) eq
    change (j.val.2 : ℕ) + j.val.2 = (k.val.2 : ℕ) + k.val.2 at h₂
    have h : (j.val.2 : ℕ) = k.val.2 := by omega
    exact Subtype.ext (Prod.ext h₁ (Subtype.ext h))
  refine (hT.comp_injective inj).congr fun j ↦ ?_
  simp only [Function.comp_apply, primeWeight, primeTime, e, PNat.add_coe, Nat.cast_add]
  rw [mul_left_comm (Real.exp _), ← Real.exp_add]
  ring_nf

variable [Places K]

private lemma tendsto_scaled_compl (hf : BVTest f) (hh : BVTest h)
    {S : Set Nat.Primes} (hS : S ∈ cofinite) :
    Tendsto (fun t ↦ Real.exp (-t/2) * pSum K (firstPrimes S)ᶜ f
      (fun g x ↦ h g (x - t))) atTop (𝓝 0) := by
  obtain ⟨R, hR⟩ := hf.corr_eq_zero_outside hh
  let B := (l2Sq f + l2Sq h) / 2
  have hB : 0 ≤ B := div_nonneg (add_nonneg (l2Sq_nonneg _) (l2Sq_nonneg _)) (by norm_num)
  rw [← tsum_zero (α := ℝ) (β := ↥(firstPrimes S)ᶜ)]
  simp only [pSum, pCorr, ← tsum_mul_left, corr_shift_right]
  apply tendsto_tsum_of_dominated_convergence
    (((summable_scaled_compl hS).mul_left (Real.exp (R/2))).mul_right B)
  · intro j
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (primeTime j + R)] with t ht
    rw [hR, mul_zero, mul_zero]
    exact lt_of_lt_of_le (by linarith) (neg_le_abs _)
  · filter_upwards with t j
    have hj := primeWeight_pos j.val
    rw [← mul_assoc (Real.exp (R / 2)), ← Real.exp_add, ← mul_assoc]
    by_cases ht : R < |primeTime j - t|
    · rw [hR _ _ ht, mul_zero, norm_zero]
      positivity
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (mul_pos (Real.exp_pos _) hj)]
    gcongr
    · linarith [(abs_le.mp (not_lt.mp ht)).2]
    · exact hf.abs_corr_le hh _ _

lemma BVTest.tendsto_firstPrimes (hf : BVTest f) (hh : BVTest h)
    {S : Set Nat.Primes} (hS : S ∈ cofinite) :
    Tendsto (fun t ↦ Real.exp (-t/2) * pSum K (firstPrimes S) f
      (fun g x ↦ h g (x - t))) atTop (𝓝 (mass f (-1/2) * mass h (1/2))) := by
  have lim := (hf.tendsto_scaled_pSum hh).sub (tendsto_scaled_compl hf hh hS)
  rw [sub_zero] at lim
  refine lim.congr fun t ↦ ?_
  rw [pSum_univ, ← hf.pSum_add_compl (hh.shift_right t) (firstPrimes S), mul_add, add_sub_cancel_right]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
