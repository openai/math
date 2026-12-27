module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Spectral
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Formula
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.PrimeCorr
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Corr
import OAI.NumberTheory.BirchSwinnertonDyer.Bounds
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LawAPI


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1

open Common MeasureTheory
open scoped ComplexConjugate Matrix Matrix.Norms.Frobenius Real

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {f h : Gal(K/ℚ) → ℝ → ℝ}

variable (K) in
def yTerm (f : Gal(K/ℚ) → ℝ → ℝ) : ℝ :=
  ∑ r : Irr Gal(K/ℚ),
    (∫ y, ‖fourier r f (center y)‖ ^ 2 * (archLogDeriv r (center y)).re) / (2 * π)

/-! ## Spectral algebra -/

section

variable {G : Type} [Group G] [Finite G] (r : Irr G)
    (f h : G → ℝ → ℝ)

lemma weilH_shift (c : ℝ) (s : ℂ) :
    weilH r (fun g x ↦ f g (x - c)) (fun g x ↦ h g (x - c)) s = weilH r f h s := by
  rw [weilH, weilH, fourier_shift, fourier_shift, Matrix.conjTranspose_smul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← starRingEnd_apply,
    ← Complex.exp_conj, ← Complex.exp_add]
  simp only [map_mul, map_sub, map_one, starRingEnd_self_apply, map_div₀,
    map_ofNat, Complex.conj_ofReal]
  rw [show (s - 1 / 2) * (c : ℂ) + (1 - s - 1 / 2) * c = 0 by ring, Complex.exp_zero, one_smul]

lemma weilH_star (s : ℂ) : weilH (star r) f h (conj s) = conj (weilH r f h s) := by
  rw [weilH, weilH, ← fourier_pair_star, map_sub, map_one]

variable {f h}

/-- Trivial-type endpoint. -/
lemma weilH_one (f : G → ℝ → ℝ) (a : ℝ) :
    weilH 1 f f (a : ℂ) = mass f (a - 1/2) * (mass f (1 - a - 1/2) : ℂ) := by
  rw [weilH, fourier_one_eq_mass, Complex.conj_ofReal,
    show 1 - (a : ℂ) = ↑(1 - a : ℝ) by simp, fourier_one_eq_mass,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul, one_mul,
    Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one]
  simp

namespace BVTest

lemma differentiable_weilH (hf : BVTest f) (hh : BVTest h) (r : Irr G) :
    Differentiable ℂ (weilH r f h) :=
  weilH_differentiable_of _ _ _ (hf.differentiable_fourier _) (hh.differentiable_fourier _)

lemma weilH_bound (hf : BVTest f) (hh : BVTest h) (r : Irr G) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, z.re ∈ Set.Icc (-1) 2 →
      ‖weilH r f h z‖ ≤ C / (1 + |z.im|)^2 :=
  weilH_bound_of _ _ _ (hf.fourier_strip_bound ..) (hh.fourier_strip_bound ..)

end BVTest

end

variable (K) in
lemma weil_shift (f : Gal(K/ℚ) → ℝ → ℝ) (c : ℝ) :
    weil K (fun g x ↦ f g (x - c)) = weil K f := by
  simp only [weil, weilSum, weilH_shift]

lemma weilSum_star (r : Irr Gal(K/ℚ)) (f h : Gal(K/ℚ) → ℝ → ℝ) :
    weilSum (star r) f h = conj (weilSum r f h) := by
  rw [weilSum, weilSum, Complex.conj_tsum, ← Complex.conjAe.toEquiv.tsum_eq]
  exact tsum_congr fun s ↦ by simp [weilH_star, signedOrder_star]

variable (K) in
lemma sum_weilSum_swap (f h : Gal(K/ℚ) → ℝ → ℝ) :
    (∑ r, weilSum r f h) = ∑ r, weilSum r h f := by
  rw [← Equiv.sum_comp (star_involutive.toPerm _)]
  exact Finset.sum_congr rfl fun r _ ↦ (weilSum_star r ..).trans (weilSum_conj r ..).symm

namespace BVTest

lemma hasSum_weilSum (hf : BVTest f) (hh : BVTest h) (r : Irr Gal(K/ℚ)) :
    HasSum (fun s ↦ (signedOrder r s : ℂ) * weilH r f h s) (weilSum r f h) :=
  (signedOrder_mul_summable r (hf.weilH_bound hh r)).hasSum

lemma weilSum_add_left {k : Gal(K/ℚ) → ℝ → ℝ}
    (hf : BVTest f) (hh : BVTest h) (hk : BVTest k) (r : Irr Gal(K/ℚ)) :
    weilSum r (f+h) k = weilSum r f k + weilSum r h k := by
  refine HasSum.tsum_eq (HasSum.congr_fun ((hf.hasSum_weilSum hk r).add
    (hh.hasSum_weilSum hk r)) (fun s ↦ ?_))
  rw [weilH, hf.fourier_add hh, add_mul, Matrix.trace_add, mul_add]
  rfl

lemma weilSum_add_right {k : Gal(K/ℚ) → ℝ → ℝ}
    (hf : BVTest f) (hh : BVTest h) (hk : BVTest k) (r : Irr Gal(K/ℚ)) :
    weilSum r f (h+k) = weilSum r f h + weilSum r f k := by
  rw [weilSum_conj, hh.weilSum_add_left hk hf, map_add,
    ← weilSum_conj, ← weilSum_conj]

lemma weil_add (hf : BVTest f) (hh : BVTest h) :
    (weil K (f+h) : ℂ) = weil K f + weil K h + ∑ r, weilSum r f h := by
  simp only [ofReal_weil, hf.weilSum_add_left hh (hf.add hh),
    hf.weilSum_add_right hf hh, hh.weilSum_add_right hf hh, Finset.sum_add_distrib]
  rw [sum_weilSum_swap K f h]
  ring

/-! ## Archimedean integral -/

lemma integrable_arch (hf : BVTest f) (hh : BVTest h) (r : Irr Gal(K/ℚ)) :
    Integrable (fun y ↦ weilH r f h (center y) * archLogDeriv r (center y)) :=
  integrable_archLogDeriv r (hf.differentiable_weilH hh r) (hf.weilH_bound hh r)

lemma integrable_yTerm (hf : BVTest f) (r : Irr Gal(K/ℚ)) :
    Integrable (fun y ↦ ‖fourier r f (center y)‖ ^ 2 * (archLogDeriv r (center y)).re) := by
  apply (hf.integrable_arch hf r).re.congr
  refine ae_of_all _ fun y ↦ ?_
  simp only [RCLike.re_to_complex, weilH_center, Complex.re_ofReal_mul]

lemma re_integral_arch (hf : BVTest f) (r : Irr Gal(K/ℚ)) :
    (∫ y, weilH r f f (center y) * archLogDeriv r (center y)).re =
      ∫ y, ‖fourier r f (center y)‖ ^ 2 * (archLogDeriv r (center y)).re := by
  refine (integral_re (hf.integrable_arch hf r)).symm.trans ?_
  simp only [RCLike.re_to_complex, weilH_center, Complex.re_ofReal_mul]

/-! ## Prime term evaluation -/

variable [Places K]

private lemma primeTerm_center (r : Irr Gal(K/ℚ)) (j : PrimeIndex) (y : ℝ) :
    primeTerm r j (center y) =
      primeWeight j * (frobLaw K j.1 j.2).expect r.char *
        Complex.exp (-Complex.I * y * primeTime j) := by
  rw [primeWeight, Complex.ofReal_mul, Complex.ofReal_exp, primeTerm]
  change _ * Complex.exp (-center y * (primeTime j)) * _ = _
  rw [show -center y * (primeTime j) =
    ↑(-primeTime j / 2 : ℝ) + -Complex.I * y * primeTime j by unfold center; push_cast; ring,
    Complex.exp_add]
  ring

lemma ofReal_pCorr (hf : BVTest f) (j : PrimeIndex) :
    (pCorr K j f f : ℂ) = ∑ r,
      (∫ y, weilH r f f (center y) * primeTerm r j (center y)) / (2 * π) := by
  rw [pCorr, Complex.ofReal_mul, hf.corr_formula_diag (isCentral_frobLaw _ _ _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← mul_div_assoc, ← mul_assoc, ← integral_const_mul]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; rw [weilH_center, primeTerm_center]; ring)

lemma pCorr_formula (hf : BVTest f) (j : PrimeIndex) :
    pCorr K j f f = ∑ r,
      (∫ y, weilH r f f (center y) * primeTerm r j (center y)).re / π / 2 := by
  rw [← Complex.ofReal_re (pCorr ..), hf.ofReal_pCorr, Complex.re_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [div_div, ← Complex.div_ofReal_re]
  simp [mul_comm (2 : ℂ)]

theorem weil_eq (hf : BVTest f) :
    weil K f = mass f (1/2) * mass f (-1/2) + yTerm K f - pTerm K f := by
  classical
  suffices pTerm K f = mass f (1/2) * mass f (-1/2) + yTerm K f - weil K f by rw [this]; ring
  have h := hasSum_sum fun r (_ : r ∈ Finset.univ) ↦
    (signedOrder_formula r (hf.differentiable_weilH hf r)
      (weilH_reflect r f f) (hf.weilH_bound hf r)).div_const 2
  refine (hf.hasSum_pTerm.unique (h.congr_fun (hf.pCorr_formula))).trans ?_
  simp only [sub_div, add_div, Finset.sum_sub_distrib, Finset.sum_add_distrib, yTerm]
  congr 1
  · congr 1
    · rw [← Finset.sum_div]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hz := weilH_one f 0
      have ho := weilH_one f 1
      norm_num at hz ho
      rw [hz, ho]
      norm_num
      ring
    · simp only [hf.re_integral_arch, div_div, mul_comm π]
  · rw [← Finset.sum_div, weil, Complex.re_sum]
    rfl

end BVTest

/-! ## Lower estimates -/

lemma BVTest.yTerm_mono (hf : BVTest f) (hh : BVTest h) {a b : ℝ}
    (hpt : ∀ (r : Irr Gal(K/ℚ)) (y : ℝ),
      ‖fourier r f (center y)‖ ^ 2 * (a * r.d - (archLogDeriv r (center y)).re) ≤
        b * r.d * ‖fourier r h (center y)‖ ^ 2) :
    a * l2Sq f - b * l2Sq h ≤ yTerm K f := by
  rw [hf.plancherel, hh.plancherel, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum (fun r _ ↦ ?_)
  have hi := (hf.integrable_fourier_norm_sq r).const_mul (a * r.d)
  have hj := (hh.integrable_fourier_norm_sq r).const_mul (b * r.d)
  rw [← mul_div_assoc, ← mul_div_assoc b, ← sub_div, ← mul_assoc a, ← mul_assoc b,
    ← integral_const_mul, ← integral_const_mul, ← integral_sub hi hj]
  exact div_le_div_of_nonneg_right
    (integral_mono (hi.sub hj) (hf.integrable_yTerm r) (by
      intro y
      dsimp only
      linarith [hpt r y])) (by positivity)

/-- If spectral density of `f` is small against `h` in a low-frequency window. -/
theorem yTerm_lower_low {a : ℝ} (ha : 0 ≤ a) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
      (f h : Gal(K/ℚ) → ℝ → ℝ), BVTest f → BVTest h →
      ∀ b : ℝ, 0 ≤ b →
      (∀ (r : Irr Gal(K/ℚ)) (y : ℝ), |y| ≤ R →
        ‖fourier r f (center y)‖ ^ 2 ≤ b * ‖fourier r h (center y)‖ ^ 2) →
      a * l2Sq f - C * b * l2Sq h ≤ yTerm K f := by
  obtain ⟨C,hC,h⟩ := archLogDeriv_lower
  refine ⟨a+C, Real.exp (2*(a+C)), by positivity, by positivity, ?_⟩
  intro K _ _ _ f g hf hg b hb hbnd
  apply hf.yTerm_mono hg
  intro r y
  have hd : 0 ≤ (r.d : ℝ) := Nat.cast_nonneg _
  have hy : 0 ≤ Real.log (2 + |y|) := Real.log_nonneg (by linarith [abs_nonneg y])
  rcases le_total |y| (Real.exp (2*(a+C))) with hy' | hy'
  · rw [mul_comm _ (_ - _)]
    have hy'' : a * r.d - (archLogDeriv r (center y)).re ≤ (a+C) * r.d := by
      linarith [h K r y, mul_nonneg hd hy]
    refine (mul_le_mul hy'' (hbnd r y hy') (sq_nonneg _) (by positivity)).trans_eq ?_
    ring
  · have hy'' : 2*(a+C) ≤ Real.log (2 + |y|) :=
      (Real.le_log_iff_exp_le (by positivity)).mpr (by linarith)
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
      (by linarith [h K r y, mul_le_mul_of_nonneg_left hy'' hd])) (by positivity)

theorem yTerm_lower :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
      (f : Gal(K/ℚ) → ℝ → ℝ), BVTest f → -C * l2Sq f ≤ yTerm K f := by
  obtain ⟨C,_,hC,_,h⟩ := yTerm_lower_low (le_refl 0)
  refine ⟨C,hC,?_⟩
  intro K _ _ _ f hf
  simpa using h K f f hf hf 1 zero_le_one (by simp)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
