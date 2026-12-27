module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Weil
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Corr
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.FourierTransform
import OAI.NumberTheory.BirchSwinnertonDyer.Test
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# A first-difference bound on completion
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.SignedInterval

open Common Real MeasureTheory Filter
open Set hiding center
open scoped Matrix.Norms.Frobenius

private def z (y h : ℝ) : ℂ := Complex.exp (-↑(y*h) * Complex.I) - ↑(exp (-h/2))

private def k (y h : ℝ) := ‖z y h‖^2 / h

private lemma k_lower (y h : ℝ) (hp : 0 < h) (hh : h ≤ 1) :
    (1 - cos (|y| * h)) / h ≤ k y h := by
  have he : cos (|y| * h) = cos (y*h) := by rcases abs_cases y with e|e <;> simp [e.1]
  rw [he, k]
  gcongr
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [z, Complex.exp_re, Complex.exp_im]
  have ha : 0 ≤ 2 * exp (-h/2) - 1 := by linarith [add_one_le_exp (-h/2)]
  nlinarith [cos_le_one (y*h), sin_sq_add_cos_sq (y*h), sq_nonneg (1 - exp (-h/2))]

private lemma k_nonneg (y : ℝ) {h : ℝ} (hh : 0 < h) : 0 ≤ k y h := by unfold k; positivity

private def prim (a h : ℝ) := log h + (1 - sin (a*h)) / (a*h)
private def dprim (a h : ℝ) := (1 - cos (a*h)) / h - (1 - sin (a*h)) / (a*h^2)

private lemma deriv_prim {a h : ℝ} (ha : 0 < a) (hh : 0 < h) :
    HasDerivAt (prim a) (dprim a h) h := by
  have hd := (hasDerivAt_id' h).const_mul a
  exact ((hasDerivAt_log hh.ne').add
    ((hd.sin.const_sub 1).div hd (by dsimp; positivity))).congr_deriv (by
      dsimp [dprim]
      field_simp
      ring)

private lemma dirichlet {y : ℝ} (hy : 1 ≤ |y|) :
    log |y| - 2 ≤ ∫ h in Icc |y|⁻¹ 1, k y h := by
  have ha := zero_lt_one.trans_le hy
  have hb := inv_pos.mpr ha
  have hh := inv_le_one_of_one_le₀ hy
  have hi : ContinuousOn (dprim |y|) (Icc |y|⁻¹ 1) := by
    unfold dprim
    fun_prop (disch := exact fun h hm ↦ by have := hb.trans_le hm.1; positivity)
  have hk : ContinuousOn (k y) (Icc |y|⁻¹ 1) := by
    unfold k z
    fun_prop (disch := exact fun h hm ↦ by have := hb.trans_le hm.1; positivity)
  calc
    _ ≤ prim |y| 1 - prim |y| |y|⁻¹ := by
      rw [prim, prim, log_one, log_inv, mul_inv_cancel₀ ha.ne', mul_one, div_one]
      linarith [neg_one_le_sin 1, div_nonneg (sub_nonneg.mpr (sin_le_one |y|)) ha.le]
    _ = ∫ h in Icc |y|⁻¹ 1, dprim |y| h := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hh]
      refine (intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ (hi.intervalIntegrable_of_Icc hh)).symm
      rw [uIcc_of_le hh]
      exact fun _ hm ↦ deriv_prim ha (hb.trans_le hm.1)
    _ ≤ _ := by
      apply setIntegral_mono_on hi.integrableOn_Icc hk.integrableOn_Icc measurableSet_Icc
      intro h hm
      exact (sub_le_self _ (div_nonneg (sub_nonneg.mpr (sin_le_one _)) (by positivity))).trans
        (k_lower y h (hb.trans_le hm.1) hm.2)

private lemma scalar {T y : ℝ} (hT : 1 ≤ T) (hy : |y| ≤ T) :
    log (2+|y|) ≤ 4 + ∫ h in Icc T⁻¹ 1, k y h := by
  have hp := inv_pos.mpr (zero_lt_one.trans_le hT)
  have hk : ContinuousOn (k y) (Icc T⁻¹ 1) := by
    unfold k z
    fun_prop (disch := exact fun h hm ↦ by have := hp.trans_le hm.1; positivity)
  rcases le_total |y| 1 with h | h
  · have : 0 ≤ ∫ h in Icc T⁻¹ 1, k y h :=
      setIntegral_nonneg measurableSet_Icc (fun _ hm ↦ k_nonneg y (hp.trans_le hm.1))
    linarith [log_le_sub_one_of_pos (by positivity : 0 < 2 + |y|)]
  have hd : log |y| - 2 ≤ ∫ h in Icc T⁻¹ 1, k y h := by
    refine (dirichlet h).trans (setIntegral_mono_set hk.integrableOn_Icc
      (ae_restrict_of_forall_mem measurableSet_Icc (fun _ hm ↦ k_nonneg y (hp.trans_le hm.1)))
      (ae_of_all _ (Icc_subset_Icc ?_ le_rfl)))
    gcongr
  apply (log_le_log (by positivity) (by linarith : 2+|y| ≤ 3 * |y|)).trans
  rw [log_mul (by norm_num) (by positivity)]
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]

section

variable {G : Type}

@[expose] def diff (f : G → ℝ → ℝ) (h : ℝ) :=
  (fun g x ↦ f g (x+h)) - exp (-h/2) • f

lemma bv_diff {f : G → ℝ → ℝ} (hf : BVTest f) (h : ℝ) : BVTest (diff f h) :=
  (hf.comp_add h).sub (hf.smul _)

variable [Group G] [Finite G]

/-- A budget for completion, via weighted first differences. -/
structure Permit (f : G → ℝ → ℝ) (E : ℝ) : Prop where
  regular : BVTest f
  size : l2Sq f ≤ E
  grad : ∃ b : ℝ → ℝ, (∀ h : ℝ, 0 < h → h ≤ 1 → l2Sq (diff f h) / h ≤ b h) ∧
    ∀ u, 0 < u → u ≤ 1 → IntegrableOn b (Icc u 1) ∧ (∫ h in Icc u 1, b h) ≤ 4*E

variable (r : Irr G) {f : G → ℝ → ℝ}

private def spectral (r : Irr G) (f : G → ℝ → ℝ) (y : ℝ) := ‖fourier r f (center y)‖^2

private lemma spectral_diff (hf : BVTest f) (h y : ℝ) :
    spectral r f y * k y h = spectral r (diff f h) y / h := by
  have he : fourier r (diff f h) (center y) = z y h • fourier r f (center y) := by
    have hs := fourier_shift r f (-h) (center y)
    simp only [sub_neg_eq_add, Complex.ofReal_neg] at hs
    rw [diff, (hf.comp_add h).fourier_sub (hf.smul _), hs, fourier_smul, z, sub_smul,
      Complex.coe_smul, center, Complex.ofReal_mul]
    ring_nf
  rw [spectral, spectral, he, norm_smul, k]
  ring

private lemma energy (hf : BVTest f) (Y : Set ℝ) :
    (∫ y in Y, spectral r f y) ≤ 2*π * l2Sq f := by
  rw [hf.plancherel]
  calc
    _ ≤ ∫ y, spectral r f y :=
      setIntegral_le_integral (hf.integrable_fourier_norm_sq r)
        (ae_of_all _ fun _ ↦ sq_nonneg _)
    _ ≤ r.d * ∫ y, spectral r f y :=
      le_mul_of_one_le_left (integral_nonneg (fun _ ↦ sq_nonneg _)) (by exact_mod_cast r.d_pos)
    _ ≤ _ := by
      rw [← Finset.sum_div, mul_div_cancel₀ _ (by positivity)]
      exact Finset.single_le_sum (f := fun r : Irr G ↦ r.d * ∫ y, spectral r f y)
        (fun _ _ ↦ mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _))
        (Finset.mem_univ r)

private lemma log_cont (hf : BVTest f) :
    Continuous (fun y ↦ spectral r f y * log (2+|y|)) :=
  ((hf.continuous_fourier_center r).norm.pow 2).mul (by fun_prop (disch := intro; positivity))

private lemma log_estimate {T E : ℝ} (hT : 1 ≤ T) (p : Permit f E) :
    (∫ y in Icc (-T) T, spectral r f y * log (2+|y|)) ≤ (2*π)*(8*E) := by
  let Y := Icc (-T) T
  let H := Icc T⁻¹ 1
  have hp := inv_pos.mpr (zero_lt_one.trans_le hT)
  have hs : Continuous (spectral r f) := (p.regular.continuous_fourier_center r).norm.pow 2
  let B (y h : ℝ) := spectral r f y * k y h
  have iB : Integrable (Function.uncurry B) ((volume.restrict Y).prod (volume.restrict H)) := by
    rw [Measure.prod_restrict]
    apply ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    unfold Function.uncurry B k z
    fun_prop (disch := exact fun y hm ↦ by have := hp.trans_le hm.2.1; positivity)
  have ih : IntegrableOn (fun y ↦ ∫ h in H, B y h) Y := iB.integral_prod_left
  have i4 : IntegrableOn (fun y ↦ 4 * spectral r f y) Y :=
    (continuous_const.mul hs).integrableOn_Icc
  obtain ⟨b,hb,hg⟩ := p.grad
  obtain ⟨bi,bE⟩ := hg _ hp (inv_le_one_of_one_le₀ hT)
  calc
    _ ≤ ∫ y in Y, 4 * spectral r f y + ∫ h in H, B y h := by
      apply setIntegral_mono_on (log_cont r p.regular).integrableOn_Icc (i4.add ih)
        measurableSet_Icc
      intro y hy
      simp only [B, Pi.add_apply, integral_const_mul]
      rw [mul_comm 4, ← mul_add]
      exact mul_le_mul_of_nonneg_left (scalar hT (abs_le.mpr hy)) (sq_nonneg _)
    _ = 4 * (∫ y in Y, spectral r f y) + ∫ h in H, ∫ y in Y, B y h := by
      rw [integral_add i4 ih, integral_const_mul, integral_integral_swap iB]
    _ ≤ 4 * (2*π * l2Sq f) + ∫ h in H, 2*π * b h := by
      refine add_le_add (mul_le_mul_of_nonneg_left (energy r p.regular Y) (by positivity)) ?_
      apply setIntegral_mono_on iB.integral_prod_right (bi.const_mul _) measurableSet_Icc
      intro h hh
      simp only [Function.uncurry, B, spectral_diff r p.regular, integral_div]
      have hv := hp.trans_le hh.1
      apply (div_le_div_of_nonneg_right (energy r (bv_diff p.regular h) Y) hv.le).trans
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (hb h hv hh.2) (by positivity)
    _ ≤ 4 * (2*π * E) + 2*π*(4*E) := by
      rw [integral_const_mul]
      gcongr
      · exact p.size
    _ = _ := by ring

end

theorem yTerm_bound (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] :
    ∃ C : ℝ, 0 < C ∧ ∀ f E, Permit f E → yTerm K f ≤ C * E := by
  choose D hD hd using (fun r : Irr Gal(K/ℚ) ↦ norm_archLogDeriv r)
  refine ⟨∑ r, D r * 8, Finset.sum_pos (fun r _ ↦ mul_pos (hD r) (by norm_num))
      Finset.univ_nonempty,
    fun f E p ↦ ?_⟩
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  have hi := p.regular.integrable_yTerm r
  rw [div_le_iff₀ (by positivity)]
  apply le_of_tendsto (intervalIntegral_tendsto_integral hi tendsto_neg_atTop_atBot tendsto_id)
  filter_upwards [eventually_ge_atTop 1] with T hT
  simp only [id_eq]
  rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc]
  calc
    _ ≤ ∫ y in Icc (-T) T, D r * (spectral r f y * log (2+|y|)) := by
      apply integral_mono hi.integrableOn
        (continuous_const.mul (log_cont r p.regular)).integrableOn_Icc
      intro y
      simp only [Pi.mul_apply]
      rw [mul_left_comm (D r)]
      exact mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans (hd r y)) (sq_nonneg _)
    _ ≤ _ := by
      rw [integral_const_mul]
      exact (mul_le_mul_of_nonneg_left (log_estimate r hT p) (hD r).le).trans_eq (by ring)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.SignedInterval
