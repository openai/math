module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Register
public import OAI.Analysis.VectorCalculus.Basic
public import OAI.Analysis.VectorCalculus.ScopedInstances
public import OAI.Analysis.HeatKernel.Gaussian
import OAI.Analysis.Calculus.JetBounds.Special
import OAI.Tactic.TinyLinarith.SmallLinearGoals
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Fixed limiting profile and readout

* Gaussian and dipole decay and jet estimates.
* Localization and normalization of the limiting scalar measurement.
* Reflected version for split packets.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.HeatKernel OAI.Analysis.NormEstimates
open OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

public noncomputable section

namespace VorticityPreparation.LocalizedVorticity

open _root_.MeasureTheory
open scoped FastNormed FastVector Real ContDiff ComplexConjugate

theorem Register.Good.profile_close {r : Register} {N} (h : r.Good N) (x : R3) :
    ‖r.profile x - template x‖ ≤ N ^ (-10 : ℝ) :=
  (h.jet_close x trivial).norm_le

/-! ## The unit Gaussian and its dipole -/

private theorem constant_le (d : ℕ) : (√(4 * π))⁻¹ ^ d ≤ 1 := by
  apply pow_le_one₀ (by positivity)
  apply inv_le_one_of_one_le₀
  rw [Real.one_le_sqrt]
  tiny_linarith only [Real.two_le_pi]

theorem axial_eq (x : R3) : axial x = (-1 / 2 : ℝ) • cross x (unitVec 0) := by
  ext i
  fin_cases i <;> simp [axial, cross, div_eq_mul_inv, mul_comm]

private noncomputable def axialLinear : R3 →L[ℝ] R3 :=
  ((-1 / 2 : ℝ) • (crossCLM ℝ).flip (unitVec 0)).copy axial (funext axial_eq)

private theorem axial_le (x : R3) : ‖axial x‖ ≤ ‖x‖ := by
  rw [axial_eq, norm_smul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans ?_
  simpa using norm_cross_le x (unitVec 0)

private theorem parabola (x : ℝ) : 4 * x ≤ x ^ 2 + 4 := by
  linarith only [sq_nonneg (x - 2)]

private theorem linear_le (x : ℝ) : x + 1 ≤ Real.exp (x ^ 2 / 8) * 2 := by
  tiny_linarith only [parabola x, Real.add_one_le_exp (x ^ 2 / 8)]

theorem gauss_one_le {d : ℕ} (x : V d) :
    gaussianKernel (1 : ℝ) x ≤ Real.exp (-‖x‖ ^ 2 / 4) := by
  rw [gaussianKernel_real, mul_one, mul_one]
  exact mul_le_of_le_one_left (Real.exp_pos _).le (constant_le d)

theorem jetAt_gauss_one {d : ℕ} (k : ℕ) (x : V d) :
    JetBoundAt k 1 1 (gaussianKernel (1 : ℝ)) x (Real.exp (1 - ‖x‖ ^ 2 / 8)) := by
  let c := (√(4 * π))⁻¹ ^ d
  have hc : ‖c‖ ≤ 1 := by
    unfold c
    rw [Real.norm_of_nonneg (by positivity)]
    exact constant_le _
  rw [show gaussianKernel (1 : ℝ) = fun y : V d => c • Real.exp ((-1 / 4 : ℝ) • ‖y‖ ^ 2) by
    funext y
    rw [gaussianKernel_real, mul_one, mul_one, smul_eq_mul,
      smul_eq_mul, div_mul_eq_mul_div, neg_one_mul]]
  have hf : ContDiffAt ℝ k (fun y : V d => ‖y‖ ^ 2) x := (contDiff_norm_sq ℝ).contDiffAt
  refine ((jetAt_exp (hf.const_smul (-1 / 4 : ℝ))).const_smul c).weaken ?_
  refine (mul_le_of_le_one_left (Real.exp_pos _).le hc).trans (Real.exp_le_exp.mpr ?_)
  have hj := jetSeminorm_norm_sq (x := x) (a := 0) (k := k) (σ := 1) zero_le_one
  simp only [sub_zero, one_mul] at hj
  rw [jetSeminorm_const_smul _ hf, show ‖(-1 / 4 : ℝ)‖ = 1 / 4 by norm_num, smul_eq_mul]
  tiny_linarith only [parabola ‖x‖, hj]

theorem contDiff_template : ContDiff ℝ ∞ template :=
  (ofRealVec ℂ).contDiff.comp ((contDiff_gaussianKernel (1 : ℝ)).smul axialLinear.contDiff)

theorem template_tail (x : R3) : ‖template x‖ ≤ 2 * Real.exp (-‖x‖ ^ 2 / 8) := by
  rw [template, norm_ofRealVec, norm_smul, Real.norm_of_nonneg (gaussianKernel_nonneg ..)]
  have hx := le_trans (axial_le x) (by tiny_linarith only [linear_le ‖x‖] :
    ‖x‖ ≤ Real.exp (‖x‖ ^ 2 / 8) * 2)
  refine (mul_le_mul (gauss_one_le x) hx (norm_nonneg _) (Real.exp_pos _).le).trans ?_
  rw [← mul_assoc, ← Real.exp_add, mul_comm]
  exact le_of_eq (by congr 2; tiny_linarith only)

theorem norm_template (x : R3) : ‖template x‖ ≤ 2 :=
  (template_tail x).trans <| mul_le_of_le_one_right (by norm_num)
    (Real.exp_le_one_iff.mpr (by tiny_linarith only [sq_nonneg ‖x‖]))

theorem jetAt_template (k : ℕ) (x : R3) : JetBoundAt k 1 1 template x 10 := by
  have ha : JetBoundAt k 1 1 axial x (‖x‖ + max 0 1) :=
    JetBoundAt.id.map_of_le_one axialLinear <|
      axialLinear.opNorm_le_bound zero_le_one fun y => by rw [one_mul]; exact axial_le y
  refine ((jetAt_gauss_one k x).smul ha).weaken ?_ |>.map_of_le_one (ofRealVec ℂ)
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by rw [norm_ofRealVec, one_mul])
  rw [max_eq_right zero_le_one]
  refine (mul_le_mul_of_nonneg_left (linear_le ‖x‖) (Real.exp_pos _).le).trans ?_
  rw [← mul_assoc, ← Real.exp_add, sub_add_cancel]
  tiny_linarith only [Real.exp_one_lt_three]

theorem template_one (x : R3) :
    template x 1 = (-x 2 / 2 * gaussianKernel (1 : ℝ) x : ℝ) := by
  rw [mul_comm]
  rfl

theorem template_one_neg {x : R3} (h : 0 < x 2) : (template x 1).re < 0 := by
  rw [template_one, Complex.ofReal_re, gaussianKernel_real]
  exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (neg_neg_of_pos h) (by norm_num))
    (by positivity)

/-! ## Normalization -/

theorem chiBump_nonneg (t : ℝ) : 0 ≤ chiBump t := expNegInvGlue.nonneg _

theorem chiBump_pos {t : ℝ} (h : |t| < 0.001) : 0 < chiBump t := by
  apply expNegInvGlue.pos_of_pos
  have := sq_lt_sq.mpr ((abs_of_pos (by norm_num : (0 : ℝ) < 0.001)).symm ▸ h)
  linarith

theorem chiBump_support {t : ℝ} (h : chiBump t ≠ 0) : |t| < 0.001 := by
  by_contra! h'
  apply h
  apply expNegInvGlue.zero_of_nonpos
  have : (0.001 : ℝ) ^ 2 ≤ t ^ 2 := sq_le_sq.mpr (by rwa [abs_of_pos (by norm_num)])
  linarith

theorem contDiff_chiBump : ContDiff ℝ ∞ chiBump :=
  expNegInvGlue.contDiff.comp (by fun_prop)

theorem contDiff_chiRaw : ContDiff ℝ ∞ chiRaw := by
  unfold chiRaw
  have := contDiff_chiBump
  fun_prop

theorem contDiff_chi : ContDiff ℝ ∞ chi :=
  contDiff_chiRaw.div_const _

theorem chiRaw_nonneg (x : R3) : 0 ≤ chiRaw x :=
  mul_nonneg (mul_nonneg (chiBump_nonneg _) (chiBump_nonneg _)) (chiBump_nonneg _)

theorem chiRaw_support {x} (h : chiRaw x ≠ 0) :
    |x 0 - 0.5| < 0.001 ∧ |x 1| < 0.001 ∧ |x 2 - 0.01| < 0.001 := by
  simp only [chiRaw, mul_ne_zero_iff] at h
  exact ⟨chiBump_support h.1.1, chiBump_support h.1.2, chiBump_support h.2⟩

theorem chi_support {x} (h : chi x ≠ 0) :
    |x 0 - 0.5| < 0.001 ∧ |x 1| < 0.001 ∧ |x 2 - 0.01| < 0.001 :=
  chiRaw_support (fun hx => h (by simp [chi, hx]))

theorem norm_lt_one_of_chiRaw {x} (h : chiRaw x ≠ 0) : ‖x‖ < 1 := by
  obtain ⟨hx, hy, hz⟩ := chiRaw_support h
  refine (norm_le_sum_coord x).trans_lt ?_
  simp only [Fin.sum_univ_three, Real.norm_eq_abs]
  have g {y a : ℝ} (hy : |y - a| < 0.001) : |y| < 0.001 + |a| :=
    (norm_le_norm_sub_add y a).trans_lt (add_lt_add_left hy _)
  exact (add_lt_add (add_lt_add (g hx) hy) (g hz)).trans (by norm_num)

theorem norm_lt_one_of_chi {x} (h : chi x ≠ 0) : ‖x‖ < 1 :=
  norm_lt_one_of_chiRaw (fun hx => h (by simp [chi, hx]))

theorem chiRaw_compact : HasCompactSupport chiRaw :=
  .of_support_subset_isCompact (isCompact_closedBall 0 1) fun _ h =>
    mem_closedBall_zero_iff.mpr (norm_lt_one_of_chiRaw h).le

theorem chi_compact : HasCompactSupport chi :=
  .of_support_subset_isCompact (isCompact_closedBall 0 1) fun _ h =>
    mem_closedBall_zero_iff.mpr (norm_lt_one_of_chi h).le

theorem chi_integrable : Integrable chi :=
  contDiff_chi.continuous.integrable_of_hasCompactSupport chi_compact

private theorem chiRaw_strict {f : R3 → ℝ} (h : Continuous f)
    (p : ∀ x, chiRaw x ≠ 0 → 0 < f x) : 0 < ∫ x, chiRaw x * f x := by
  let spot : R3 := !₂[0.5, 0, 0.01]
  have a := contDiff_chiRaw.continuous.mul h
  refine integral_pos_of_integrable_nonneg_nonzero (x := spot) a
    (a.integrable_of_hasCompactSupport chiRaw_compact.mul_right) ?_ ?_
  · intro x
    by_cases hx : chiRaw x = 0
    · simp [hx]
    exact mul_nonneg (chiRaw_nonneg _) (p _ hx).le
  · have hx : chiRaw spot ≠ 0 := (show 0 < chiRaw spot from mul_pos
      (mul_pos (chiBump_pos (by norm_num [spot])) (chiBump_pos (by norm_num [spot])))
      (chiBump_pos (by change |(0.01 : ℝ) - 0.01| < _; norm_num))).ne'
    exact mul_ne_zero hx (p _ hx).ne'

theorem chiNorm_neg : chiNorm < 0 := by
  have t := contDiff_template.continuous
  rw [← neg_pos, chiNorm, ← integral_neg]
  simp only [← mul_neg]
  refine chiRaw_strict (by fun_prop) fun x hx => neg_pos.mpr (template_one_neg ?_)
  linarith only [abs_lt.mp (chiRaw_support hx).2.2]

theorem chi_nonpos (x : R3) : chi x ≤ 0 :=
  div_nonpos_of_nonneg_of_nonpos (chiRaw_nonneg _) chiNorm_neg.le

theorem chi_strict {f : R3 → ℝ} (h : Continuous f)
    (p : ∀ x, chi x ≠ 0 → 0 < f x) : (∫ x, chi x * f x) < 0 := by
  simp only [chi, div_mul_eq_mul_div, integral_div]
  exact div_neg_of_pos_of_neg
    (chiRaw_strict h fun x hx => p x (div_ne_zero hx chiNorm_neg.ne)) chiNorm_neg

theorem readChi_template : readChi template = 1 := by
  have hf : (fun x => (chi x : ℂ) * template x 1) =
      fun x => ((chiRaw x * (template x 1).re / chiNorm : ℝ) : ℂ) := by
    funext x
    rw [chi, template_one, Complex.ofReal_re, ← Complex.ofReal_mul, div_mul_eq_mul_div]
  rw [readChi, hf, integral_complex_ofReal, integral_div]
  change (↑(chiNorm / chiNorm) : ℂ) = 1
  rw [div_self chiNorm_neg.ne, Complex.ofReal_one]

/-! ## The readout -/

theorem mul_chi_integrable {f : R3 → ℝ} (h : Continuous f) :
    Integrable (fun x => chi x * f x) :=
  (contDiff_chi.continuous.mul h).integrable_of_hasCompactSupport chi_compact.mul_right

variable {W X : R3 → C3}

theorem readChi_integrable (h : Continuous W) :
    Integrable (fun x => (chi x : ℂ) * W x 1) := by
  have := contDiff_chi.continuous
  refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
  exact (chi_compact.comp_left (g := Complex.ofReal) (by simp)).mul_right

theorem norm_readChi_le (W : VF) {A : ℝ} (h : ∀ x, chi x ≠ 0 → ‖W x‖ ≤ A) :
    ‖readChi W‖ ≤ (∫ x, |chi x|) * A := by
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le (chi_integrable.abs.mul_const A) (.of_forall fun x => ?_)
  by_cases hx : chi x = 0
  · simp [hx]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ((PiLp.norm_apply_le _ _).trans (h x hx)) (abs_nonneg _)

theorem readChi_add (h : Continuous W) (g : Continuous X) :
    readChi (W + X) = readChi W + readChi X := by
  unfold readChi
  simp only [Pi.add_apply, PiLp.add_apply, mul_add]
  exact integral_add (readChi_integrable h) (readChi_integrable g)

theorem readChi_sub (h : Continuous W) (g : Continuous X) :
    readChi (W - X) = readChi W - readChi X := by
  unfold readChi
  simp only [Pi.sub_apply, PiLp.sub_apply, mul_sub]
  exact integral_sub (readChi_integrable h) (readChi_integrable g)

theorem readChi_smul (c : ℂ) (W : VF) :
    readChi (c • W) = c * readChi W := by
  unfold readChi
  rw [← integral_const_mul]
  simp [mul_left_comm]

theorem readChi_conj (W : VF) :
    readChi (fun x => conjVec (W x)) = conj (readChi W) := by
  unfold readChi
  rw [← integral_conj]
  simp

theorem readChi_congr (h : ∀ x, chi x ≠ 0 → W x 1 = X x 1) :
    readChi W = readChi X := by
  unfold readChi
  refine integral_congr_ae (.of_forall fun x => ?_)
  by_cases hx : chi x = 0
  · simp [hx]
  · simp only [h x hx]

theorem ten_le_readCost : 10 ≤ readCost := by
  unfold readCost
  tiny_linarith only [show 0 ≤ ∫ x, |chi x| from integral_nonneg fun _ => abs_nonneg _]

theorem chi_fee : (∫ x, |chi x|) ≤ readCost := by
  have h := ten_le_readCost
  unfold readCost at *
  tiny_linarith only [h]

theorem readChi_re (h : Continuous X) :
    (readChi X).re = ∫ x, chi x * (X x 1).re := by
  have := integral_re (readChi_integrable h)
  change (∫ x, ((chi x : ℂ) * _).re) = _ at this
  simpa [readChi] using this.symm

theorem readChi_compare (hX : Continuous X) {a b : ℝ}
    (h : ∀ x, chi x ≠ 0 → b * (X x 1).re ≤ a * (template x 1).re) :
    a ≤ b * (readChi X).re := by
  have t := contDiff_template.continuous
  conv_lhs => rw [← mul_one a, ← Complex.one_re, ← readChi_template]
  rw [readChi_re t, readChi_re hX, ← integral_const_mul, ← integral_const_mul]
  refine integral_mono ((mul_chi_integrable (by fun_prop)).const_mul _)
    ((mul_chi_integrable (by fun_prop)).const_mul _) fun x => ?_
  by_cases hx : chi x = 0
  · simp [hx]
  rw [mul_left_comm a, mul_left_comm b]
  exact mul_le_mul_of_nonpos_left (h _ hx) (chi_nonpos _)

/-! ## Reflected reading -/

namespace Dock

@[simp] theorem flipX_zero (x : R3) : flipX x 0 = -x 0 := rfl

@[simp] theorem flipX_one (x : R3) : flipX x 1 = x 1 := rfl

@[simp] theorem flipX_two (x : R3) : flipX x 2 = x 2 := rfl

@[simp] theorem flipX_flipX (x : R3) : flipX (flipX x) = x := by
  ext i
  fin_cases i
  · exact neg_neg _
  · rfl
  · rfl

@[simp] theorem norm_flipX (x : R3) : ‖flipX x‖ = ‖x‖ := by
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]

@[expose] noncomputable def flipEquiv : R3 ≃ₗᵢ[ℝ] R3 where
  toFun := flipX
  invFun := flipX
  left_inv := flipX_flipX
  right_inv := flipX_flipX
  norm_map' := norm_flipX
  map_add' x y := by
    ext i
    fin_cases i
    · exact neg_add _ _
    · rfl
    · rfl
  map_smul' r x := by
    ext i
    fin_cases i
    · exact (smul_neg r (x 0)).symm
    · rfl
    · rfl

theorem continuous_flipX : Continuous flipX := flipEquiv.continuous

theorem norm_tap_le (d : Dock) {A : ℝ} (h : ∀ x, ‖x‖ < 1 → ‖W x‖ ≤ A) :
    ‖d.tap W‖ ≤ (∫ x, |chi x|) * A := by
  apply norm_readChi_le
  intro x hx
  split
  · exact h _ ((norm_flipX x).trans_lt (norm_lt_one_of_chi hx))
  · exact h _ (norm_lt_one_of_chi hx)

theorem tap_add (d : Dock) (h : Continuous W) (g : Continuous X) :
    d.tap (W + X) = d.tap W + d.tap X := by
  unfold tap
  split
  · exact readChi_add (h.comp continuous_flipX) (g.comp continuous_flipX)
  · exact readChi_add h g

theorem tap_smul (d : Dock) (c : ℂ) (W : R3 → C3) :
    d.tap (c • W) = c * d.tap W := by
  unfold tap
  split
  · exact readChi_smul c (W ∘ flipX)
  · exact readChi_smul c W

theorem tap_conj (d : Dock) (W : R3 → C3) :
    d.tap (fun x => conjVec (W x)) = conj (d.tap W) := by
  unfold tap
  split
  · exact readChi_conj (W ∘ flipX)
  · exact readChi_conj W

theorem template_flipX (x : R3) : template (flipX x) = template x := by
  simp [template, axial, gaussianKernel_real]

end Dock
end VorticityPreparation.LocalizedVorticity

end

end OAI.MathematicalPhysics.NavierStokes
