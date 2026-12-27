module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Strong
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Series
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
import Mathlib.Analysis.Normed.Group.Tannery

/-! Decoding conductor and root number from small-height decay, here via Jacobi theta. -/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.L.Decoding

open BSD.Common BSD.Modular
open UpperHalfPlane hiding I
open Function.Periodic (qParam)
open Filter
open scoped Topology Real

/-- At a cusp of width `w`, analytic Fourier germ with first two coordinates. -/
theorem germ {w : ℝ} {f : ℍ → ℂ} {a : ℕ → ℂ} (hw : 0 < w) (h : QSeries w f a) :
    ∃ φ : ℂ → ℂ, AnalyticAt ℂ φ 0 ∧ (∀ z : ℍ, f z = φ (qParam w z)) ∧
      φ 0 = a 0 ∧ HasDerivAt φ (a 1) 0 := by
  refine ⟨_, h.analytic hw, fun z ↦ ?_, ?_, ?_⟩
  · exact (eq_cuspFunction z hw.ne' (h.period hw.ne').periodic).symm
  · rw [← h.qcoef_eq hw, qcoef, qExpansion_coeff]
    simp
  · rw [← h.qcoef_eq hw, qcoef, qExpansion_coeff]
    simpa using (h.analytic hw).differentiableAt.hasDerivAt

open Complex (I)

/-- Vertical radius, height `t > 0`. -/
@[expose] def axis (t : ℝ) : ℍ := ofComplex (t * I)

theorem coe_axis {t : ℝ} (ht : 0 < t) : (axis t : ℂ) = t * I := by
  rw [axis, ofComplex_apply_of_im_pos (by simpa)]

theorem q_axis {t : ℝ} (ht : 0 < t) : qParam 1 (axis t) = Real.exp (-(2*π*t)) := by
  rw [coe_axis ht, Function.Periodic.qParam, Complex.ofReal_exp]
  congr 1
  push_cast
  linear_combination (2 * (π:ℂ) * t) * Complex.I_sq

variable (E : EC ℚ)

theorem axis_big : Tendsto (fun t ↦ (Real.exp (2*π*t) : ℂ) * E.form (axis t))
    atTop (𝓝 1) := by
  obtain ⟨φ, -, hφ, h0, h1⟩ := germ zero_lt_one E.qSeries_form
  simp only [EC.an_zero, EC.an_one, Int.cast_zero, Int.cast_one] at h0 h1
  let u (t : ℝ) : ℂ := Real.exp (-(2*π*t))
  have hu : Tendsto u atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun t ↦ ?_⟩
    · simpa only [u, id_eq, Function.comp_def, Complex.ofReal_zero] using
        (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
          (tendsto_id.const_mul_atTop (by positivity : (0:ℝ) < 2*π)))).ofReal
    · simp [u]
  refine (h1.tendsto_slope_zero.comp hu).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [hφ, q_axis ht, Function.comp_apply, zero_add, h0, sub_zero, smul_eq_mul]
  simp [u, Real.exp_neg]

/-- Leading decay at the other end (`t → ∞`, height `1/t`). -/
@[expose] def Sees (N : ℕ) (ε : ℤ) : Prop :=
  Tendsto (fun t ↦ (Real.exp (2*π*t/N) : ℂ) * E.form (axis (1/t)) / (t:ℂ)^2)
    atTop (𝓝 ((ε:ℂ)/N))

theorem axis_small : Sees E E.conductor E.rootNumber := by
  have hc : (0:ℝ) < E.conductor := by exact_mod_cast E.conductor_pos
  have h := ((axis_big E).comp (tendsto_id.atTop_div_const hc)).const_mul
    ((E.rootNumber:ℂ) / E.conductor)
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  have hz := coe_axis (show 0 < t / E.conductor from by positivity)
  have ht' : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hc' : (E.conductor:ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  rw [E.fricke (axis (t/E.conductor)), Function.comp_apply, id_eq, hz, ← mul_div_assoc]
  · push_cast
    rw [mul_pow _ I, Complex.I_sq]
    field_simp
  · rw [coe_axis (by positivity), hz]
    push_cast
    field_simp
    linear_combination Complex.I_sq

private theorem asymm {N N' : ℕ} {ε ε' : ℤ} (h : Sees E N ε) (h' : Sees E N' ε')
    (hN : 0 < N) (hn : N < N') : ε' = 0 := by
  have hn₁ : (0:ℝ) < N := by exact_mod_cast hN
  have hn₂ : (N:ℝ) < N' := by exact_mod_cast hn
  have hb : 0 < 2*π/N - 2*π/N' := by
    rw [sub_pos]
    exact div_lt_div_of_pos_left (by positivity) hn₁ hn₂
  have ha := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    (tendsto_id.const_mul_atTop hb))).ofReal.mul h
  rw [Complex.ofReal_zero, zero_mul] at ha
  have hn₃ : (N':ℂ) ≠ 0 := by exact_mod_cast (hn₁.trans hn₂).ne'
  suffices (ε':ℂ)/N' = 0 by
    simpa [div_eq_zero_iff, hn₃] using this
  refine tendsto_nhds_unique h' (ha.congr fun t ↦ ?_)
  simp only [Function.comp_apply, id_eq]
  rw [← mul_div_assoc, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
  congr 5
  ring

theorem decode {N : ℕ} {ε : ℤ} (h : Sees E N ε) (hN : 0 < N) (he : ε ≠ 0) :
    E.conductor = N ∧ E.rootNumber = ε := by
  rcases lt_trichotomy E.conductor N with lt | rfl | gt
  · exact False.elim (he (asymm E (axis_small E) h E.conductor_pos lt))
  · have hn : (E.conductor:ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    refine ⟨rfl, ?_⟩
    have hh := (div_left_inj' hn).mp (tendsto_nhds_unique (axis_small E) h)
    exact_mod_cast hh
  · have := asymm E h (axis_small E) hN gt
    rcases E.rootNumber_eq with hw | hw <;> omega

/-! ## Small-height theta asymptotics -/

variable {r : ℝ}

private def dropTerm (r t : ℝ) (n : ℤ) : ℂ :=
  jacobiTheta₂_term n (r/(t*I)) (-1/(t*I))

private theorem term_eq (r t : ℝ) (n : ℤ) :
    dropTerm r t n = Real.exp (-(π * (n^2 - 2*r*n) / t)) := by
  rw [dropTerm, jacobiTheta₂_term, Complex.ofReal_exp]
  congr 1
  push_cast
  field_simp
  ring

private theorem term_limit (hr : 0 ≤ r) (hr' : r ≤ 1/2) (a : ℤ → ℂ)
    (ha : Summable (fun n ↦ a n * dropTerm r 1 n)) :
    Tendsto (fun t ↦ ∑' n, a n * dropTerm r t n) (𝓝[>] 0)
      (𝓝 (a 0 + if r = 1/2 then a 1 else 0)) := by
  have pos (n : ℤ) (h : n ≠ 0) (h' : n ≠ 1 ∨ r ≠ 1/2) :
      0 < (n:ℝ)^2 - 2*r*n := by
    rcases lt_trichotomy n 1 with hn|rfl|hn
    · have : (n:ℝ) < 0 := by exact_mod_cast (show n < 0 by omega)
      nlinarith
    · have := h'.resolve_left (by simp)
      push_cast
      linarith [hr'.lt_of_ne this]
    · have : 1 < (n:ℝ) := by exact_mod_cast hn
      nlinarith
  have sign (n : ℤ) : if n = 0 ∨ n = 1 ∧ r = 1/2 then (n:ℝ)^2 - 2*r*n = 0
      else 0 < (n:ℝ)^2 - 2*r*n := by
    split
    · rename_i h
      rcases h with rfl | ⟨rfl,rfl⟩ <;> norm_num
    · exact pos n (by tauto) (by tauto)
  let g n := if n = 0 ∨ n = 1 ∧ r = 1/2 then a n else 0
  have sum : ∑' n, g n = a 0 + if r = 1/2 then a 1 else 0 := by
    rw [tsum_eq_sum (s := {0, 1})]
    · simp [g]
    · simp [g]
      intros
      tauto
  rw [← sum]
  refine tendsto_tsum_of_dominated_convergence ha.norm (fun n ↦ ?_) ?_
  · simp_rw [term_eq]
    have := sign n
    unfold g
    split_ifs at this ⊢
    · simp only [this, mul_zero, zero_div, neg_zero, Real.exp_zero, Complex.ofReal_one, mul_one]
      exact tendsto_const_nhds
    · simpa only [Function.comp_apply, div_eq_mul_inv, Complex.ofReal_zero, mul_zero] using
        ((Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
          (tendsto_inv_nhdsGT_zero.const_mul_atTop
            (mul_pos Real.pi_pos this)))).ofReal.const_mul (a n))
  · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ⟨ht, ht'⟩ n
    simp only [norm_mul, term_eq, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp]
    have hh : 0 ≤ (n:ℝ)^2 - 2*r*n := by
      have := sign n
      split at this <;> linarith
    gcongr

private theorem theta_shift (hr : 0 ≤ r) (hr' : r ≤ 1/2) :
    Tendsto (fun t : ℝ ↦ jacobiTheta₂ (r/(t*I)) (-1/(t*I)))
      (𝓝[>] 0) (𝓝 (1 + if r = 1/2 then 1 else 0)) := by
  have ha : Summable (fun n ↦ (1:ℂ) * dropTerm r 1 n) := by
    simp only [one_mul, dropTerm]
    exact (hasSum_jacobiTheta₂_term _ (by simp)).summable
  simpa only [one_mul, dropTerm, jacobiTheta₂] using term_limit hr hr' (fun _ ↦ 1) ha

private theorem scalar (r : ℝ) {t : ℝ} (ht : 0 < t) :
    (Real.sqrt t : ℂ) * Real.exp (π * r^2 / t) *
      (1 / (-I*(t*I)) ^ (1/2 : ℂ) * Complex.exp (-π * I * r^2 / (t*I))) = 1 := by
  have hrt : (-I*(t*I)) ^ (1/2 : ℂ) = Real.sqrt t := by
    rw [show -I*(t*I) = t by linear_combination -(t:ℂ) * Complex.I_sq]
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow ht.le]
    push_cast
    rfl
  have hh : Complex.exp (-π * I * r^2 / (t*I)) =
      (Real.exp (π * r^2 / t) : ℂ)⁻¹ := by
    rw [Complex.ofReal_exp, ← Complex.exp_neg]
    push_cast
    congr 1
    field_simp
  rw [hrt, hh]
  have ht' : (Real.sqrt t : ℂ) ≠ 0 := by norm_cast; positivity
  have hn : (Real.exp (π * r^2 / t) : ℂ) ≠ 0 := by norm_cast; positivity
  field_simp

private theorem theta_limit (hr : 0 ≤ r) (hr' : r ≤ 1/2) :
    Tendsto (fun t ↦ (Real.sqrt t : ℂ) * Real.exp (π * r^2 / t) * jacobiTheta₂ r (t*I))
      (𝓝[>] 0) (𝓝 (1 + if r = 1/2 then 1 else 0)) := by
  refine (theta_shift hr hr').congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  symm
  rw [jacobiTheta₂_functional_equation, ← mul_assoc, scalar _ ht, one_mul]

private theorem theta'_limit (hr : 0 ≤ r) (hr' : r < 1/2) :
    Tendsto (fun t ↦ (Real.sqrt t : ℂ) * Real.exp (π * r^2 / t) * t * jacobiTheta₂' r (t*I))
      (𝓝[>] 0) (𝓝 (-2 * π * r)) := by
  have ha : Summable (fun n ↦ 2*π*I*n * dropTerm r 1 n) :=
    (hasSum_jacobiTheta₂'_term _ (by simp)).summable
  have hb : Tendsto (fun t : ℝ ↦ jacobiTheta₂' (r/(t*I)) (-1/(t*I))) (𝓝[>] 0) (𝓝 0) := by
    have h := term_limit hr hr'.le (fun n ↦ 2*π*I*n) ha
    rw [_root_.ite_eq_right hr'.ne, Int.cast_zero, mul_zero, add_zero] at h
    exact h
  have h := (hb.sub ((theta_shift hr hr'.le).const_mul (2*π*I*r))).div_const I
  rw [_root_.ite_eq_right hr'.ne, add_zero, mul_one, show (0-2*π*I*r)/I = -2*π*r by field_simp; ring] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  symm
  change 0 < t at ht
  rw [jacobiTheta₂'_functional_equation]
  suffices ∀ a b c : ℂ, a*b = 1 → a*t*(b/(t*I)*c) = c/I from this _ _ _ (scalar _ ht)
  intro a b c hab
  have ht' : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  field_simp
  rw [hab, one_mul]

private theorem scale {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ ↦ c * (1/t)) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa only [id_eq, mul_zero] using (tendsto_id.const_div_atTop (1:ℝ)).const_mul c
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    exact mul_pos hc (by positivity)

/-- Product of two theta sums on the vertical radius. -/
@[expose] def product (r y : ℝ) : ℂ :=
  jacobiTheta₂' (1/4) ((2*y)*I) * jacobiTheta₂ r ((8*y)*I) / (-4*π)

/-- The theta products certify each conductor and root number. -/
theorem theta_decode {N : ℕ} (hn : (r = 1/2 ∧ N = 32) ∨ (r = 0 ∧ N = 64))
    (hf : ∀ y : ℝ, 0 < y → E.form (axis y) = product r y) :
    E.conductor = N ∧ E.rootNumber = 1 := by
  refine decode E ?_ (by rcases hn with ⟨-,rfl⟩|⟨-,rfl⟩ <;> norm_num) one_ne_zero
  have hr : 0 ≤ r ∧ r ≤ 1/2 := by rcases hn with ⟨rfl,-⟩|⟨rfl,-⟩ <;> norm_num
  have hp : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h := (((theta'_limit (r := 1/4) (by norm_num) (by norm_num)).comp
    (scale (c := 2) (by norm_num))).mul
    ((theta_limit hr.1 hr.2).comp (scale (c := 8) (by norm_num)))).div_const (-32*π)
  have last : (-2*π*(↑(1/4:ℝ):ℂ))*(1+if r = 1/2 then 1 else 0) / (-32*π) =
      (↑(1:ℤ):ℂ)/N := by
    rcases hn with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num <;> field_simp <;> ring
  rw [last] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [Function.comp_apply, Function.comp_apply, hf _ (by positivity), product]
  have sqr : Real.sqrt (2*(1/t)) * Real.sqrt (8*(1/t)) = 4/t := by
    rw [← Real.sqrt_mul (by positivity),
      show 2*(1/t)*(8*(1/t)) = (4/t)^2 by ring,
      Real.sqrt_sq (by positivity)]
  have expo : Real.exp (2*π*t/N) =
      Real.exp (π*(1/4)^2/(2*(1/t))) * Real.exp (π*r^2/(8*(1/t))) := by
    rw [← Real.exp_add]
    congr 1
    rcases hn with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> push_cast <;> field_simp <;> ring
  rw [expo, Complex.ofReal_mul]
  replace sqr := congrArg Complex.ofReal sqr
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat,
    Complex.ofReal_one] at sqr ⊢
  suffices ∀ a b c d x y : ℂ, a*b = 4/t →
      a*c*(2*(1/t))*x*(b*d*y)/(-32*π) = c*d*(x*y/(-4*π))/(t:ℂ)^2 from
    this _ _ _ _ _ _ sqr
  intro a b c d x y hab
  linear_combination (c*(2*(1/(t:ℂ)))*x*d*y/(-32*π)) * hab

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.L.Decoding
