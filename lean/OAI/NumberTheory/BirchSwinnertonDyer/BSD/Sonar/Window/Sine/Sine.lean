module
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Continuous
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Inversion
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Group.Integral


set_option autoImplicit false

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Window.Sine

open Real MeasureTheory Filter Set
open scoped ContDiff Topology

@[expose] def hood (t : ℝ) := smoothTransition (2 - 4 * t^2)

/-- Sine kernel with the smooth time cutoff. -/
@[expose] def kernel (H t : ℝ) : ℝ :=
  2 * H * sinc (H*t) * hood t

theorem continuous_kernel (H : ℝ) : Continuous (kernel H) := by
  unfold kernel hood
  fun_prop

theorem kernel_neg (H t : ℝ) : kernel H (-t) = kernel H t := by
  simp [kernel, hood]

@[expose] def total (H : ℝ) : ℝ := ∫ t in (-1:ℝ)..1, kernel H t

@[expose] def multiplier (H : ℝ) (z : ℂ) : ℂ :=
  ∫ t in (-1:ℝ)..1, kernel H t * Complex.exp (z*t)

@[expose] def gap (H : ℝ) (z : ℂ) : ℝ := |(|z.im|) - H|

private theorem smooth : ContDiff ℝ ∞ hood := by unfold hood; fun_prop

private theorem one : hood 0 = 1 := smoothTransition.one_of_one_le (by norm_num)

private theorem bounded (t) : ‖hood t‖ ≤ 1 := by
  rw [norm_of_nonneg (show 0 ≤ hood t from smoothTransition.nonneg _)]
  exact smoothTransition.le_one _

private theorem off {t : ℝ} (h : 1 ≤ |t|) : hood t = 0 :=
  smoothTransition.zero_of_nonpos (by nlinarith [sq_abs t])

/-! ## The multiplier -/

open P1

private def φ (t : ℝ) : ℂ := hood t

private theorem φsm : ContDiff ℝ ∞ φ := Complex.ofRealCLM.contDiff.comp smooth

private theorem small {t} (h : φ t ≠ 0) : |t| < 1 := by
  by_contra! k
  exact h (by simp [φ, off k])

private theorem φc : HasCompactSupport φ :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (fun _ h => Ioo_subset_Icc_self (abs_lt.mp (small h)))

/-- Transform of the smooth cutoff (translate frequency complexly). -/
private def twist (z : ℂ) (v : ℝ) : ℂ :=
  laplace φ (z + Complex.I*v)

private theorem interval (z : ℂ) (v : ℝ) :
    twist z v =
    ∫ t in (-1:ℝ)..1, Complex.exp ((z + Complex.I*v)*t) * φ t := by
  rw [intervalIntegral.integral_of_le (by norm_num)]
  symm
  refine setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht =>
    mul_eq_zero_of_right _ (by_contra fun k => ht ?_))
  exact Ioo_subset_Ioc_self (abs_lt.mp (small k))

private theorem sinc_integral (H t : ℝ) :
    (∫ v in -H..H, Complex.exp ((t*v : ℝ) * Complex.I)) =
      (2 : ℂ) * H * sinc (H*t) := by
  by_cases h : t = 0
  · subst t; simp; ring
  rw [intervalIntegral.integral_comp_mul_left
      (fun x : ℝ => Complex.exp (x * Complex.I)) h, mul_neg,
    integral_exp_mul_I_eq_sinc, mul_comm H t, Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_mul]
  have : (t : ℂ) ≠ 0 := by exact_mod_cast h
  field_simp

/-- The convolution. -/
private theorem band {H : ℝ} (h : 0 ≤ H) (z : ℂ) :
    (∫ v in Ioc (-H) H, twist z v) = multiplier H z := by
  simp_rw [interval, intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
  rw [integral_integral_swap, multiplier, intervalIntegral.integral_of_le (by norm_num)]
  · refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
    simp_rw [show ∀ v : ℝ, (z + Complex.I*v)*t = z*t + (t*v:ℝ)*Complex.I by
      intro v; push_cast; ring, Complex.exp_add]
    rw [integral_mul_const, integral_const_mul, ← intervalIntegral.integral_of_le (by linarith),
      sinc_integral]
    unfold kernel φ
    push_cast
    ring
  · rw [Measure.prod_restrict]
    refine IntegrableOn.mono_set ?_ (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    refine ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
      (Continuous.continuousOn ?_)
    have := φsm.continuous
    fun_prop

private theorem twist_cont (z : ℂ) : Continuous (twist z) := by
  unfold twist
  have hc : Continuous (laplace φ) := continuous_iff_continuousAt.mpr (fun w => by
    exact (analyticAt_laplace (.of_forall (fun _ =>
      (Continuous.mul (by fun_prop) φsm.continuous).integrable_of_hasCompactSupport
        φc.mul_left))).continuousAt)
  fun_prop

private theorem twist_rapid (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : ℂ) (v : ℝ),
      (1 + |z.im + v|)^n * ‖twist z v‖ ≤ C * exp |z.re| := by
  let f := fun _ : Unit => φ
  have h (a : ℝ) : HasDecay a f := .of_compact (finite_range _) (fun _ => φsm) (fun _ => φc)
  have := decayNorm_nonneg (1 : ℝ) n f
  refine ⟨2 * 3 ^ n * decayNorm 1 n f, by positivity, fun z v => ?_⟩
  let w : ℂ := z + Complex.I*v
  have hre : |w.re| ≤ |z.re| := by simp [w]
  have him : |z.im + v| ≤ ‖w‖ := by simpa [w] using Complex.abs_im_le_norm w
  have k : decayNorm (1 + |z.re|) n f ≤ exp |z.re| * decayNorm 1 n f := by
    refine (h 1).norm_weight (by positivity) (fun _ t ht => ?_) n
    rw [add_sub_cancel_left]
    exact exp_le_exp.mpr (mul_le_of_le_one_right (abs_nonneg _) (small ht).le)
  refine le_trans ?_ (((h (1 + |z.re|)).laplace_rapid (by linarith) hre n ()).trans ?_)
  · change _ ≤ _ * ‖twist z v‖
    gcongr; linarith
  · rw [add_sub_cancel_right, div_one, mul_assoc (2 * _), mul_comm (decayNorm 1 n f)]
    exact mul_le_mul_of_nonneg_left k (by positivity)

private theorem moment (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ,
      Integrable (fun v => (1 + |z.im + v|)^n * ‖twist z v‖) ∧
      (∫ v, (1 + |z.im + v|)^n * ‖twist z v‖) ≤ C * exp |z.re| := by
  let p := fun v : ℝ => (1 + ‖v‖)^(-(2:ℝ))
  have hp : Integrable p := integrable_one_add_norm (by simp)
  have hp' : 0 ≤ ∫ v, p v := integral_nonneg (fun v => by unfold p; positivity)
  obtain ⟨C, hC, k⟩ := twist_rapid (n+2)
  refine ⟨C * ∫ v, p v, by positivity, fun z => ?_⟩
  have h := (hp.comp_add_left z.im).const_mul (C * exp |z.re|)
  have j (v : ℝ) : ‖(1 + |z.im + v|)^n * ‖twist z v‖‖ ≤ C * exp |z.re| * p (z.im+v) := by
    rw [norm_of_nonneg (by positivity)]
    unfold p
    rw [Real.rpow_neg (by positivity), Real.rpow_ofNat, Real.norm_eq_abs, ← div_eq_mul_inv]
    rw [le_div_iff₀ (by positivity), mul_right_comm, ← pow_add]
    exact k z v
  have := twist_cont z
  refine ⟨h.mono' (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall j),
    le_trans (le_abs_self _) ?_⟩
  rw [mul_right_comm, ← integral_add_left_eq_self p z.im, ← integral_const_mul]
  exact norm_integral_le_of_norm_le h (.of_forall j)

private theorem twist_int (z : ℂ) : Integrable (twist z) := by
  obtain ⟨_, _, k⟩ := moment 0
  exact (k z).1.mono' (twist_cont z).aestronglyMeasurable (.of_forall (by intro v; simp))

private theorem exact_mass (z : ℂ) : (∫ v, twist z v) = (2 : ℂ) * π := by
  let f := fun t : ℝ => Complex.exp (z*t) * φ t
  have hc : Continuous f := Continuous.mul (by fun_prop) φsm.continuous
  have hb : Integrable f := hc.integrable_of_hasCompactSupport φc.mul_left
  have k (v : ℝ) : laplace f (Complex.I * v) = twist z v := by
    simp only [twist, laplace, f, add_mul, Complex.exp_add]
    simp_rw [mul_left_comm (Complex.exp (Complex.I*v * _)), mul_assoc]
  have d := laplace_inversion hb (by simp only [k]; exact twist_int z) (hc.continuousAt (x := 0))
  rw [div_eq_iff (by exact_mod_cast (mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) pi_pos.ne'))] at d
  have f0 : f 0 = 1 := by simp [f, φ, one]
  simpa [k, f0] using d

private theorem sharp (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H : ℝ, 0 ≤ H → ∀ z : ℂ,
      (1 + gap H z)^n *
        ‖multiplier H z - if |z.im| ≤ H then (2 : ℂ)*π else 0‖ ≤ C * exp |z.re| := by
  obtain ⟨C, hC, k⟩ := moment n
  refine ⟨C, hC, fun H hH z => ?_⟩
  have hgp : 0 ≤ gap H z := abs_nonneg _
  have aux (s : Set ℝ) (hs : MeasurableSet s) (d : ∀ v ∈ s, gap H z ≤ |z.im + v|) :
      (1 + gap H z)^n * ‖∫ v in s, twist z v‖ ≤ C * exp |z.re| := by
    obtain ⟨i, j⟩ := k z
    refine le_trans (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _)
      (by positivity)) ?_
    rw [← integral_const_mul]
    refine (setIntegral_mono_on ((twist_int z).norm.const_mul _).integrableOn i.integrableOn hs
      (fun v hv => by gcongr; exact d v hv)).trans ?_
    exact (setIntegral_le_integral i (.of_forall (by intro v; dsimp only [Pi.zero_apply]; positivity))).trans j
  have d (v : ℝ) : |(|z.im|) - (|v|)| ≤ |z.im + v| := by
    simpa using abs_abs_sub_abs_le_abs_sub z.im (-v)
  rw [← band hH]
  split_ifs with hz
  · rw [← exact_mass z, ← integral_add_compl measurableSet_Ioc (twist_int z)
        (s := Ioc (-H) H), sub_add_cancel_left, norm_neg]
    refine aux _ measurableSet_Ioc.compl (fun v hv => ?_)
    have : H ≤ |v| := le_of_not_gt fun e => hv (Ioo_subset_Ioc_self (abs_lt.mp e))
    apply abs_le.mpr
    obtain ⟨l, u⟩ := abs_le.mp (d v)
    constructor <;> linarith
  · rw [sub_zero]
    refine aux _ measurableSet_Ioc (fun v hv => ?_)
    have : |v| ≤ H := abs_le.mpr ⟨hv.1.le, hv.2⟩
    apply abs_le.mpr
    obtain ⟨l, u⟩ := abs_le.mp (d v)
    constructor <;> linarith

private theorem constant (n : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ H : ℝ, 0 ≤ H → (1+H)^n * ‖total H - 2 * π‖ ≤ D := by
  obtain ⟨D, d, k⟩ := sharp n
  refine ⟨D, d, fun H hH => ?_⟩
  rw [← Complex.norm_real]
  simpa [multiplier, total, intervalIntegral.integral_ofReal, gap, hH, abs_of_nonneg hH] using k H hH 0

theorem total_eventual :
    ∀ᶠ H in atTop, 1 ≤ total H := by
  obtain ⟨D, d, k⟩ := constant 1
  filter_upwards [eventually_ge_atTop D] with H hH
  specialize k H (d.trans hH)
  have e : ‖total H - 2 * π‖ ≤ 1 := by
    apply le_of_mul_le_mul_left _ (show 0 < (1+H)^1 by rw [pow_one]; linarith)
    exact k.trans (by ring_nf; linarith)
  linarith [(abs_le.mp e).1, two_le_pi]

theorem discrepancy (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H : ℝ, 0 ≤ H → ∀ z : ℂ,
      ‖multiplier H z - if |z.im| ≤ H then (total H : ℂ) else 0‖ ≤
        C * exp |z.re| / (1 + gap H z)^n := by
  obtain ⟨C, hC, k⟩ := sharp n
  obtain ⟨D, hD, j⟩ := constant n
  refine ⟨C+D, by positivity, fun H hH z => ?_⟩
  have : 0 ≤ gap H z := abs_nonneg _
  specialize k H hH z
  specialize j H hH
  rw [add_mul, le_div_iff₀' (by positivity)]
  split_ifs at k ⊢ with hz
  · refine le_trans (mul_le_mul_of_nonneg_left
      (norm_sub_le_norm_sub_add_norm_sub _ (2 * (π : ℂ)) _) (by positivity)) ?_
    rw [mul_add]
    refine add_le_add k (le_trans ?_ (le_mul_of_one_le_right hD
      (one_le_exp_iff.mpr (abs_nonneg _))))
    rw [← Complex.norm_real, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat,
      norm_sub_rev] at j
    refine le_trans ?_ j
    gcongr
    exact abs_le.mpr (by constructor <;> linarith [abs_nonneg z.im])
  · exact le_add_of_le_of_nonneg k (by positivity)

/-! ## Jump estimate in time -/

private theorem far :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H u : ℝ, 0 < H → 0 < u → u ≤ 1 →
      H * ‖∫ t in u..1, kernel H t‖ ≤ C / u := by
  have dh := smooth.continuous_deriv (by simp)
  obtain ⟨B, b⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (dh.continuousOn (s := Icc 0 1))
  let C := |B|+1
  have hC : 1 ≤ C := by unfold C; linarith [abs_nonneg B]
  refine ⟨4*C, by positivity, fun H u hH hu hu1 => ?_⟩
  have p (t) (ht : t ∈ uIcc u 1) : 0 < t := by
    rw [uIcc_of_le hu1] at ht; exact hu.trans_le ht.1
  let f := fun t => hood t / t
  let f' := fun t => (deriv hood t * t - hood t) / t^2
  have df (t) (ht : t ∈ uIcc u 1) : HasDerivAt f (f' t) t := by
    have d := ((smooth.differentiable (by simp) t).hasDerivAt.div (hasDerivAt_id' t)
      (p t ht).ne')
    simpa only [mul_one] using! d
  let g := fun t => -2 * cos (H*t)
  let g' := fun t => 2 * H * sin (H*t)
  have dg (t) (_ : t ∈ uIcc u 1) : HasDerivAt g (g' t) t := by
    dsimp only [g, g']
    rw [show _ * sin _ = -2 * (-sin (H*t) * H) by ring]
    exact ((hasDerivAt_const_mul H).cos.const_mul _)
  have dn (t) (ht : t ∈ uIcc u 1) :
      HasDerivAt (fun x => -(2*C)/x) (2*C / t^2) t := by
    simpa [div_eq_mul_inv] using! (hasDerivAt_inv (p t ht).ne').const_mul (-(2*C))
  have i : IntervalIntegrable (fun t => 2*C / t^2) volume u 1 :=
    (continuousOn_const.div (by fun_prop)
      (fun t ht => pow_ne_zero _ (p t ht).ne')).intervalIntegrable
  have bg (t) : ‖g t‖ ≤ 2 := by
    unfold g
    rw [norm_mul, norm_neg, norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    exact mul_le_of_le_one_right (by norm_num) (abs_cos_le_one _)
  have e : ‖∫ t in u..1, f' t * g t‖ ≤ 2*C / u := by
    refine (intervalIntegral.norm_integral_le_of_norm_le hu1 ?_ i).trans ?_
    · refine .of_forall (fun t ht => ?_)
      have hp := hu.trans ht.1
      have hb : ‖deriv hood t * t - hood t‖ ≤ C := by
        refine (norm_sub_le ..).trans (add_le_add ?_ (bounded t))
        rw [norm_mul, norm_of_nonneg hp.le]
        exact (mul_le_of_le_one_right (norm_nonneg _) ht.2).trans
          ((b t ⟨hp.le, ht.2⟩).trans (le_abs_self _))
      dsimp only [f']
      rw [norm_mul, norm_div, norm_of_nonneg (sq_nonneg _), div_mul_eq_mul_div, mul_comm 2]
      gcongr; exact bg _
    · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt dn i]
      simp [neg_div]; linarith
  have zf : f 1 = 0 := by simp [f, off]
  nth_rw 1 [← norm_of_nonneg hH.le]
  rw [← norm_mul, ← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_congr (g := fun t => f t * g' t) (by
      intro t ht
      have := p t ht
      dsimp only [kernel, f, g']
      rw [sinc_of_ne_zero (by positivity)]
      field_simp),
    intervalIntegral.integral_mul_deriv_eq_deriv_mul df dg, zf, zero_mul, zero_sub]
  · refine (norm_sub_le ..).trans ?_
    rw [show 4 * C / u = 2 * C / u + 2 * C / u by ring, norm_neg, norm_mul]
    refine add_le_add ?_ e
    unfold f
    rw [norm_div, norm_of_nonneg hu.le, div_mul_eq_mul_div, mul_comm 2]
    gcongr
    · exact (bounded _).trans hC
    · exact bg _
  · have := smooth.continuous
    exact (ContinuousOn.div (by fun_prop) (by fun_prop)
      (fun t ht => pow_ne_zero _ (p t ht).ne')).intervalIntegrable
  · exact (show Continuous g' by unfold g'; fun_prop).intervalIntegrable _ _

theorem tail :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H u : ℝ, 1 ≤ H → 0 ≤ u → u ≤ 1 →
      ‖∫ t in u..1, kernel H t‖ ≤ C / (1+H*u) := by
  obtain ⟨C,hC,k⟩ := far
  refine ⟨2*(2+C), by positivity, fun H u hH hu hu1 => ?_⟩
  have hp : 0 < H := by positivity
  rcases le_total (H*u) 1 with h|h
  · have hz := (inv_le_one₀ hp).mpr hH
    have hz' : u ≤ H⁻¹ := by rw [← one_div, le_div_iff₀' hp]; exact h
    rw [← intervalIntegral.integral_add_adjacent_intervals
      ((continuous_kernel H).intervalIntegrable u H⁻¹)
      ((continuous_kernel H).intervalIntegrable _ 1)]
    refine le_trans (norm_add_le ..) (le_trans (b := 2 + C) (add_le_add ?_ ?_) ?_)
    · refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 2*H) (fun t _ => ?_)).trans ?_
      · rw [kernel, norm_mul, norm_mul _ (sinc _), norm_of_nonneg (by positivity)]
        exact (mul_le_of_le_one_right (by positivity) (bounded _)).trans
          (mul_le_of_le_one_right (by positivity) (abs_sinc_le_one _))
      · rw [abs_of_nonneg (sub_nonneg.mpr hz'), mul_assoc, mul_sub, mul_inv_cancel₀ hp.ne']
        have : 0 ≤ H*u := by positivity
        linarith
    · apply le_of_mul_le_mul_left _ hp
      simpa only [div_inv_eq_mul, mul_comm C] using k H H⁻¹ hp (by positivity) hz
    · rw [le_div_iff₀' (by positivity)]
      gcongr; linarith
  · have pu := pos_of_mul_pos_right (zero_lt_one.trans_le h) hp.le
    refine le_trans (b := C / (H*u)) ?_ ?_
    · rw [mul_comm, ← div_div, le_div_iff₀' hp]
      exact k H u hp pu hu1
    · rw [show C / (H*u) = 2 * C / (2 * (H*u)) by field_simp]
      gcongr <;> linarith

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Window.Sine
