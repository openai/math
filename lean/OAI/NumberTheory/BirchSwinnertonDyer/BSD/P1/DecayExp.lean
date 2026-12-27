module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.DecayBasic
public import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Complex.OperatorNorm


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1

open scoped ContDiff
open MeasureTheory Set

variable {J E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a : ℝ}

namespace HasDecay

private lemma exp_and_norm (a : ℝ) :
    HasDecay (-|a|) (fun _ : J => fun x => Real.exp (a * x)) ∧
    ∀ k, decayNorm (-|a|) k (fun _ : J => fun x => Real.exp (a * x)) ≤
      (1 + |a|) ^ k := by
  refine hasDecay_and_norm_le _ (fun k => by positivity)
    (fun _ => by fun_prop) ?_
  intro k l hl j x
  rw [iteratedDeriv_exp_const_mul, Real.norm_eq_abs, abs_mul, abs_pow,
    abs_of_pos (Real.exp_pos _), mul_left_comm, ← Real.exp_add]
  refine (mul_le_of_le_one_right (pow_nonneg (abs_nonneg _) _) (Real.exp_le_one_iff.mpr ?_)).trans ?_
  · rw [neg_mul, add_comm, ← sub_eq_add_neg, sub_nonpos, ← abs_mul]
    exact le_abs_self _
  · exact (pow_le_pow_left₀ (abs_nonneg _) (le_add_of_nonneg_left zero_le_one) _).trans
      (pow_le_pow_right₀ (le_add_of_nonneg_right (abs_nonneg _)) hl)

lemma exp (a : ℝ) :
    HasDecay (-|a|) (fun _ : J => fun x => Real.exp (a * x)) :=
  (exp_and_norm a).1

lemma norm_exp (a : ℝ) (k : ℕ) :
    decayNorm (-|a|) k (fun _ : J => fun x => Real.exp (a * x)) ≤
      (1 + |a|) ^ k :=
  (exp_and_norm a).2 k

end HasDecay

/-- A fixed positive smooth decaying profile, at rate `a` when `a ≥ 0`. -/
def sech (a x : ℝ) : ℝ := (Real.cosh (a * x))⁻¹

lemma sech_pos (a x : ℝ) : 0 < sech a x := inv_pos.mpr (Real.cosh_pos _)

lemma exp_mul_sech_le (a x : ℝ) : Real.exp (a * |x|) * sech a x ≤ 2 := by
  rw [sech, ← div_eq_mul_inv, div_le_iff₀ (Real.cosh_pos _), ← Real.cosh_abs, Real.cosh_eq]
  have h : a * |x| ≤ |a * x| := by rw [abs_mul]; gcongr; exact le_abs_self _
  linarith [Real.exp_le_exp.mpr h, Real.exp_pos (-|a * x|)]

lemma exp_le_sech (ha : 0 ≤ a) (x : ℝ) : Real.exp (-a * |x|) ≤ sech a x := by
  rw [sech, neg_mul, Real.exp_neg, inv_le_inv₀ (Real.exp_pos _) (Real.cosh_pos _),
    ← Real.cosh_abs, abs_mul, abs_of_nonneg ha, Real.cosh_eq]
  have h := Real.exp_le_exp.mpr (neg_le_self (mul_nonneg ha (abs_nonneg x)))
  linarith

private lemma tanh_deriv (a x : ℝ) :
    HasDerivAt (fun y => Real.tanh (a * y)) (a * (1 - Real.tanh (a * x) ^ 2)) x := by
  have h := (hasDerivAt_id' x).const_mul a
  have hx := (Real.cosh_pos (a * x)).ne'
  simp_rw [Real.tanh_eq_sinh_div_cosh]
  convert! h.sinh.div h.cosh hx using 1
  field_simp

private lemma sech_deriv (a x : ℝ) :
    HasDerivAt (sech a) (sech a x * (-a * Real.tanh (a * x))) x := by
  have h := (hasDerivAt_id' x).const_mul a
  have hx := (Real.cosh_pos (a * x)).ne'
  unfold sech
  rw [Real.tanh_eq_sinh_div_cosh]
  convert! h.cosh.inv hx using 1
  field_simp

private lemma sech_iterated (a : ℝ) (k : ℕ) :
    ∃ p : ℝ → ℝ, ContDiff ℝ ∞ p ∧
      iteratedDeriv k (sech a) = fun x => sech a x * p (Real.tanh (a * x)) := by
  induction k with
  | zero => exact ⟨fun _ => 1, contDiff_const, by simp⟩
  | succ k ih =>
    obtain ⟨p, hp, he⟩ := ih
    obtain ⟨hd, hd'⟩ := contDiff_infty_iff_deriv.mp hp
    refine ⟨fun y => -a * y * p y + deriv p y * (a * (1 - y ^ 2)), by fun_prop, ?_⟩
    rw [iteratedDeriv_succ, he]
    ext x
    have h := (sech_deriv a x).mul ((hd _).hasDerivAt.comp x (tanh_deriv a x))
    refine h.deriv.trans ?_
    dsimp
    ring

lemma hasDecay_sech (a : ℝ) : HasDecay a (fun _ : J => sech a) := by
  constructor
  · intro j
    exact (contDiff_const.mul contDiff_id).cosh.inv fun x => (Real.cosh_pos _).ne'
  intro k
  obtain ⟨p, hp, he⟩ := sech_iterated a k
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hp.continuous.continuousOn
  refine ⟨2 * C, fun j x => ?_⟩
  rw [he, norm_mul, Real.norm_of_nonneg (sech_pos _ _).le, ← mul_assoc]
  exact mul_le_mul (exp_mul_sech_le a x)
    (hC _ (abs_le.mp (Real.abs_tanh_lt_one _).le)) (norm_nonneg _) (by norm_num)

private lemma exp_abs_left (a : ℝ) :
    EqOn (fun x => Real.exp (-a * |x|)) (fun x => Real.exp (a * x)) (Iic 0) :=
  fun _ hx => by simp [abs_of_nonpos (mem_Iic.mp hx)]

private lemma exp_abs_right (a : ℝ) :
    EqOn (fun x => Real.exp (-a * |x|)) (fun x => Real.exp (-a * x)) (Ioi 0) :=
  fun _ hx => by simp [abs_of_pos (mem_Ioi.mp hx)]

lemma integrable_exp_neg_abs (ha : 0 < a) : Integrable (fun x => Real.exp (-a * |x|)) := by
  have hl := (integrableOn_exp_mul_Iic ha 0).congr_fun (exp_abs_left a).symm measurableSet_Iic
  have hr := (integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) 0).congr_fun
    (exp_abs_right a).symm measurableSet_Ioi
  simpa using hl.union hr

lemma integral_exp_neg_abs (ha : 0 < a) : ∫ x, Real.exp (-a * |x|) = 2 / a := by
  rw [← integral_add_compl (s := Iic 0) measurableSet_Iic (integrable_exp_neg_abs ha),
    compl_Iic, setIntegral_congr_fun measurableSet_Iic (exp_abs_left a),
    setIntegral_congr_fun measurableSet_Ioi (exp_abs_right a),
    integral_exp_mul_Iic ha, integral_exp_mul_Ioi (neg_neg_of_pos ha)]
  simp
  ring

namespace HasDecay
variable {f : J → ℝ → E}

lemma integrable (hf : HasDecay a f) (ha : 0 < a) (j : J) : Integrable (f j) :=
  ((integrable_exp_neg_abs ha).const_mul (decayNorm a 0 f)).mono'
    (hf.smooth j).continuous.aestronglyMeasurable (.of_forall (hf.apply_le j))

lemma integral_norm_le (hf : HasDecay a f) (ha : 0 < a) (j : J) :
    (∫ x, ‖f j x‖) ≤ decayNorm a 0 f * (2 / a) := by
  rw [← integral_exp_neg_abs ha, ← integral_const_mul]
  exact integral_mono (hf.integrable ha j).norm ((integrable_exp_neg_abs ha).const_mul _)
    (hf.apply_le j)

lemma ofReal {f : J → ℝ → ℝ} (hf : HasDecay a f) :
    HasDecay a (fun j x => (f j x : ℂ)) :=
  hf.clm Complex.ofRealCLM

lemma norm_ofReal {f : J → ℝ → ℝ} (hf : HasDecay a f) (k : ℕ) :
    decayNorm a k (fun j x => (f j x : ℂ)) ≤ decayNorm a k f := by
  simpa using hf.norm_clm Complex.ofRealCLM k

lemma re {f : J → ℝ → ℂ} (hf : HasDecay a f) :
    HasDecay a (fun j x => (f j x).re) :=
  hf.clm Complex.reCLM

lemma norm_re {f : J → ℝ → ℂ} (hf : HasDecay a f) (k : ℕ) :
    decayNorm a k (fun j x => (f j x).re) ≤ decayNorm a k f := by
  simpa using hf.norm_clm Complex.reCLM k

private lemma dilate_and_norm (hf : HasDecay a f) (c : ℝ) :
    HasDecay (a * |c|) (fun j x => f j (c * x)) ∧
    ∀ k, decayNorm (a * |c|) k (fun j x => f j (c * x)) ≤
      (1 + |c|) ^ k * decayNorm a k f := by
  refine hasDecay_and_norm_le _ (fun k => mul_nonneg (by positivity) (decayNorm_nonneg ..))
    (fun j => (hf.smooth j).comp (contDiff_const.mul contDiff_id)) ?_
  intro k l hl j x
  rw [iteratedDeriv_comp_const_smul ((hf.smooth j).of_le
    (WithTop.coe_le_coe.mpr le_top)), _root_.norm_smul, Real.norm_eq_abs, abs_pow,
    mul_assoc a, ← abs_mul, mul_left_comm]
  refine mul_le_mul ?_ (hf.le_norm hl j _) (by positivity) (by positivity)
  exact (pow_le_pow_left₀ (abs_nonneg _) (le_add_of_nonneg_left zero_le_one) _).trans
    (pow_le_pow_right₀ (le_add_of_nonneg_right (abs_nonneg _)) hl)

lemma dilate (hf : HasDecay a f) (c : ℝ) :
    HasDecay (a * |c|) (fun j x => f j (c * x)) :=
  (dilate_and_norm hf c).1

lemma norm_dilate (hf : HasDecay a f) (c : ℝ) (k : ℕ) :
    decayNorm (a * |c|) k (fun j x => f j (c * x)) ≤
      (1 + |c|) ^ k * decayNorm a k f :=
  (dilate_and_norm hf c).2 k

end HasDecay
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
