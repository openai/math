module

public import OAI.NumberTheory.BSD.C14.Separate.Chain
public import OAI.NumberTheory.HeckeWeil.AR.CallLaw
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Gaussian estimates for the separator

We work at rate (ambient normalized length) one.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C14.Separate
open Real HeckeWeil.AR MeasureTheory ProbabilityTheory NNReal

variable {v : ℝ≥0}

private lemma strike_bound (z : ℝ) {t : ℝ} (ht : 0 < t) :
    strike (gaussianReal 0 v) z ≤ exp (v * t^2 / 2 - t*z) / t := by
  unfold strike
  have a := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := v)) t
  change (∫ x, exp (t * x) ∂gaussianReal 0 v) = exp (0*t + _) at a
  rw [zero_mul, zero_add] at a
  rw [exp_sub, ← a, ← integral_div, ← integral_div]
  apply integral_mono_of_nonneg (.of_forall fun _ => le_max_right ..)
  · exact ((integrable_exp_mul_gaussianReal _).div_const _).div_const _
  apply Filter.Eventually.of_forall
  intro x
  dsimp only [Pi.zero_apply]
  rw [← exp_sub, le_div_iff₀ ht]
  rcases max_choice (x-z) 0 with h | h
  · rw [h]; linarith [Real.add_one_le_exp (t*x - t*z)]
  · rw [h, zero_mul]; positivity

private lemma char_lower (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h : Integrable (fun x => x) μ) (t : ℝ) :
    1 - ‖charFun μ t‖ ≤ |t| * ∫ x, |x| ∂μ := by
  have h' : Integrable (fun x : ℝ => Complex.exp (t * x * Complex.I)) μ :=
    Integrable.of_bound (by fun_prop) 1 (.of_forall fun _ => by simp [Complex.norm_exp])
  calc
    _ ≤ ‖charFun μ t - 1‖ := by
      rw [norm_sub_rev, ← norm_one (α := ℂ)]
      exact norm_sub_norm_le ..
    _ ≤ _ := by
      rw [charFun_apply_real, show (1 : ℂ) = ∫ _, (1 : ℂ) ∂μ by simp,
        ← integral_sub h' (integrable_const _), ← integral_const_mul]
      apply norm_integral_le_of_norm_le (h.abs.const_mul _)
      apply Filter.Eventually.of_forall
      intro x
      rw [mul_comm _ Complex.I, ← Complex.ofReal_mul, ← abs_mul]
      exact Real.norm_exp_I_mul_ofReal_sub_one_le

variable {X : Type*} [WBT X]

/-- Centered Gaussian displacement, with total mass one. -/
def Gaussian (x y : X) : Prop :=
  displ x y = gaussianReal 0 (dist x y ^ 2).toNNReal

variable [LawTheory X] {x y : X}

/-- Fixed-factor comparison of absolute and root-mean-square displacement,
using the characteristic function at two over the RMS. -/
lemma Gaussian.lower (h : Gaussian x y) : 0.4 * dist x y ≤ d1 x y := by
  rcases eq_or_ne (dist x y) 0 with e | e
  · rw [e, mul_zero]; exact d1_nonneg ..
  have hv : 0 < dist x y := lt_of_le_of_ne dist_nonneg e.symm
  let t := 2 / dist x y
  have tp : 0 < t := by unfold t; positivity
  have hint := displ_int x y
  rw [h] at hint
  have lo := char_lower _ hint t
  rw [charFun_gaussianReal, Complex.norm_exp, abs_of_pos tp, ← h, displ_abs] at lo
  have tv : t * dist x y = 2 := div_mul_cancel₀ _ e
  have e₀ : ((t : ℂ) * (0 : ℝ) * Complex.I -
      (dist x y ^ 2).toNNReal * (t : ℂ)^2 / 2).re = -2 := by
    simp [sq, Complex.mul_re]
    rw [max_eq_left (by positivity)]
    unfold t; field_simp
  rw [e₀] at lo
  apply le_of_mul_le_mul_left _ tp
  have expb : exp (-2) ≤ 0.2 := by money
  linarith only [tv, lo, expb]

lemma Gaussian.edge (h : Gaussian x y) {r : ℝ} (hr : exp 1e50 ≤ r)
    {d : ℕ} (hd : 0 < d) (k : ℕ) (small : dist x y ≤ thin r d k) :
    call x y (ask r k / 2) ≤ maxCall r d k := by
  rw [← displ_call, h]
  have rp : 0 < r := by money only [hr]
  let t : ℝ := (r * d * (k+1 : ℝ)) ^ 5
  apply (strike_bound _ (t := t) (by unfold t; positivity)).trans
  rw [Real.coe_toNNReal _ (by positivity)]
  money (budget := 1000000) only [hr, hd, small]

lemma Gaussian.symm (h : Gaussian x y) : Gaussian y x := by
  unfold Gaussian
  rw [← displ_rev, h, gaussianReal_map_neg, neg_zero, dist_comm]

lemma Gaussian.center (h : Gaussian 0 x) : len x = 0 := by
  have := displ_mean 0 x
  rwa [h, integral_id_gaussianReal, len_zero, sub_zero, eq_comm] at this

lemma Gaussian.clip_len (h : Gaussian 0 x) : len (clip x (-1) 1) = 0 := by
  have center := h.center
  have c : call 0 x 1 = call x 0 1 := by
    rw [← displ_call, ← displ_call, h, h.symm, dist_comm]
  rw [call, call_left, gap_eq, gap_eq, inf_comm (shift _ _)] at c
  change len x - len (x ⊓ anchor 1) = len (anchor (-1) : X) - len (x ⊓ anchor (-1)) at c
  rw [len_clip _ (by norm_num)]
  linarith

lemma Gaussian.clip_d1 (h : Gaussian 0 x) (hv : dist 0 x ^ 2 ≤ 1/16) :
    d1 x (clip x (-1) 1) ≤ 0.001 := by
  have center := h.center
  have c : call 0 x 1 ≤ 0.0005 := by
    rw [← displ_call, h]
    apply (strike_bound _ (t := 16) (by norm_num)).trans
    rw [Real.coe_toNNReal _ (by positivity)]
    money only [hv]
  apply (d1_triangle x (x ⊓ anchor 1) _).trans
  rw [d1_comm x, d1_of_le inf_le_left, d1_of_le (show _ ≤ clip x (-1) 1 from le_sup_left), h.clip_len]
  change len x - len (x ⊓ anchor 1) ≤ 0.0005 at c
  linarith

lemma Gaussian.single_dil {Y : Type*} [WBTCone Y] [LawTheory Y] {z : Y}
    (h : Gaussian 0 z) {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1) :
    Gaussian 0 (dil c z) := by
  let t : unitInterval := ⟨c,hc,hc'⟩
  have he : displ 0 (dil c z) = (displ 0 z).map (fun a => c * a) :=
    (chord_zero_left z t) ▸ displ_chord 0 z t
  unfold Gaussian
  rw [he, h, gaussianReal_map_const_mul, mul_zero]
  congr 1
  ext
  rw [NNReal.coe_mul, Real.coe_toNNReal _ (by positivity),
    Real.coe_toNNReal _ (by positivity), dist_origin_left, dist_origin_left,
    size_dil hc, mul_pow]
  rfl

end OAI.NumberTheory.BSD.C14.Separate
