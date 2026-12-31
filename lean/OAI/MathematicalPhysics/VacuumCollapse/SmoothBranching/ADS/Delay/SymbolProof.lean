module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Delay.Symbol
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Delay.Inc
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral

/-!
# Integrability of the optical pair symbol

For the plane integral cutoff we control singularities by inverse square roots
of linear forms; integrating these just uses a bounded shift along any direction
of nontrivial variation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Delay.SymbolProof

set_option autoImplicit false

noncomputable section
open scoped RealArith

open MeasureTheory Real Set Filter
open scoped ComplexConjugate

open scoped FastInstances FastInstances.Normed

/-! ### Averaging a shift -/

section
variable {E : Type} [MeasurableSpace E]

def Bill (μ : Measure E) (f : E → ℝ) (b : ℝ) : Prop :=
  Integrable f μ ∧ ∫ x, f x ∂μ ≤ b

variable {μ : Measure E} {f g : E → ℝ} {b c : ℝ}

lemma Bill.add (hf : Bill μ f b) (hg : Bill μ g c) :
    Bill μ (fun x => f x + g x) (b+c) :=
  ⟨hf.1.add hg.1, (integral_add hf.1 hg.1).trans_le (add_le_add hf.2 hg.2)⟩

lemma Bill.mul (hf : Bill μ f b) (hc : 0 ≤ c) :
    Bill μ (fun x => c * f x) (c*b) :=
  ⟨hf.1.const_mul _, (integral_const_mul _ _).trans_le (mul_le_mul_of_nonneg_left hf.2 hc)⟩

lemma Bill.dom (hg : Bill μ g b) (hf : AEStronglyMeasurable f μ)
    (h : ∀ᵐ x ∂μ, |f x| ≤ g x) : Bill μ f b := by
  have hi := hg.1.mono' hf h
  exact ⟨hi, (integral_mono_ae hi hg.1 (h.mono fun _ => le_of_abs_le)).trans hg.2⟩

end

lemma bill_shift {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {f g : E → ℝ} {C : ℝ} (hf : Measurable f) (hn : ∀ x, 0 ≤ f x) (e : E)
    (h : ∀ x, Bill ν (fun t => f (x + t • e)) (g x))
    (hg : Bill μ g C) : Bill μ f C := by
  have hm : AEStronglyMeasurable (fun p : E × ℝ => f (p.1 + p.2 • e)) (μ.prod ν) :=
    (hf.comp (by fun_prop)).aestronglyMeasurable
  have hi : Bill μ (fun x => ∫ t, f (x + t • e) ∂ν) C := by
    refine hg.dom hm.integral_prod_right' (.of_forall fun x => ?_)
    rw [abs_of_nonneg (integral_nonneg fun _ => hn _)]
    exact (h x).2
  have hp : Integrable (fun p : E × ℝ => f (p.1 + p.2 • e)) (μ.prod ν) := by
    refine (integrable_prod_iff hm).mpr ⟨.of_forall fun x => (h x).1, ?_⟩
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hn _)] using hi.1
  constructor
  · obtain ⟨t, ht⟩ := hp.prod_left_ae.exists
    simpa only [sub_add_cancel] using ht.comp_sub_right (t • e)
  · have hb := hi.2
    rw [integral_integral_swap hp] at hb
    simpa only [integral_add_right_eq_self, integral_const, probReal_univ, one_smul] using hb

lemma bill_singular :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : ℝ,
      Bill (volume.restrict (Ioc 0 1)) (fun t => (√|t - a|)⁻¹) C := by
  let v := (Ioc (0 : ℝ) 1).indicator (fun t => (√t)⁻¹)
  have hv : Integrable v := by
    apply (integrable_indicator_iff measurableSet_Ioc).mpr
    have hr : IntervalIntegrable (fun t : ℝ => t ^ (-(1/2) : ℝ)) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    apply hr.1.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    simp only [Real.sqrt_eq_rpow, Real.rpow_neg ht.1.le]
  have vn (t) : 0 ≤ v t := indicator_nonneg (fun _ _ => by positivity) _
  let u := fun t => v t + v (-t)
  have hu : Integrable u := hv.add hv.comp_neg
  have un (t) : 0 ≤ u t := add_nonneg (vn _) (vn _)
  have cover (t : ℝ) : (√|t|)⁻¹ ≤ u t + 1 := by
    obtain rfl|ht := eq_or_ne t 0
    · simpa using add_nonneg (un 0) zero_le_one
    rcases le_total |t| 1 with h|h
    · have eq : v |t| = _ := indicator_of_mem (show |t| ∈ Ioc 0 1 from ⟨abs_pos.mpr ht, h⟩)
          (fun s => (√s)⁻¹)
      refine eq.ge.trans ((show v |t| ≤ u t from ?_).trans (le_add_of_nonneg_right zero_le_one))
      rcases abs_choice t with e|e <;> rw [e]
      · exact le_add_of_nonneg_right (vn _)
      · exact le_add_of_nonneg_left (vn _)
    · exact (inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr h)).trans (le_add_of_nonneg_left (un _))
  refine ⟨(∫ t, u t) + 1, ?_, fun a => ?_⟩
  · exact add_nonneg (integral_nonneg (μ := volume) un) zero_le_one
  · have b : Bill (volume.restrict (Ioc 0 1)) (fun t => u (t-a)) (∫ t, u t) := by
      have h := hu.comp_sub_right a
      exact ⟨h.integrableOn, (setIntegral_le_integral h (.of_forall fun _ => un _)).trans_eq
        (integral_sub_right_eq_self _ _)⟩
    have c : Bill (volume.restrict (Ioc (0 : ℝ) 1)) (fun _ => 1) 1 :=
      ⟨integrable_const _, by simp⟩
    exact (b.add c).dom (by fun_prop) (.of_forall fun t => by
      rw [abs_of_nonneg (by positivity)]
      exact cover _)

lemma shift_singular (x y : ℂ) {r t : ℝ} (hr : 0 < r) (hy : r ≤ ‖y‖)
    (ht : 0 ≤ t) (hne : t ≠ ‖x‖ / ‖y‖) :
    √r / √‖x + t • y‖ ≤ (√|t - ‖x‖ / ‖y‖|)⁻¹ := by
  have hp := hr.trans_le hy
  have h : |t - ‖x‖ / ‖y‖| * r ≤ ‖x + t • y‖ :=
    (mul_le_mul_of_nonneg_left hy (abs_nonneg _)).trans <| by
      calc
        _ = |‖t • y‖ - ‖-x‖| := by
          rw [← show |(t - ‖x‖ / ‖y‖) * ‖y‖| = |t - ‖x‖ / ‖y‖| * ‖y‖ from
              (abs_mul _ _).trans (by rw [abs_of_pos hp]), sub_mul, div_mul_cancel₀ _ hp.ne',
            norm_neg, norm_smul, Real.norm_of_nonneg ht]
        _ ≤ _ := by simpa [add_comm] using abs_norm_sub_norm_le (t • y) (-x)
  have hs := Real.sqrt_le_sqrt h
  rw [Real.sqrt_mul (abs_nonneg _), mul_comm] at hs
  have hp₁ := Real.sqrt_pos_of_pos hr
  have hp₂ := Real.sqrt_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hne))
  rw [← one_div]
  exact (div_le_div_iff₀ ((mul_pos hp₁ hp₂).trans_le hs) hp₂).mpr
    (hs.trans_eq (one_mul _).symm)

local instance : (volume : Measure Tw).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]
  exact .mk

lemma bill_tw :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (F : Tw →ₗ[ℝ] ℂ) (r : ℝ) (e : Tw), 0 < r → r ≤ ‖F e‖ → ‖e‖ ≤ 2 →
        Bill volume (fun x => √r / √‖F x‖ / (1 + ‖x‖)^9) C := by
  obtain ⟨C, hC, hs⟩ := bill_singular
  have hi : Integrable (fun x : Tw => ((1 + ‖x‖)^9)⁻¹) := by
    have h := integrable_one_add_norm (μ := (volume : Measure Tw)) (r := 9) (by norm_num [Tw, V])
    simpa only [show ∀ x : Tw, (1 + ‖x‖) ^ (-9 : ℝ) = _ from
      fun _ => Real.rpow_neg (by positivity) _,
      Real.rpow_ofNat] using h
  let g := fun x : Tw => ((3 : ℝ) ^ 9 / (1 + ‖x‖)^9) * C
  refine ⟨∫ x, g x, integral_nonneg (fun _ => by dsimp [g]; positivity), fun F r e hr hy he => ?_⟩
  have hg : Bill volume g (∫ x, g x) :=
    ⟨by simpa only [g, div_eq_mul_inv] using ((hi.const_mul (3 ^ 9)).mul_const C), le_rfl⟩
  have hF := F.continuous_of_finiteDimensional
  have : IsProbabilityMeasure (volume.restrict (Ioc (0 : ℝ) 1)) := ⟨by simp⟩
  refine bill_shift (ν := volume.restrict (Ioc 0 1)) (by fun_prop) (by intro; positivity) e ?_ hg
  intro x
  change Bill _ _ (_ / _ * C)
  refine ((hs (‖F x‖ / ‖F e‖)).mul (by positivity)).dom
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  have hae : ∀ᵐ t ∂volume.restrict (Ioc 0 1), t ≠ ‖F x‖ / ‖F e‖ := by
    apply ae_restrict_of_ae
    simp [ae_iff]
  filter_upwards [ae_restrict_mem measurableSet_Ioc, hae] with t ht ne
  rw [abs_of_nonneg (by positivity), map_add, map_smul, div_eq_mul_inv _ (_ ^ _), mul_comm]
  have bound : 1 + ‖x‖ ≤ 3 * (1 + ‖x + t • e‖) := by
    have h := norm_sub_le (x + t • e) (t • e)
    have he' : ‖t • e‖ ≤ 1 * 2 :=
      (norm_smul_le ..).trans (mul_le_mul (by simpa [abs_of_pos ht.1] using ht.2)
        he (norm_nonneg _) zero_le_one)
    rw [add_sub_cancel_right] at h
    linarith only [h, he', norm_nonneg (x + t • e)]
  refine mul_le_mul ?_ (shift_singular _ _ hr hy ht.1.le ne) (by positivity) (by positivity)
  rw [← one_div]
  refine (div_le_div_iff₀ (by positivity) (by positivity)).mpr ?_
  rw [one_mul, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) bound _

/-! ### Scalar estimates -/

open Pack.Bessel

lemma f_bound {r s R : ℝ} (hr : 0 < r) (hs : 0 < s) (hr' : r ≤ R) (hs' : s ≤ R) :
    |f r s| ≤ 4 * R^2 * √R * ((√r)⁻¹ + (√s)⁻¹) := by
  have hR := hr.trans_le hr'
  have h {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hy' : y ≤ R) :
      log y - log x + 1 ≤ 2 * √R * (√x)⁻¹ := by
    have hz := log_le_sub_one_of_pos (show 0 < √R / √x by positivity)
    rw [log_div (by positivity) (by positivity), log_sqrt hR.le, log_sqrt hx.le,
      div_eq_mul_inv (√R)]
      at hz
    linarith only [hz, log_le_log hy hy']
  have hb : |log r - log s| + 1 ≤ 2 * √R * ((√r)⁻¹ + (√s)⁻¹) := by
    rw [mul_add]
    cases le_total (log r) (log s) with
    | inl hle =>
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
      exact (h hr hs hs').trans (le_add_of_nonneg_right (by positivity))
    | inr hle =>
      rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      exact (h hs hr hr').trans (le_add_of_nonneg_left (by positivity))
  unfold f
  refine (abs_sub ..).trans ?_
  rw [abs_of_nonneg (by positivity), abs_abs]
  have hq : |r^2 - s^2| ≤ (r^2+s^2) * 1 := by
    apply (abs_sub ..).trans_eq
    rw [abs_of_nonneg (sq_nonneg r), abs_of_nonneg (sq_nonneg s), mul_one]
  apply (add_le_add le_rfl hq).trans
  rw [← mul_add]
  have hsum : r^2 + s^2 ≤ 2 * R^2 := by rw [two_mul]; gcongr
  exact (mul_le_mul hsum hb (by positivity) (by positivity)).trans_eq (by ring)

section
variable [Theory]

lemma bound_J (r : ℝ) : |1 - J r| ≤ 2 * r^2 := by
  rcases le_total (r^2) 1 with h|h
  · have hJ := abs_le.mp (Theory.taylor_J r)
    have hq := mul_le_mul_of_nonneg_left h (sq_nonneg r)
    exact abs_le.mpr ⟨by linarith only [sq_nonneg r, hJ.2, hq],
      by linarith only [sq_nonneg r, hJ.1, hq]⟩
  · apply (abs_sub ..).trans
    rw [abs_one]
    linarith only [Theory.abs_J r, h]

lemma bound_wave_leg {r s R t : ℝ} (hr : 0 < r) (hs : 0 < s) (hs' : s ≤ R) (ht : 0 < t) :
    |J (t*r) * (s^2 - 4 * (1 - J (t*s)) / t^2)| ≤ 90 * R^2 * (√r)⁻¹ / √t := by
  rw [abs_mul]
  have h : |s^2 - 4 * (1 - J (t*s)) / t^2| ≤ 9 * R^2 := by
    apply (abs_sub ..).trans
    rw [abs_of_nonneg (sq_nonneg _), abs_div, abs_of_nonneg (sq_nonneg t), abs_mul,
        abs_of_nonneg (by norm_num)]
    calc
      _ ≤ s^2 + 4 * (2 * (t*s)^2) / t^2 := by gcongr; exact bound_J _
      _ = 9 * s^2 := by field_simp; ring
      _ ≤ _ := by gcongr
  have hj := Theory.decay_J (mul_pos ht hr)
  apply (mul_le_mul hj h (abs_nonneg _) (by positivity)).trans_eq
  rw [sqrt_mul ht.le, div_mul_eq_div_mul_one_div]
  ring

lemma error_bound {r s R T : ℝ} (hr : 0 < r) (hs : 0 < s) (hr' : r ≤ R) (hs' : s ≤ R)
    (hT : 0 < T) :
    |f r s - fCut T r s| ≤ 180 * R^2 / √T * ((√r)⁻¹ + (√s)⁻¹) := by
  let C := 90 * R^2 * ((√r)⁻¹ + (√s)⁻¹)
  have h (t) (ht : 0 < t) : |fWave r s t| ≤ C * t ^ (-1 - 1/2 : ℝ) := by
    rw [fWave, abs_div, abs_of_pos ht]
    have h := (abs_add_le ..).trans
      (add_le_add (bound_wave_leg hr hs hs' ht) (bound_wave_leg hs hr hr' ht))
    apply (div_le_div_of_nonneg_right h ht.le).trans_eq
    rw [← add_div, ← mul_add, Real.rpow_sub ht, Real.rpow_neg_one, ← Real.sqrt_eq_rpow]
    change C / _ / _ = _
    ring
  have hf := Theory.integrable_fWave hr hs
  have he := intervalIntegral.integral_interval_add_Ioi hf
    (hf.mono_set (Ioi_subset_Ioi hT.le))
  rw [Theory.f_eq hr hs, fCut, ← he, add_sub_cancel_left]
  rw [← Real.norm_eq_abs]
  apply (norm_integral_le_of_norm_le ((integrableOn_Ioi_rpow_of_lt
    (show (-1 - 1/2 : ℝ) < -1 by norm_num) hT).const_mul C)
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ ht => h _ (hT.trans ht))).trans_eq
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hT,
    show (-1 - 1/2 + 1 : ℝ) = -(1/2) by norm_num, Real.rpow_neg hT.le, ← Real.sqrt_eq_rpow]
  unfold C
  ring

end

def env (z w r s : ℝ) : ℝ :=
  √z / √r / w^9 + √z / √s / w^9

lemma env_dom {z w r s f b : ℝ} (hw : 0 < w)
    (hf : |f| ≤ b * √z * w^3 * ((√r)⁻¹ + (√s)⁻¹)) :
    |f| / w^12 ≤ b * env z w r s := by
  refine (div_le_div_of_nonneg_right hf (by positivity)).trans_eq ?_
  unfold env
  rw [← add_div]
  simp only [div_eq_mul_inv, ← mul_add]
  field_simp

lemma env_f {z w r s : ℝ} (hz : 0 ≤ z) (hw : 1 ≤ w) (hr : 0 < r) (hs : 0 < s)
    (hr' : r ≤ 16 * z * w) (hs' : s ≤ 16 * z * w) :
    |f r s| / w^12 ≤ (4096 * z^2) * env z w r s := by
  have hw' := zero_lt_one.trans_le hw
  refine env_dom hw' ((f_bound hr hs hr' hs').trans
    (mul_le_mul_of_nonneg_right ?_ (by positivity)))
  rw [sqrt_mul (by positivity), sqrt_mul (by norm_num),
    show √(16 : ℝ) = 4 by rw [show (16:ℝ) = 4^2 by norm_num, sqrt_sq (by norm_num)]]
  have hw'' : √w ≤ w := (Real.sqrt_le_iff).mpr ⟨hw'.le, by
    rw [sq]; exact le_mul_of_one_le_right hw'.le hw⟩
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    hw'' (by positivity)) (by positivity)) ?_
  exact le_of_eq (by ring)

lemma env_error [Theory] {z w r s T : ℝ} (hT : 0 < T) (hz : 0 ≤ z) (hw : 1 ≤ w)
    (hr : 0 < r) (hs : 0 < s) (hr' : r ≤ 16 * z * w) (hs' : s ≤ 16 * z * w) :
    |f r s - fCut T r s| / w^12 ≤ (46080 * (1 + z^2) / √T) * env z w r s := by
  have hw' := zero_lt_one.trans_le hw
  refine env_dom hw' ((error_bound hr hs hr' hs' hT).trans
    (mul_le_mul_of_nonneg_right ?_ (by positivity)))
  have h : z^2 ≤ (1 + z^2) * √z := by
    rcases le_total z 1 with hz'|hz'
    · exact (pow_le_of_le_one hz hz' (by decide)).trans <|
        (show z ≤ √z from (Real.le_sqrt hz hz).mpr (by
          rw [sq]; exact mul_le_of_le_one_right hz hz')).trans
          (le_mul_of_one_le_left (by positivity) (by linarith only [sq_nonneg z]))
    · exact (le_add_of_nonneg_left zero_le_one).trans
        (le_mul_of_one_le_right (by positivity) (one_le_sqrt.mpr hz'))
  calc
    _ = 46080 / √T * z^2 * w^2 := by ring
    _ ≤ 46080 / √T * ((1 + z^2) * √z) * w^3 :=
      mul_le_mul (mul_le_mul_of_nonneg_left h (by positivity))
        (pow_le_pow_right₀ hw (by decide)) (by positivity) (by positivity)
    _ = _ := by ring

/-! ### Cross pairings -/

open Spin Inc

variable (Z W : Tw)

lemma x_flip : crossX (rtFlip Z) W = crossY Z W := by
  rw [crossX, rtFlip, asSpin_flip, asSpin_flip, star_star, star_star, crossY]

lemma y_flip : crossY (rtFlip Z) W = crossX Z W := by
  rw [crossY, rtFlip, asSpin_flip, asSpin_flip, crossX]

lemma norm_flip : ‖rtFlip Z‖ = ‖Z‖ := by
  have h (v : V 4) : ‖Spin.flip v‖ = ‖v‖ := by
    have h' (i : Fin 4) : ‖Spin.flip v i‖ = ‖v i‖ := by fin_cases i <;> simp [Spin.flip]
    exact le_antisymm
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
        (h' _).trans_le (norm_le_pi_norm _ i))
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
        (h' _).symm.trans_le (norm_le_pi_norm _ i))
  rw [Prod.norm_def, rtFlip, h, h]
  rfl

def form : Tw →ₗ[ℝ] ℂ where
  toFun := crossX Z
  map_add' x y := by
    rw [crossX, Prod.fst_add, Prod.snd_add, asSpin_add, asSpin_add, dotProduct_add, dotProduct_add,
      add_sub_add_comm, add_div, crossX, crossX]
  map_smul' r x := by
    rw [crossX, Prod.smul_fst, Prod.smul_snd, asSpin_smul, asSpin_smul, dotProduct_smul,
      dotProduct_smul, ← smul_sub, smul_div_assoc, crossX]
    rfl

lemma cx : Continuous (Function.uncurry crossX) := by
  have h := asSpinCLE.continuous
  exact (((h.comp continuous_fst.fst).star.dotProduct (h.comp continuous_snd.snd)).sub
    ((h.comp continuous_fst.snd).star.dotProduct (h.comp continuous_snd.fst))).div_const _

lemma cy : Continuous (Function.uncurry crossY) := by
  have h := asSpinCLE.continuous
  exact (((h.comp continuous_fst.fst).dotProduct (h.comp continuous_snd.snd)).sub
    ((h.comp continuous_fst.snd).dotProduct (h.comp continuous_snd.fst))).div_const _

lemma dot_up {x : V 4} {r : ℝ} (h : ‖x‖ ≤ r) : x ⬝ᵥ x ≤ (2*r)^2 := by
  refine (Finset.sum_le_sum (g := fun _ => r^2) (fun i _ =>
    (sq (x i)).symm.trans_le (sq_le_sq.mpr
      (((norm_le_pi_norm x i).trans h).trans (le_abs_self _))))).trans_eq ?_
  simp
  rarith

lemma bound_pair {x y : V 4} {r s : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ s) :
    ‖star (asSpin x) ⬝ᵥ asSpin y‖ ≤ (2*r)*(2*s) := by
  have hr := (norm_nonneg _).trans hx
  have hs := (norm_nonneg _).trans hy
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  exact (dot_bound ..).trans (mul_le_mul
    ((E_asSpin _).trans_le (dot_up hx)) ((E_asSpin _).trans_le (dot_up hy))
    (E_nonneg _) (sq_nonneg _))

lemma bound_x : ‖crossX Z W‖ ≤ 16 * ‖Z‖ * (1 + ‖W‖) := by
  have ha (z : Tw) : ‖z.1‖ ≤ ‖z‖ := le_max_left _ _
  have hb (z : Tw) : ‖z.2‖ ≤ ‖z‖ := le_max_right _ _
  rw [crossX, norm_div, Complex.norm_ofNat, div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  apply ((norm_sub_le ..).trans
    (add_le_add (bound_pair (ha Z) (hb W)) (bound_pair (hb Z) (ha W)))).trans
  rarith [norm_nonneg Z, norm_nonneg Z * norm_nonneg W]

lemma bound_y : ‖crossY Z W‖ ≤ 16 * ‖Z‖ * (1 + ‖W‖) := by
  simpa only [x_flip, norm_flip] using bound_x (rtFlip Z) W

lemma norm_down : ‖Z‖ ^ 2 ≤ (Z.1 ⬝ᵥ Z.1) + (Z.2 ⬝ᵥ Z.2) := by
  have h (v : V 4) := pow_le_pow_left₀ (norm_nonneg _) (norm_le_rad v) 2
  rw [← rad_sq, ← rad_sq, Prod.norm_def]
  rcases max_choice ‖Z.1‖ ‖Z.2‖ with e|e <;> rw [e]
  · exact (h _).trans (le_add_of_nonneg_right (sq_nonneg _))
  · exact (h _).trans (le_add_of_nonneg_left (sq_nonneg _))

lemma witness {Z : Tw} (hz : 0 < ‖Z‖) : ∃ e, ‖Z‖ ≤ ‖form Z e‖ ∧ ‖e‖ ≤ 2 := by
  let v : Tw := (-Z.2, Z.1)
  refine ⟨(2 / ‖Z‖) • v, ?_, ?_⟩
  · rw [map_smul, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div,
      le_div_iff₀ hz, ← sq]
    change _ ≤ 2 * ‖crossX Z (-Z.2, Z.1)‖
    rw [crossX, norm_div, Complex.norm_ofNat, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),
      show asSpin (-Z.2) = -asSpin Z.2 from map_neg asSpinCLE _, dotProduct_neg,
      sub_neg_eq_add, dot_asSpin_self, dot_asSpin_self, ← Complex.ofReal_add, Complex.norm_real]
    exact (norm_down Z).trans (le_abs_self _)
  · have he : ‖v‖ = ‖Z‖ := by simp [v, Prod.norm_def, max_comm]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), he, div_mul_cancel₀ _ hz.ne']

lemma ae_x {Z : Tw} (hz : 0 < ‖Z‖) : ∀ᵐ W ∂volume, crossX Z W ≠ 0 := by
  rw [ae_iff]
  simp only [not_ne_iff]
  apply Measure.addHaar_submodule volume (LinearMap.ker (form Z))
  intro h
  obtain ⟨e, he, -⟩ := witness hz
  have hm : e ∈ LinearMap.ker (form Z) := by rw [h]; trivial
  exact (norm_pos_iff.mp (hz.trans_le he)) hm

lemma ae_pair {Z : Tw} (hz : 0 < ‖Z‖) :
    ∀ᵐ W ∂volume, crossX Z W ≠ 0 ∧ crossY Z W ≠ 0 := by
  refine (ae_x hz).and ?_
  simpa only [x_flip] using ae_x (show 0 < ‖rtFlip Z‖ by rw [norm_flip]; exact hz)

/-! ### Algebra and measurability -/

def both (r s : ℝ) : ℝ := if r ≠ 0 ∧ s ≠ 0 then f r s else 0

lemma symbol_eq : symbol Z W = both ‖crossX Z W‖ ‖crossY Z W‖ := by
  simp only [symbol, both, norm_ne_zero_iff]

lemma symbol_comm : symbol Z W = symbol W Z := by
  have hx : crossX Z W = -conj (crossX W Z) := by
    rw [crossX, crossX, map_div₀, map_sub, map_ofNat, ← neg_div, neg_sub,
      Matrix.star_dotProduct (asSpin Z.1), Matrix.star_dotProduct (asSpin Z.2)]
    rfl
  have hy : crossY Z W = -crossY W Z := by
    rw [crossY, crossY, ← neg_div, neg_sub, dotProduct_comm, dotProduct_comm (asSpin Z.2)]
  rw [symbol_eq, symbol_eq, hx, hy, norm_neg, Complex.norm_conj, norm_neg]

lemma symbol_flip : symbol (rtFlip Z) W = symbol Z W := by
  rw [symbol_eq, x_flip, y_flip, symbol_eq, both, both]
  simp only [@and_comm (‖crossX Z W‖ ≠ 0)]
  congr 1
  rw [f, f, add_comm, abs_sub_comm, abs_sub_comm (‖crossY Z W‖^2)]

lemma both_mul (c r s : ℝ) : both (c*r) (c*s) = c^2 * both r s := by
  rcases eq_or_ne c 0 with rfl|hc
  · simp [both]
  simp only [both, mul_ne_zero_iff, iff_true_intro hc, true_and]
  split
  · rename_i h
    rw [f, f, log_mul hc h.1, log_mul hc h.2, add_sub_add_left_eq_sub, mul_pow, mul_pow,
      ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg c)]
    rarith
  · rw [mul_zero]

lemma sym_scale (Z W U : Tw) (c : ℂ)
    (h : asSpin U.1 = c • asSpin Z.1) (h' : asSpin U.2 = c • asSpin Z.2) :
    symbol U W = ‖c‖ ^ 2 * symbol Z W := by
  rw [symbol_comm U, symbol_comm Z, symbol_eq, symbol_eq, ← both_mul]
  simp only [crossX, crossY, h, h', dotProduct_smul, smul_eq_mul, ← mul_sub,
    mul_div_assoc, norm_mul]

lemma sym_mul (c : ℝ) (Z W : Tw) :
    symbol (c • Z) W = c^2 * symbol Z W := by
  rw [sym_scale Z _ _ _ (asSpin_csmul c _) (asSpin_csmul c _), norm_cast_sq]

lemma sym_phase (s : ℝ) (Z W : Tw) : symbol (rtPhase s Z) W = symbol Z W := by
  rw [sym_scale Z _ _ (cis s) (asSpin_phase ..) (asSpin_phase ..), norm_cis, one_pow, one_mul]

lemma measurable_symbol : Measurable (Function.uncurry symbol) := by
  let x := Function.uncurry crossX
  let y := Function.uncurry crossY
  have hx : Measurable x := cx.measurable
  have hy : Measurable y := cy.measurable
  classical
  change Measurable (fun p => if x p ≠ 0 ∧ y p ≠ 0 then f ‖x p‖ ‖y p‖ else 0)
  apply Measurable.ite ((measurableSet_eq_fun hx measurable_const).compl.inter
    (measurableSet_eq_fun hy measurable_const).compl) _ measurable_const
  unfold f
  fun_prop

lemma continuous_symbol {Z W : Tw} (h : crossX Z W ≠ 0) (h' : crossY Z W ≠ 0) :
    ContinuousAt (Function.uncurry symbol) (Z, W) := by
  have hx := cx.norm.continuousAt (x := (Z,W))
  have hy := cy.norm.continuousAt (x := (Z,W))
  have hf : ContinuousAt (fun p : Tw × Tw => f ‖crossX p.1 p.2‖ ‖crossY p.1 p.2‖) (Z,W) :=
    (((hx.pow 2).add (hy.pow 2)).mul (((hx.log (norm_ne_zero_iff.mpr h)).sub
      (hy.log (norm_ne_zero_iff.mpr h'))).abs)).sub ((hx.pow 2).sub (hy.pow 2)).abs
  refine hf.congr ?_
  filter_upwards [cx.continuousAt.eventually_ne h, cy.continuousAt.eventually_ne h'] with p hp hp'
  exact (ite_eq_left ⟨hp, hp'⟩).symm

lemma meas_sym : Measurable (symbol Z) :=
  measurable_symbol.comp (f := fun w => (Z,w)) (measurable_const.prodMk measurable_id)

lemma meas_cut [Theory] {T : ℝ} (hT : 0 < T) : Measurable (symbolCut T Z) := by
  have hx : Measurable (fun p : Tw × ℝ => crossX Z p.1) :=
    cx.measurable.comp (f := fun p : Tw × ℝ => (Z,p.1)) (measurable_const.prodMk measurable_fst)
  have hy : Measurable (fun p : Tw × ℝ => crossY Z p.1) :=
    cy.measurable.comp (f := fun p : Tw × ℝ => (Z,p.1)) (measurable_const.prodMk measurable_fst)
  have hJ := Theory.differentiable_J.continuous.measurable
  have hm : Measurable (fun p : Tw × ℝ => fWave ‖crossX Z p.1‖ ‖crossY Z p.1‖ p.2) := by
    unfold fWave
    fun_prop
  unfold symbolCut fCut
  simp only [intervalIntegral.integral_of_le hT.le]
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

/-! ### Integral bounds -/

def envelope : ℝ :=
  env ‖Z‖ (1 + ‖W‖) ‖crossX Z W‖ ‖crossY Z W‖

lemma envelope_zero : envelope 0 W = 0 := by simp [envelope, env]

lemma bill_env :
    ∃ C, ∀ Z, Bill volume (envelope Z) C := by
  obtain ⟨C,hC,h⟩ := bill_tw
  have hx {Z : Tw} (hz : 0 < ‖Z‖) :
      Bill volume (fun W => √‖Z‖ / √‖crossX Z W‖ / (1 + ‖W‖)^9) C := by
    obtain ⟨e,he,he'⟩ := witness hz
    exact h (form Z) _ e hz he he'
  refine ⟨C+C, fun Z => ?_⟩
  rcases eq_or_ne Z 0 with rfl|hz
  · rw [show envelope 0 = fun _ => 0 from funext envelope_zero]
    exact ⟨integrable_zero _ _ _, (integral_zero _ _).trans_le (add_nonneg hC hC)⟩
  · replace hz := norm_pos_iff.mpr hz
    apply (hx hz).add
    simpa only [x_flip, norm_flip] using hx (show 0 < ‖rtFlip Z‖ by rw [norm_flip]; exact hz)

lemma sym_zero : symbol 0 W = 0 := by
  simpa using sym_mul 0 0 W

lemma cut_zero [Theory] (T : ℝ) : symbolCut T 0 W = 0 := by
  simp [symbolCut, crossX, crossY, asSpin_zero, fCut, fWave, Theory.J_zero]

def Charge (g : Tw → ℝ) (C : ℝ) : Prop :=
  Measurable g ∧ Bill volume (fun W => |g W| / (1+‖W‖)^12) C

lemma charge {g : Tw → ℝ} {C c : ℝ} (he : Bill volume (envelope Z) C)
    (hc : 0 ≤ c) (hm : Measurable g)
    (h : ∀ᵐ W ∂volume, |g W| / (1+‖W‖)^12 ≤ c * envelope Z W) :
    Charge g (c*C) := by
  refine ⟨hm, (he.mul hc).dom (hm.norm.div (by fun_prop)).aestronglyMeasurable
    (h.mono fun _ h' => ?_)⟩
  rw [abs_of_nonneg (by positivity)]
  exact h'

lemma up_one : 1 ≤ 1 + ‖W‖ := le_add_of_nonneg_right (norm_nonneg _)

lemma charge_sym :
    ∃ C, ∀ Z, Charge (symbol Z) (C * ‖Z‖^2) := by
  obtain ⟨C, he⟩ := bill_env
  refine ⟨4096 * C, fun Z => ?_⟩
  rw [mul_right_comm]
  refine charge Z (he Z) (by positivity) (meas_sym Z) ?_
  rcases eq_or_ne Z 0 with rfl|hz
  · exact .of_forall fun W => by rw [sym_zero, abs_zero, zero_div, envelope_zero, mul_zero]
  filter_upwards [ae_pair (norm_pos_iff.mpr hz)] with W h
  rw [symbol, ite_eq_left h]
  exact env_f (norm_nonneg Z) (up_one W) (norm_pos_iff.mpr h.1) (norm_pos_iff.mpr h.2)
    (bound_x Z W) (bound_y Z W)

def err (T : ℝ) (Z W : Tw) : ℝ := symbol Z W - symbolCut T Z W

lemma charge_err [Theory] :
    ∃ C, ∀ T, 0 < T → ∀ Z, Charge (err T Z) (C * (1 + ‖Z‖^2) / √T) := by
  obtain ⟨C, he⟩ := bill_env
  refine ⟨46080 * C, fun T hT Z => ?_⟩
  rw [mul_right_comm, mul_div_right_comm]
  have hm : Measurable (err T Z) := (meas_sym Z).sub (meas_cut Z hT)
  refine charge Z (he Z) (by positivity) hm ?_
  rcases eq_or_ne Z 0 with rfl|hz
  · exact .of_forall fun W => by
      rw [err, sym_zero, cut_zero, sub_zero, abs_zero, zero_div, envelope_zero, mul_zero]
  filter_upwards [ae_pair (norm_pos_iff.mpr hz)] with W h
  rw [err, symbol, ite_eq_left h]
  exact env_error hT (norm_nonneg Z) (up_one W) (norm_pos_iff.mpr h.1) (norm_pos_iff.mpr h.2)
    (bound_x Z W) (bound_y Z W)

lemma Charge.int {g : Tw → ℝ} {C : ℝ} (hg : Charge g C) :
    Integrable (fun W => g W / (1+‖W‖)^12) := by
  apply hg.2.1.mono' (hg.1.div (by fun_prop)).aestronglyMeasurable
  exact .of_forall fun W => by
    rw [Real.norm_eq_abs, Pi.div_apply, abs_div, abs_of_pos (by positivity : 0 < (1+‖W‖)^12)]

lemma int_sym :
    Integrable (fun W => symbol Z W / (1+‖W‖)^12) := by
  obtain ⟨_,h⟩ := charge_sym
  exact (h Z).int

lemma int_cut [Theory] {T : ℝ} (hT : 0 < T) :
    Integrable (fun W => symbolCut T Z W / (1+‖W‖)^12) := by
  obtain ⟨_,h⟩ := charge_err
  refine ((int_sym Z).sub (h T hT Z).int).congr (.of_forall fun W => ?_)
  rw [Pi.sub_apply, err, ← sub_div, sub_sub_cancel]

/-! ### Wigner expectation -/

lemma Charge.test {g : Tw → ℝ} {C : ℝ} (hg : Charge g C) {h : Tw → ℂ} (hh : Rapid h) :
    Integrable (fun W => h W * (g W : ℂ)) ∧
      ‖∫ W, h W * (g W : ℂ)‖ ≤ C * spn 12 h := by
  have b := hg.2.mul (spn_nonneg 12 h)
  have d : ∀ᵐ W ∂volume, ‖h W * (g W : ℂ)‖ ≤ spn 12 h * (|g W| / (1+‖W‖)^12) :=
    .of_forall fun W => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← mul_div_assoc,
        le_div_iff₀ (by positivity : 0 < (1+‖W‖)^12), mul_right_comm, mul_comm ‖_‖]
      exact mul_le_mul_of_nonneg_right (hh.norm_bound 12 W) (abs_nonneg _)
  have hm : Measurable (fun W => h W * (g W : ℂ)) :=
    hh.continuous.measurable.mul hg.1.complex_ofReal
  exact ⟨b.1.mono' hm.aestronglyMeasurable d,
    ((norm_integral_le_of_norm_le b.1 d).trans b.2).trans_eq (mul_comm ..)⟩

variable {x y : GravOsc}

lemma int_expect [SchAPI] (hx : Rapid x) (hy : Rapid y) :
    Integrable (fun W => wigner x y W * (symbol Z W : ℂ)) := by
  obtain ⟨_,h⟩ := charge_sym
  exact ((h Z).test (hx.wigner hy)).1

lemma int_expectCut [SchAPI] [Theory] {T : ℝ} (hT : 0 < T) (hx : Rapid x) (hy : Rapid y) :
    Integrable (fun W => wigner x y W * (symbolCut T Z W : ℂ)) := by
  obtain ⟨_,h⟩ := charge_err
  refine ((int_expect Z hx hy).sub ((h T hT Z).test (hx.wigner hy)).1).congr
    (.of_forall fun W => ?_)
  rw [Pi.sub_apply, ← mul_sub, err, Complex.ofReal_sub, sub_sub_cancel]

lemma expect_err [SchAPI] [Theory] :
    ∃ C : ℝ, ∀ T, 0 < T → ∀ Z x y, Rapid x → Rapid y →
      ‖expect Z x y - expectCut T Z x y‖ ≤
        C * (1 + ‖Z‖^2) * spn 12 (wigner x y) / √T := by
  obtain ⟨C,h⟩ := charge_err
  refine ⟨C, fun T hT Z x y hx hy => ?_⟩
  rw [expect, expectCut, ← integral_sub (int_expect Z hx hy) (int_expectCut Z hT hx hy),
    mul_div_right_comm]
  simpa only [err, Complex.ofReal_sub, mul_sub] using ((h T hT Z).test (hx.wigner hy)).2

lemma add [SchAPI] {x' : GravOsc} (hx : Rapid x) (hx' : Rapid x') (hy : Rapid y) :
    expect Z (x + x') y = expect Z x y + expect Z x' y := by
  simp only [expect, wigner_add_left hx hx' hy, Pi.add_apply, add_mul]
  exact integral_add (int_expect Z hx hy) (int_expect Z hx' hy)

lemma smul (c : ℂ) : expect Z (c • x) y = c * expect Z x y := by
  simp only [expect, wigner_smul_left, Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact integral_const_mul _ _

lemma expect_conj : conj (expect Z x y) = expect Z y x := by
  simp only [expect, ← integral_conj, map_mul, wigner_conj, Complex.conj_ofReal]

/-! ### Horizon -/

variable (ξ : V 4)

lemma horizon_sym (z η : V 4) :
    symbol (0, ξ) (z, η) = symbol (0, ξ) (z, 0) := by
  simp only [symbol_eq, crossX, crossY, asSpin_zero, star_zero, zero_dotProduct]

-- Fubini on slices: choose ‖η‖ ≤ 1 if desired, or use any slice.

lemma weight_pair (z η : V 4) :
    (1 + ‖(z,η)‖)^12 ≤ (1 + ‖η‖)^12 * (1 + ‖z‖)^12 := by
  rw [← mul_pow, Prod.norm_def]
  apply pow_le_pow_left₀ (by positivity)
  rcases max_choice ‖z‖ ‖η‖ with e|e <;> rw [e]
  · exact le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (norm_nonneg _))
  · exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (norm_nonneg _))

lemma int_hor : Integrable (fun z => symbol (0, ξ) (z, 0) / (1+‖z‖)^12) := by
  obtain ⟨_,h⟩ := charge_sym
  have hi := (h (0,ξ)).2.1
  rw [Measure.volume_eq_prod] at hi
  obtain ⟨η,he⟩ := hi.prod_left_ae.exists
  have hm : Measurable (fun z => symbol (0, ξ) (z, 0) / (1+‖z‖)^12) :=
    ((h (0,ξ)).1.comp (f := fun z => (z,0)) (measurable_id.prodMk measurable_const)).div
      (by fun_prop)
  refine (he.const_mul ((1+‖η‖)^12)).mono' hm.aestronglyMeasurable (.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < (1+‖z‖)^12),
    ← horizon_sym ξ z η, ← mul_div_assoc, mul_comm]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (weight_pair ..) (abs_nonneg _)

lemma marginal [SchAPI] (hx : Rapid x) (hy : Rapid y) (z : V 4) :
    (∫ η, wigner x y (z, η) * (symbol (0, ξ) (z, η) : ℂ)) =
      conj (y z) * x z * (symbol (0, ξ) (z, 0) : ℂ) := by
  rw [← wigner_marginal hx hy, ← integral_mul_const]
  exact integral_congr_ae (.of_forall fun η => by beta_reduce; rw [horizon_sym ξ z η])

lemma horizon [SchAPI] (hx : Rapid x) (hy : Rapid y) :
    Integrable (fun z => conj (y z) * x z * (symbol (0, ξ) (z, 0) : ℂ)) ∧
      expect (0, ξ) x y = ∫ z, conj (y z) * x z * (symbol (0, ξ) (z, 0) : ℂ) := by
  have h := int_expect (0,ξ) hx hy
  rw [Measure.volume_eq_prod] at h
  refine ⟨h.integral_prod_left.congr (.of_forall (marginal ξ hx hy)), ?_⟩
  rw [expect, Measure.volume_eq_prod, integral_prod _ h]
  exact integral_congr_ae (.of_forall (marginal ξ hx hy))

/-! ### Assembly -/

public theorem provide [SchAPI] [Theory] : SymbolAPI where
  continuous_crossX := cx
  continuous_crossY := cy
  measurable_symbol := measurable_symbol
  continuousAt_symbol := continuous_symbol
  symbol_comm := symbol_comm
  symbol_smul := sym_mul
  symbol_phase := sym_phase
  symbol_flip := symbol_flip
  integrable_symbol := int_sym
  integrable_symbolCut hT Z := int_cut Z hT
  integral_symbol_bound := by
    obtain ⟨C,h⟩ := charge_sym
    exact ⟨C, fun Z => (h Z).2.2⟩
  integral_symbol_error := by
    obtain ⟨C,h⟩ := charge_err
    exact ⟨C, fun T hT Z => (h T hT Z).2.2⟩
  integrable_expect Z := fun hx hy => int_expect Z hx hy
  integrable_expectCut hT Z := fun hx hy => int_expectCut Z hT hx hy
  expect_bound := by
    obtain ⟨C,h⟩ := charge_sym
    exact ⟨C, fun Z _ _ hx hy => ((h Z).test (hx.wigner hy)).2⟩
  expect_error := expect_err
  expect_add Z := fun hx hx' hy => add Z hx hx' hy
  expect_smul Z := fun _ _ => smul Z
  expect_conj Z := fun _ _ => expect_conj Z
  integrable_horizon := int_hor
  integrable_horizon_mul ξ := fun hx hy => (horizon ξ hx hy).1
  horizon ξ := fun hx hy => (horizon ξ hx hy).2

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Delay.SymbolProof.provide

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Delay.SymbolProof
