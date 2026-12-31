module

public import OAI.NumberTheory.Langlands.LocalWeil.KernelWeight
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Boxes near the peak of an archimedean cone
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace FundamentalCurve.AtPlace.Cone

open MeasureTheory.Langlands

open _root_.MeasureTheory Set ArithmeticGeometry.Langlands.ArchKernel TimeGroup
open scoped ENNReal

private lemma ball_lower {a : ℝ} (_ha : 0 ≤ a) (ha' : a ≤ 1) :
    ENNReal.ofReal (a / 10) ≤ haarProb Circle (Metric.closedBall 1 a) := by
  let B := Metric.closedBall (1 : Circle) a
  have hm : MeasurableSet B := measurableSet_closedBall
  let f := B.indicator (1 : Circle → ℝ≥0∞)
  have hf : Measurable f := measurable_const.indicator hm
  have low (u : Circle) :
      ENNReal.ofReal a ≤ ∫⁻ t in Icc (-5:ℝ) 5, f (Circle.exp t * u) := by
    let s := -Complex.arg (u : ℂ)
    let I := Icc s (s+a)
    have hsub : I ⊆ Icc (-5) 5 := by
      unfold I s
      refine Icc_subset_Icc ?_ ?_ <;>
        linarith [Complex.neg_pi_lt_arg (u:ℂ),Complex.arg_le_pi (u:ℂ),Real.pi_le_four]
    refine le_trans ?_ (lintegral_mono_set hsub)
    have e : ∀ t ∈ I, f (Circle.exp t * u) = 1 := by
      rintro t ⟨hl,hu⟩
      apply indicator_of_mem
      have : Circle.exp t * u = Circle.exp (t - s) := by
        rw [sub_eq_add_neg, neg_neg,Circle.exp_add,Circle.exp_arg]
      rw [this]
      change dist (Circle.exp _ : ℂ) 1 ≤ _
      rw [dist_eq_norm,Circle.coe_exp,mul_comm _ Complex.I]
      exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans (by
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hl)]
        linarith)
    rw [setLIntegral_congr_fun measurableSet_Icc e,
      setLIntegral_const,Real.volume_Icc]
    simp
  have h := lintegral_mono (μ := haarProb Circle) low
  rw [lintegral_const,measure_univ,mul_one, lintegral_lintegral_swap] at h
  · simp_rw [lintegral_mul_left_eq_self f] at h
    unfold f at h
    rw [lintegral_indicator_one hm, setLIntegral_const, Real.volume_Icc] at h
    norm_num at h
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.div_le_iff]
    · simpa [B] using h
    · positivity
    · simp
  · exact (hf.comp (by fun_prop)).aemeasurable

variable {r : ℝ}

private lemma estimate (hr : 0 < r) (hr' : r < 1 / 100)
    (x : ℝ) (hx : x ∈ Icc (2*r) (2.02*r)) (u : Circle) (hu : dist u 1 ≤ r / 100) :
    3 * (1 / (4 * r^2)) ≤ plusDensity x u ∧
    ((1 - Real.exp (-x/2)) ^ 2)⁻¹ ≤ 5 * (1 / (4 * r^2)) := by
  rcases hx with ⟨hl,hxu⟩
  let y := Real.exp (-x/2)
  have y0 : 0 < y := Real.exp_pos _
  have ya : 1 - y ≤ 1.01 * r := by
    unfold y
    linarith [Real.add_one_le_exp (-x/2)]
  have yb : 0.95 * r ≤ 1 - y := by
    have e := Real.add_one_le_exp (x/2)
    have eq : Real.exp (x/2) * y = 1 := by unfold y; rw [← Real.exp_add, neg_div,add_neg_cancel,Real.exp_zero]
    have yl : 0.95 ≤ y := by linarith
    have : r+1 ≤ Real.exp (x/2) := by linarith
    nlinarith
  have yp : 0 < 1 - y := by linarith
  let d := ‖1 - (y:ℂ) * u‖
  have dp : 0 < d := by
    refine yp.trans_le ?_
    simpa [d,norm_mul,abs_of_pos y0] using norm_sub_norm_le (1:ℂ) ((y:ℂ)*u)
  have du : d ≤ 1.02*r := by
    have e : d ≤ ‖1 - (u:ℂ)‖ + ‖((1-y:ℝ):ℂ) * u‖ := by
      apply le_trans _ (norm_add_le _ _)
      unfold d
      push_cast
      exact le_of_eq (by ring_nf)
    change dist (u:ℂ) 1 ≤ _ at hu
    rw [dist_comm, dist_eq_norm] at hu
    rw [norm_mul,Complex.norm_real,Circle.norm_coe,mul_one,Real.norm_eq_abs,abs_of_pos yp] at e
    linarith
  constructor
  · change _ ≤ y / d^2
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    have yl : 0.95 ≤ y := by linarith
    nlinarith [sq_le_sq' (by linarith) du,
      mul_nonneg (sub_nonneg.mpr yl) (sq_nonneg r)]
  · change ((1-y)^2)⁻¹ ≤ _
    rw [← mul_div_assoc, ← one_div,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_le_sq' (by linarith) yb]

variable (L : Type) [NontriviallyNormedField L] [LocalFld L] [IsArch L]
  [MeasurableSpace L] [BorelSpace L]

open LocalWeil

def price (r : ℝ) : ℝ≥0∞ := ENNReal.ofReal (1 / (4 * r^2))

lemma price_lt_top (r : ℝ) : price r < ⊤ := ENNReal.ofReal_lt_top

lemma box (h : absDegree L = 2) (hr : 0 < r) (hr' : r < 1/100) :
    ∃ s : Set Lˣ, IsCompact s ∧
      (∀ a ∈ s, let t := (localTime L a).toAdd
        t ∈ Icc (2*r) (3*r) ∧
        ENNReal.ofReal (((1 - Real.exp (-t/2)) ^ 2)⁻¹) ≤ 5 * price r) ∧
      3 * price r * mulHaar L s ≤ localKernel L s ∧
      ENNReal.ofReal (1 / 200000) ≤ price r * mulHaar L s := by
  let I := Icc (2*r) (2.02*r)
  let J : Set (Multiplicative ℝ) := I
  have c : IsCompact J := isCompact_Icc (α := ℝ)
  let B := Metric.closedBall (1 : Circle) (r/100)
  let f := classArith L ∘ sheet L
  let s := f '' (J ×ˢ B)
  have cf : Continuous f := (map_continuous _).comp (map_continuous _)
  have cs : IsCompact s := (c.prod (isCompact_closedBall _ _)).image cf
  refine ⟨s,cs,?_,?_,?_⟩
  · rintro _ ⟨z,⟨hz,hb⟩,rfl⟩
    simp only [f,Function.comp_apply,localTime_classArith_arch,ntime_sheet]
    change z.1.toAdd ∈ I at hz
    refine ⟨⟨hz.1,hz.2.trans (by linarith)⟩,?_⟩
    apply (ENNReal.ofReal_le_ofReal (estimate hr hr' _ hz z.2 hb).2).trans
    rw [ENNReal.ofReal_mul (by norm_num)]
    norm_num [price]
  · rw [localKernel,withDensity_apply _ cs.measurableSet, ← setLIntegral_const]
    refine setLIntegral_mono' cs.measurableSet ?_
    rintro _ ⟨z,⟨hz,hb⟩,rfl⟩
    rw [← ENNReal.ofReal_coe_nnreal]
    simp only [f,Function.comp_apply,weight_complex h]
    refine le_trans ?_ (ENNReal.ofReal_le_ofReal (estimate hr hr' (z.1.toAdd) hz z.2 hb).1)
    rw [ENNReal.ofReal_mul (by norm_num)]
    norm_num [price]
  · rw [← haar_complex h,Measure.map_apply cf.measurable cs.measurableSet]
    unfold s
    rw [Set.preimage_image_eq _ (classArith_sheet_bijective h).1,kappa, Measure.prod_prod]
    have e : volume J = ENNReal.ofReal (2.02*r - 2*r) := Real.volume_Icc
    rw [e]
    apply le_trans _ (mul_le_mul' le_rfl (mul_le_mul' le_rfl
      (ball_lower (by positivity) (by linarith))))
    rw [← ENNReal.ofReal_mul (by linarith),price,← ENNReal.ofReal_mul (by positivity)]
    exact le_of_eq (by congr 1; field_simp; ring)

end OAI.NumberTheory.Langlands.FundamentalCurve.AtPlace.Cone
