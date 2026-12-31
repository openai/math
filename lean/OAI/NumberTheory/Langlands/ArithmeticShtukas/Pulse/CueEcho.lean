module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.CueAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.Flag
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Horizontal.Threshold
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpecializationBasic

/-!
# Pulse thresholds: echo
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open ArithmeticIntersections Arith EN ProbabilityTheory _root_.MeasureTheory Set

lemma gauss_gap {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
    {F : Score2 L} {σ a d : ℝ} (hF : F.law = gaussianReal 0 (σ^2).toNNReal)
    (hσ : 0 < σ) (hd : 0 ≤ d) :
    gap (F.ge a) (F.ge (a+d)) ≤ d / σ := by
  have h := le_add_of_nonneg_right (a := a) hd
  have hv : (σ^2).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr (by positivity)).ne'
  rw [gap, inf_eq_right.mpr (F.ge_antitone h), ← Score.law_real_Ici, ← Score.law_real_Ici,
    ← measureReal_sdiff (Ici_subset_Ici.mpr h) measurableSet_Ici, hF, Ici_sdiff_Ici,
    measureReal_def, gaussianReal_apply_eq_integral _ hv,
    ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _))]
  calc
    _ ≤ ∫ _ : ℝ in Ico a (a+d), σ⁻¹ := by
      apply setIntegral_mono_on (integrable_gaussianPDFReal _ _).integrableOn
        (integrableOn_const measure_Ico_lt_top.ne) measurableSet_Ico
      intro x _
      rw [gaussianPDFReal, Real.coe_toNNReal _ (sq_nonneg _)]
      apply le_trans (mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (sq_nonneg _)) (by positivity))))
      exact inv_anti₀ hσ (Real.le_sqrt_of_sq_le
        (le_mul_of_one_le_left (sq_nonneg _) (by linarith [Real.two_le_pi])))
    _ = _ := by rw [setIntegral_const, Real.volume_real_Ico_of_le h, add_sub_cancel_left,
      smul_eq_mul, div_eq_mul_inv]

section Echo

variable {K : LabelKit} {R : Arith} [HaveSun] [Full R] {N : Sky K R} [GLift.CueAPI]
    (G : GLift N) [G.Good] (v : R.Place) (t : PosReal)
    {A : Lab K} (x y : State N.gen A) {θ a b T : ℝ}

lemma cue_echo (hab : a < b) (hT : 0 < T) {err : ℝ}
    (h : gap ((G.flag t x).ge θ) ((G.flag t x).ge (θ + (b-a)/T)) ≤ err) :
    let s := v.canSpec.sp a b (G.row t A).bdl
    gap (s ((G.flag t x).ge θ)) (s ((G.flag t y).ge θ)) / v.weight ≤
      (b-a) * err + √t.val * dist (N.sun v (dilate T x)) (N.sun v (dilate T y)) := by
  intro s
  have hab' := sub_pos.mpr hab
  have cue := GLift.CueAPI.cuesAt G v t x y θ ((b-a)/T) T a b
    (div_pos hab' hT) hT (div_mul_cancel₀ _ hT.ne').symm
  refine (div_le_div_of_nonneg_right (gap_triangle _
    (s ((G.flag t x).ge (θ + (b-a)/T))) _) v.weight_pos.le).trans ?_
  rw [add_div]
  refine add_le_add ((div_le_iff₀' v.weight_pos).mpr ?_) cue
  refine (v.canSpec.gap_sp_le ..).trans ?_
  rw [width, max_eq_left hab'.le, mul_assoc]
  gcongr
  exact v.weight_pos.le

lemma cue_echo_off (hab : a < b) (hT : 0 < T) (hθ : θ ≠ 0) :
    let s := v.canSpec.sp a b (G.row t A).bdl
    gap (s ((G.flag t x).ge θ)) (s ((G.flag t y).ge θ)) / v.weight ≤
      (b-a) * (4 * ((b-a)/T) / |θ|) +
        √t.val * dist (N.sun v (dilate T x)) (N.sun v (dilate T y)) :=
  cue_echo G v t x y hab hT
    (Horizontal.width (G.law_flag t x) hθ (div_nonneg (sub_nonneg.mpr hab.le) hT.le))

lemma cue_echo_unit (hab : a < b) {c σ : ℝ} (hc : 0 < c) (hσ : 0 < σ) (hx : dist x 0 = σ) :
    let s := v.canSpec.sp a b (G.row 1 A).bdl
    gap (s ((G.flag 1 x).ge θ)) (s ((G.flag 1 y).ge θ)) / v.weight ≤
      (b-a) * (c⁻¹ / σ) +
        dist (N.sun v (dilate (c * (b-a)) x)) (N.sun v (dilate (c * (b-a)) y)) := by
  have h := sub_pos.mpr hab
  have k := cue_echo G v 1 x y (θ := θ) (err := c⁻¹ / σ) hab (mul_pos hc h)
  dsimp only at *
  rw [show (1 : PosReal).val = 1 from rfl, Real.sqrt_one, one_mul] at k
  apply k
  rw [show (b-a)/(c*(b-a)) = c⁻¹ by field_simp]
  refine gauss_gap ?_ hσ (by positivity)
  rw [G.law_flag, hx, show (1 : PosReal).val = 1 from rfl, one_mul]

end Echo

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
