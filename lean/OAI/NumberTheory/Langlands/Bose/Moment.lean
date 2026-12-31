module

public import OAI.NumberTheory.Langlands.Bose.Projection
public import OAI.NumberTheory.Langlands.Bose.Psi
public import OAI.NumberTheory.Langlands.Bose.Calls
public import OAI.NumberTheory.Langlands.Lipschitz

/-! # Bose calls and directional second moments -/

noncomputable section
namespace OAI.NumberTheory.Langlands.Bose

open _root_.MeasureTheory Filter Topology Set
open scoped ENNReal RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {b c : ℝ}

public theorem nu_scale (hb : 0 < b) :
    nu E b = ENNReal.ofReal b⁻¹ • (nu E 1).map (b • ·) := by
  rw [nu_dilate 1 hb, one_mul, smul_smul, ← ENNReal.ofReal_mul (by positivity),
    inv_mul_cancel₀ hb.ne', ENNReal.ofReal_one, one_smul]

private theorem proj (hb : 0 < b) (v : E) {f : ℝ → ℝ≥0∞}
    (hf : Measurable f) (hf0 : f 0 = 0) :
    ∫⁻ z, f ⟪v, z⟫ ∂nu E b =
      ENNReal.ofReal b⁻¹ * ∫⁻ x, f (b * ‖v‖ * x) ∂nu ℝ 1 := by
  by_cases hv : v = 0
  · simp [hv, hf0]
  have hn : 0 < ‖v‖ := by positivity
  have h : ‖‖v‖⁻¹ • v‖ = 1 := by simp [norm_smul, hv]
  rw [nu_scale hb, lintegral_smul_measure, ← nu_map_unit 1 h,
    lintegral_map (by fun_prop) (by fun_prop), lintegral_map (by fun_prop) (by fun_prop),
    smul_eq_mul]
  congr 1
  refine lintegral_congr fun z => ?_
  rw [real_inner_smul_right, real_inner_smul_left]
  congr 1
  field_simp

public theorem nu_call (hb : 0 < b) (v : E) (hc : 0 < c) :
    ∫⁻ z, ENNReal.ofReal (max (⟪v, z⟫ - c) 0) ∂nu E b =
      ENNReal.ofReal (segFee ‖v‖ (c/b)) := by
  by_cases hv : v = 0
  · simp [hv, max_eq_right (neg_nonpos.mpr hc.le)]
  have hd : 0 < b * ‖v‖ := by positivity
  have h (x : ℝ) :
      max (b * ‖v‖ * x - c) 0 = b * ‖v‖ * max (x - (c/b)/‖v‖) 0 := by
    rw [mul_max_of_nonneg _ _ hd.le, mul_zero, mul_sub]
    congr 2
    field_simp
  rw [proj (f := fun x => ENNReal.ofReal (max (x-c) 0)) hb v (by fun_prop)
    (by simp [hc.le])]
  simp only [h, ENNReal.ofReal_mul hd.le]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    nu_call_real (by positivity), ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel_left₀ hb.ne',
    ← ENNReal.ofReal_mul (norm_nonneg _), segFee, neg_div]

public theorem nu_half_sq (hb : 0 < b) (v : E) :
    ∫⁻ z, ENNReal.ofReal (max ⟪v, z⟫ 0 ^ 2) ∂nu E b =
      ENNReal.ofReal (b * boseSecond * ‖v‖ ^ 2) := by
  rw [proj (f := fun x => ENNReal.ofReal (max x 0 ^ 2)) hb v (by fun_prop) (by simp)]
  have h (x : ℝ) : max (b * ‖v‖ * x) 0 ^ 2 = (b*‖v‖)^2 * max x 0 ^ 2 := by
    rw [← mul_pow, mul_max_of_nonneg _ _ (by positivity), mul_zero]
  simp only [h, ENNReal.ofReal_mul (sq_nonneg _)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, nu_second_real,
    ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

public theorem integrable_of_ofReal {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : Measurable f) (hn : ∀ x, 0 ≤ f x)
    (h : ∫⁻ x, ENNReal.ofReal (f x) ∂μ < ⊤) : Integrable f μ := by
  refine ⟨hf.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hn)]
  exact h

public theorem nu_sq (hb : 0 < b) (v : E) :
    ∫⁻ z, ENNReal.ofReal (⟪v, z⟫ ^ 2) ∂nu E b =
      ENNReal.ofReal (2 * b * boseSecond * ‖v‖ ^ 2) := by
  have he (z : E) : ENNReal.ofReal (⟪v, z⟫ ^ 2) =
      ENNReal.ofReal (max ⟪v, z⟫ 0 ^ 2) + ENNReal.ofReal (max ⟪-v, z⟫ 0 ^ 2) := by
    rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), inner_neg_left]
    rcases le_total 0 (⟪v, z⟫) with h|h
    · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    · simp [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
  simp only [he]
  have := boseSecond_pos
  rw [lintegral_add_left (by fun_prop), nu_half_sq hb, nu_half_sq hb,
    norm_neg, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

public theorem nu_nonpos (hb : b ≤ 0) : nu E b = 0 :=
  le_bot_iff.mp ((nu_mono hb).trans_eq nu_zero)

omit [BorelSpace E] in
public theorem integrable_sq_of_inner {μ : Measure E}
    (h : ∀ v : E, Integrable (fun z => ⟪v, z⟫ ^ 2) μ) :
    Integrable (fun z => ‖z‖ ^ 2) μ := by
  simp only [← (stdOrthonormalBasis ℝ E).sum_sq_inner_right]
  exact integrable_finsetSum _ fun i _ => h _

public theorem nu_integrable_sq (b) :
    Integrable (fun z => ‖z‖ ^ 2) (nu E b) := by
  rcases le_or_gt b 0 with hb|hb
  · simp [nu_nonpos hb]
  refine integrable_sq_of_inner fun v =>
    integrable_of_ofReal (by fun_prop) (fun _ => sq_nonneg _) ?_
  rw [nu_sq hb]; exact ENNReal.ofReal_lt_top

public theorem nu_integrable_call (b) (v : E) (hc : 0 < c) :
    Integrable (fun z => max (⟪v, z⟫ - c) 0) (nu E b) := by
  rcases le_or_gt b 0 with hb|hb
  · simp [nu_nonpos hb]
  refine integrable_of_ofReal (by fun_prop) (fun _ => le_max_right _ _) ?_
  rw [nu_call hb _ hc]; exact ENNReal.ofReal_lt_top

public theorem nu_segment (hb : 0 < b) (v : E) (hc : 0 < c) :
    (∫ z, max (⟪v, z⟫ - c) 0 ∂nu E b) = segFee ‖v‖ (c/b) := by
  rw [integral_eq_lintegral_of_nonneg_ae (by exact ae_of_all _ fun _ => le_max_right _ _) (by fun_prop),
    nu_call hb _ hc, ENNReal.toReal_ofReal (segFee_nonneg (norm_nonneg _) (by positivity))]

open Classical in
public def cutNu (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] (b : ℝ) (q : ℕ) : Measure E :=
  if q = 0 then nu E b
  else if Nontrivial E then truncMeasure E b q else 0

omit [BorelSpace E] in
@[simp] public theorem cutNu_zero (b) : cutNu E b 0 = nu E b := ite_eq_left rfl

public theorem cutNu_add (hb : 0 < b) (q : ℕ) :
    cutNu E b q + nu E (b/q) = nu E b := by
  by_cases h : q = 0
  · simp [h, nu_zero]
  rw [cutNu, ite_eq_right h]
  cases subsingleton_or_nontrivial E
  · simp [not_nontrivial E, nu_of_subsingleton]
  rw [ite_eq_left (by infer_instance)]
  exact truncMeasure_add hb (Nat.one_le_iff_ne_zero.mpr h)

public theorem cutNu_le (hb : 0 < b) (q : ℕ) : cutNu E b q ≤ nu E b :=
  (le_add_of_nonneg_right (show 0 ≤ nu E (b/q) from bot_le)).trans_eq (cutNu_add hb _)

public theorem cutNu_integral (hb : 0 < b) (q : ℕ) {f : E → ℝ}
    (hf : Integrable f (nu E b)) :
    (∫ z, f z ∂cutNu E b q) =
      (∫ z, f z ∂nu E b) - ∫ z, f z ∂nu E (b/q) := by
  rw [eq_sub_iff_add_eq, ← cutNu_add hb q]
  rw [← cutNu_add hb q, integrable_add_measure] at hf
  rw [integral_add_measure hf.1 hf.2]

public theorem cutNu_segment (hb : 0 < b) (q) (v : E) (hc : 0 < c) :
    (∫ z, max (⟪v, z⟫ - c) 0 ∂cutNu E b q) = psi q ‖v‖ (c/b) := by
  by_cases h : q = 0
  · rw [h, cutNu_zero, psi_null, nu_segment hb v hc]
  rw [cutNu_integral hb q (nu_integrable_call b v hc), psi, ite_eq_right h,
    nu_segment hb _ hc, nu_segment (by positivity) _ hc,
    show c / (b/q) = q * (c/b) by field_simp]

end OAI.NumberTheory.Langlands.Bose

public section
namespace OAI.NumberTheory.Langlands.Bose

open _root_.MeasureTheory Filter Topology Set
open scoped ENNReal RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem nu_calls (b : ℝ) : Calls (nu E b) :=
  fun v _ hc => nu_integrable_call b v hc

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem Calls.down {μ ν : Measure E} (h : Calls μ) (he : ν ≤ μ) : Calls ν :=
  fun v _ hc => (h v hc).mono_measure he

theorem nu_hits {b : ℝ} (hb : 0 < b) :
    Hits (nu E b) (fun v c => segFee ‖v‖ (c/b)) :=
  ⟨nu_calls b, fun v _ hc => nu_segment hb v hc⟩

theorem cutNu_hits {b : ℝ} (hb : 0 < b) (q : ℕ) :
    Hits (cutNu E b q) (fun v c => psi q ‖v‖ (c/b)) :=
  ⟨(nu_calls b).down (cutNu_le hb q), fun v _ hc => cutNu_segment hb q v hc⟩

theorem Calls.integrable_pl {μ : Measure E} (h : Calls μ) {f : E → ℝ} (hf : IsPL f)
    (hz : f =ᶠ[𝓝 0] 0) : Integrable f μ := by
  obtain ⟨K, hK⟩ := hf.exists_lipschitz
  refine h.integrable hf.continuous.measurable hz (C := K) fun z => ?_
  have he := hK.dist_le_mul z 0
  rw [hz.self_of_nhds, Pi.zero_apply, dist_zero_right, dist_zero_right] at he
  exact he.trans (mul_le_mul_of_nonneg_left (by linarith) K.prop)

end OAI.NumberTheory.Langlands.Bose
