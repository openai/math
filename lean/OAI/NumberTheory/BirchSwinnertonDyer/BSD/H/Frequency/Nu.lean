module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Frequency.Lam
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Frequency

open MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace NNReal ENNReal Topology

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
 [NormedAddCommGroup F] [InnerProductSpace ℝ F]
 [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
 {t : ℝ}


/-! Finite-temperature frequencies. -/

def coeff (t : ℝ) (n : ℕ) : ℝ := t / (n+1 : ℝ)
lemma coeff_pos (ht : 0 < t) (n : ℕ) : 0 < coeff t n := by unfold coeff; positivity

def slice (t : ℝ) (n : ℕ) : Measure E := mapOrZero packet (coeff t n • ·)

lemma slice_eq_map (t : ℝ) (n : ℕ) :
    (slice t n : Measure E) = packet.map (coeff t n • ·) :=
  mapOrZero_eq _ _ (by fun_prop)

instance (t : ℝ) (n : ℕ) : IsProbabilityMeasure (slice t n : Measure E) := by
  rw [slice_eq_map]
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

omit [BorelSpace E] in
lemma nu_zero [Subsingleton E] : (nu t : Measure E) = 0 := by
  rw [nu, show {(0:E)} = Set.univ by ext; simp [Subsingleton.elim _ (0:E)], Set.compl_univ, Measure.restrict_empty]

omit [BorelSpace E] in
lemma nu_neg (ht : t ≤ 0) : (nu t : Measure E) = 0 := by
  simp [nu, ENNReal.ofReal_of_nonpos (div_nonpos_of_nonneg_of_nonpos (by norm_num : (0:ℝ) ≤ 2) ht)]

lemma nu_eq [Nontrivial E] : (nu t : Measure E) =
    ENNReal.ofReal (2/t) • Measure.sum (slice t) := by
  rcases le_or_gt t 0 with ht | ht
  · rw [nu_neg ht, ENNReal.ofReal_of_nonpos (div_nonpos_of_nonneg_of_nonpos (by norm_num) ht), zero_smul]
  change (ENNReal.ofReal (2/t) • Measure.sum (slice t)).restrict _ = _
  rw [Measure.restrict_smul, Measure.restrict_eq_self_of_ae_mem]
  apply Measure.ae_sum_iff.mpr
  intro n
  rw [slice_eq_map]
  apply (mem_ae_map_iff (by fun_prop) (measurableSet_singleton 0).compl).mpr
  exact packet_nonzero.mono fun _ h => smul_ne_zero (coeff_pos ht n).ne' h

lemma mp_nu_impl [Nontrivial E] (f : E →ₗᵢ[ℝ] F) (t : ℝ) :
    MeasurePreserving (adj f) (nu t) (nu t) := by
  have : Nontrivial F := f.injective.nontrivial
  refine ⟨by fun_prop, ?_⟩
  rw [nu_eq, nu_eq, Measure.map_smul _ (by fun_prop), Measure.map_sum (by fun_prop)]
  congr 2
  ext1 n
  rw [slice_eq_map, slice_eq_map, ← map_packet f, Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  simp [Function.comp_def]

lemma nu_dilate_impl {c : ℝ} (hc : 0 < c) (t : ℝ) :
    MeasurePreserving (fun x : E => c • x) (nu t)
      (ENNReal.ofReal c • nu (c*t)) := by
  refine ⟨by fun_prop, ?_⟩
  cases subsingleton_or_nontrivial E
  · simp [nu_zero]
  rw [nu_eq, nu_eq, Measure.map_smul _ (by fun_prop), Measure.map_sum (by fun_prop), smul_smul,
    ← ENNReal.ofReal_mul hc.le, show c * (2/(c*t)) = 2/t by field_simp]
  congr 2
  ext1 n
  rw [slice_eq_map, slice_eq_map, Measure.map_map (by fun_prop) (by fun_prop)]
  simp [Function.comp_def, smul_smul, coeff, mul_div_assoc]

lemma nu_infinite [Nontrivial E] (ht : 0 < t) : (nu t : Measure E) Set.univ = ∞ := by
  simp [nu_eq, Measure.sum_apply, ht]

lemma hasSum_nu [Nontrivial E] (ht : 0 < t) {f : E → ℝ}
    (hf : Integrable f (nu t)) (hm : Measurable f) :
    HasSum (fun n => 2/t * ∫ x, f (coeff t n • x) ∂packet)
      (∫ x, f x ∂nu t) := by
  rw [nu_eq, integrable_smul_measure (by positivity) ENNReal.ofReal_ne_top] at hf
  rw [nu_eq, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  refine ((hasSum_integral_measure hf).mul_left (2/t)).congr_fun fun n => ?_
  rw [slice_eq_map, integral_map (by fun_prop) (by fun_prop)]

lemma integrable_sq_nu_impl (t : ℝ) :
    Integrable (fun x : E => ‖x‖^2) (nu t) := by
  cases subsingleton_or_nontrivial E
  · simp [nu_zero]
  rw [nu_eq]
  refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
  apply integrable_sum_measure
  · intro n
    rw [slice_eq_map, integrable_map_measure (by fun_prop) (by fun_prop)]
    simpa only [Function.comp_def, norm_smul, mul_pow]
      using packet_sq.const_mul (‖coeff t n‖^2)
  refine ((((summable_nat_add_iff 1).mpr
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))).mul_left (t^2)).mul_right
      (∫ x : E, ‖x‖^2 ∂packet)).congr fun n => ?_
  rw [slice_eq_map, integral_map (by fun_prop) (by fun_prop)]
  simp [norm_smul, coeff, mul_pow, integral_const_mul, div_eq_mul_inv]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma sq_bound {f : E → ℝ} (hz : ∀ᶠ x in 𝓝 0, f x = 0)
    (hb : ∃ C : ℝ, ∀ x, |f x| ≤ C * (1 + ‖x‖)) :
    ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C * ‖x‖^2 := by
  obtain ⟨C,hC⟩ := hb
  have : 0 ≤ C := le_trans (abs_nonneg _) (by simpa using hC 0)
  obtain ⟨ε,hε,he⟩ := Metric.eventually_nhds_iff.mp hz
  refine ⟨C * ((ε^2)⁻¹ + ε⁻¹), fun x => ?_⟩
  rcases lt_or_ge ‖x‖ ε with hx | hx
  · rw [he (by simpa using hx), norm_zero]
    positivity
  have : 0 < ‖x‖ := lt_of_lt_of_le hε hx
  calc
    _ ≤ C * (1 + ‖x‖) := hC x
    _ = C * ((‖x‖^2)⁻¹ + ‖x‖⁻¹) * ‖x‖^2 := by field_simp
    _ ≤ _ := by gcongr

lemma integrable_nu_of_impl (t : ℝ) {f : E → ℝ}
    (hf : Measurable f) (hz : ∀ᶠ x in 𝓝 0, f x = 0)
    (hb : ∃ C : ℝ, ∀ x, |f x| ≤ C * (1 + ‖x‖)) :
    Integrable f (nu t) := by
  obtain ⟨C,hC⟩ := sq_bound hz hb
  exact ((integrable_sq_nu_impl t).const_mul C).mono' (by fun_prop) (.of_forall hC)

lemma hinge_integrable_impl (a : Pair E) (ha : a.2 < 0) (t : ℝ) :
    Integrable (fun q => max (a.eval q) 0) (nu t) := by
  unfold Pair.eval
  apply integrable_nu_of_impl t (by fun_prop)
  · have h : Continuous a.eval := by unfold Pair.eval; fun_prop
    filter_upwards [h.continuousAt.eventually (gt_mem_nhds (by simpa [Pair.eval] using ha : a.eval 0 < 0))]
      with x hx
    exact max_eq_right hx.le
  refine ⟨‖a.1‖, fun x => ?_⟩
  rw [abs_of_nonneg (le_max_right ..), mul_add, mul_one]
  exact max_le (by linarith [le_of_abs_le (abs_real_inner_le_norm a.1 x), norm_nonneg a.1]) (by positivity)

lemma hinge_formula_impl (a : Pair E) (ha : a.2 < 0) (ht : 0 < t) :
    (∫ q, max (a.eval q) 0 ∂nu t) =
      -‖a.1‖ * Real.log (1 - Real.exp (a.2/(t * ‖a.1‖))) := by
  by_cases h : a.1 = 0
  · simp [Pair.eval, h, ha.le]
  have : Nontrivial E := nontrivial_of_ne _ _ h
  have : 0 < ‖a.1‖ := norm_pos_iff.mpr h
  refine (hasSum_nu ht (hinge_integrable_impl a ha t) (by unfold Pair.eval; fun_prop)).unique ?_
  have e : |Real.exp (a.2 / (t * ‖a.1‖))| < 1 := by
    rw [abs_of_pos (by positivity), Real.exp_lt_one_iff]
    exact div_neg_of_neg_of_pos ha (by positivity)
  rw [neg_mul, neg_mul_eq_mul_neg]
  refine ((Real.hasSum_pow_div_log_of_abs_lt_one e).mul_left _).congr_fun fun n => ?_
  obtain ⟨f,hf⟩ := project_vec h
  have hc := coeff_pos ht n
  let b := -a.2 / (coeff t n * ‖a.1‖)
  have hb : 0 ≤ b := div_nonneg (neg_nonneg.mpr ha.le) (by positivity)
  have H (x) : max (a.eval (coeff t n • x)) 0 =
      (coeff t n * ‖a.1‖) * max (adj f x - b) 0 := by
    rw [mul_max_of_nonneg _ _ (by positivity), mul_zero, Pair.eval, real_inner_smul_right, hf]
    congr 1
    unfold b
    field_simp
    ring
  have H' := packet_tail hb
  rw [← map_packet f, integral_map (by fun_prop) (by fun_prop)] at H'
  simp_rw [H]
  rw [integral_const_mul, H', ← Real.exp_nat_mul,
    show ((n+1:ℕ):ℝ) * (a.2 / (t * ‖a.1‖)) = -b by
      unfold b coeff
      push_cast
      field_simp]
  unfold coeff
  field_simp

lemma density_sum {X : Type} [MeasurableSpace X] {μ : Measure X}
    {c : ℝ} (hc : 0 ≤ c) {d : ℕ → X → ℝ} {w : X → ℝ}
    (hm : ∀ n, Measurable (d n))
    (h : ∀ᵐ x ∂μ, (∀ n, 0 ≤ d n x) ∧ HasSum (fun n => c * d n x) (w x)) :
    ENNReal.ofReal c • Measure.sum (fun n =>
      μ.withDensity (fun x => ENNReal.ofReal (d n x))) =
    μ.withDensity (fun x => ENNReal.ofReal (w x)) := by
  let f (n) (x) := ENNReal.ofReal (d n x)
  have hf (n) : Measurable (f n) := (hm n).ennreal_ofReal
  rw [← withDensity_tsum hf, ← withDensity_smul]
  · refine withDensity_congr_ae ?_
    filter_upwards [h] with x hx
    rw [Pi.smul_apply, smul_eq_mul, ENNReal.tsum_apply,
      ← hx.2.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ => mul_nonneg hc (hx.1 _)) hx.2.summable]
    simp_rw [ENNReal.ofReal_mul hc, ENNReal.tsum_mul_left]
    rfl
  rw [show (∑' n, f n) = fun x => ∑' n, f n x from funext fun x => ENNReal.tsum_apply]
  exact Measurable.tsum hf

lemma sq_sinh_abs (x c : ℝ) :
    (c * Real.sinh (x/c))^2 = (c * Real.sinh (|x|/c))^2 := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]
  rw [abs_of_nonpos h, neg_div, Real.sinh_neg, mul_neg, even_two.neg_pow]

lemma sinh_geom (y t : ℝ) :
    let q := Real.exp (-y + -y)
    1 / (2*t*Real.sinh y)^2 = 1/t^2 * (q/(1-q)^2) := by
  dsimp only
  have h : 1 - Real.exp (-y + -y) = Real.exp (-y) * (2 * Real.sinh y) := by
    rw [Real.exp_add, Real.sinh_eq, Real.exp_neg]
    field_simp
  rw [h, Real.exp_add, ← pow_two, mul_pow (Real.exp (-y)),
      div_mul_eq_div_div, div_self (by positivity)]
  simp only [mul_pow, div_eq_mul_inv, mul_inv_rev]
  ring

lemma nu_real_impl (ht : 0 < t) :
    (nu t : Measure ℝ) = volume.withDensity
        (fun x => ENNReal.ofReal (1/(2*t*Real.sinh (x/(2*t)))^2)) := by
  let d (n) (x : ℝ) := (coeff t n)⁻¹ * (Real.exp (-((coeff t n)⁻¹*|x|))/2)
  have hs : slice t = fun n => volume.withDensity (fun x => ENNReal.ofReal (d n x)) := by
    funext n
    rw [slice_eq_map, packet_real, density_scale (by fun_prop) (coeff_pos ht n)]
    simp [d, abs_mul, abs_of_pos (coeff_pos ht n)]
  rw [nu_eq, hs]
  apply density_sum (by positivity) (fun _ => by unfold d; fun_prop)
  filter_upwards [volume.ae_ne 0] with x hx
  constructor
  · intro n
    have := coeff_pos ht n
    unfold d; positivity
  rw [sq_sinh_abs]
  set y := |x|/(2*t)
  have hy : 0 < y := by unfold y; positivity
  let q := Real.exp (-y + -y)
  have hq : ‖q‖ < 1 := by
    unfold q
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
    linarith
  have hs : HasSum (fun n : ℕ => ((n+1 : ℕ):ℝ) * q^(n+1)) (q/(1-q)^2) := by
    apply (hasSum_nat_add_iff (f := fun n : ℕ => n * q^n) 1).mpr
    simpa using hasSum_coe_mul_geometric_of_norm_lt_one hq
  rw [sinh_geom y t]
  refine (hs.mul_left (1/t^2)).congr_fun fun n => ?_
  unfold d q
  rw [← Real.exp_nat_mul,
    show ((n+1:ℕ):ℝ) * (-y + -y) = -((coeff t n)⁻¹ * |x|) by
      unfold coeff y; push_cast; field_simp; ring]
  unfold coeff; push_cast; field_simp

lemma nu_real_le_impl (t : ℝ) : (nu t : Measure ℝ) ≤ Lam := by
  rcases le_or_gt t 0 with ht | ht
  · rw [nu_neg ht]; exact bot_le
  rw [nu_real_impl ht, Lam_real_impl]
  apply withDensity_mono
  filter_upwards [volume.ae_ne 0] with x hx
  refine ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le (by positivity) ?_)
  rw [sq_sinh_abs, ← sq_abs x]
  gcongr
  rw [← div_le_iff₀' (by positivity)]
  exact Real.self_le_sinh_iff.mpr (by positivity)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Frequency
