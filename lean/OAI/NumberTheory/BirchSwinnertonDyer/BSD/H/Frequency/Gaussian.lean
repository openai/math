module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.FrequencyDefs
import Mathlib.Probability.Distributions.Gaussian.Fernique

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

/-! Gaussian facts, including gwidth. The helper lemmas are in the `Frequency` namespace. -/

lemma map_adj (f : E →ₗᵢ[ℝ] F) :
    (stdGaussian F).map (adj f) = stdGaussian E := by
  apply Measure.ext_of_charFun
  ext u
  rw [charFun_apply, integral_map (by fun_prop) (by fun_prop)]
  simp_rw [real_inner_comm _ (adj f _), inner_adj, real_inner_comm _ (f u), ← charFun_apply]
  rw [charFun_stdGaussian, charFun_stdGaussian, LinearIsometry.norm_map]

section
variable {X Y : Type} [MeasurableSpace X] {μ : Measure X}

lemma int_of_ne [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : X → Y}
    (h : ∫ x, f x ∂μ ≠ 0) : Integrable f μ :=
  by_contra fun hh => h (integral_undef hh)

lemma density_int [NormedAddCommGroup Y] [NormedSpace ℝ Y] {d : X → ℝ}
    (hd : Measurable d) (hd0 : 0 ≤ᵐ[μ] d) (f : X → Y) :
    (∫ x, f x ∂μ.withDensity fun x => ENNReal.ofReal (d x)) = ∫ x, d x • f x ∂μ := by
  rw [integral_withDensity_eq_integral_toReal_smul hd.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [hd0] with x hx
  simp [ENNReal.toReal_ofReal hx]

lemma density_ae {d : X → ℝ} (hd : Measurable d)
    (hd0 : ∀ᵐ x ∂μ, 0 < d x) :
    ae (μ.withDensity fun x => ENNReal.ofReal (d x)) = ae μ := by
  refine Filter.ext fun s => (ae_withDensity_iff hd.ennreal_ofReal
    (p := (· ∈ s))).trans ?_
  refine eventually_congr ?_
  filter_upwards [hd0] with x hx
  simp [hx]
  rfl

end

variable (E) in
/-- Gaussian normalization. -/
def zed : ℝ := (Real.pi / (1/2)) ^ ((Module.finrank ℝ E : ℝ) / 2)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma zed_pos : 0 < zed E := by unfold zed; positivity

lemma zed_real : zed ℝ = Real.sqrt (2 * Real.pi) := by
  simp [zed, Real.sqrt_eq_rpow, mul_comm]

lemma gaussian :
    stdGaussian E = volume.withDensity (fun x => ENNReal.ofReal
      ((zed E)⁻¹ * Real.exp (-(1/2) * ‖x‖^2))) := by
  have hz : 0 < zed E := zed_pos
  have h : Integrable (fun x : E => Real.exp (-(1/2) * ‖x‖^2)) volume := by
    apply int_of_ne
    rw [GaussianFourier.integral_rexp_neg_mul_sq_norm (by norm_num)]
    exact hz.ne'
  have := isFiniteMeasure_withDensity_ofReal (h.const_mul (zed E)⁻¹).2
  symm
  apply Measure.ext_of_charFun
  funext u
  rw [charFun_apply, density_int (by fun_prop)
    (.of_forall fun x => by change (0:ℝ) ≤ _; positivity), charFun_stdGaussian]
  simp_rw [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_inv, mul_assoc,
    Complex.ofReal_exp, ← Complex.exp_add, real_inner_comm u, integral_const_mul]
  push_cast
  simp_rw [mul_comm _ Complex.I]
  have hz' : (zed E : ℂ) = _ := Complex.ofReal_cpow
    (show 0 ≤ Real.pi / (1/2) by positivity) ((Module.finrank ℝ E : ℝ) / 2)
  push_cast at hz'
  rw [GaussianFourier.integral_cexp_neg_mul_sq_norm_add (by norm_num),
    ← hz', inv_mul_cancel_left₀ (by exact_mod_cast hz.ne'), Complex.I_sq]
  congr 1
  ring

lemma gauss_ae : ae (stdGaussian E) = ae volume := by
  rw [gaussian]
  have hz : 0 < zed E := zed_pos
  exact density_ae (by fun_prop) (.of_forall fun _ => by positivity)

lemma gauss_sq : Integrable (fun x : E => ‖x‖^2) (stdGaussian E) :=
  MemLp.integrable_norm_pow (by push_cast; exact IsGaussian.memLp_two_id) (by decide)

lemma gauss_norm : Integrable (‖·‖) (stdGaussian E) := IsGaussian.integrable_fun_id.norm

omit [MeasurableSpace E] [BorelSpace E] in
lemma bound_hom {f : E → ℝ} (hf : Continuous f)
    (hh : ∀ (c : ℝ) x, 0 ≤ c → f (c • x) = c * f x) :
    ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C * ‖x‖ := by
  obtain ⟨C,hC⟩ := (isCompact_sphere (0:E) 1).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨C,fun x => ?_⟩
  by_cases hx : x = 0
  · subst x
    simp [show f 0 = 0 by simpa using hh 0 0 le_rfl]
  have hx' := norm_pos_iff.mpr hx
  have H := hC (‖x‖⁻¹ • x) (by simp [norm_smul, hx'.ne'])
  rw [hh _ _ (by positivity), norm_mul, norm_inv, norm_norm] at H
  rwa [inv_mul_le_iff₀ hx', mul_comm _ C] at H

lemma int_hom {f : E → ℝ} (hf : Continuous f)
    (hh : ∀ (c : ℝ) x, 0 ≤ c → f (c • x) = c * f x) :
    Integrable f (stdGaussian E) := by
  obtain ⟨C,hC⟩ := bound_hom hf hh
  exact (gauss_norm.const_mul C).mono' hf.aestronglyMeasurable (.of_forall hC)

lemma int_lin (x : E) : Integrable (fun q => ⟪x,q⟫) (stdGaussian E) :=
  int_hom (by fun_prop) (fun _ _ _ => real_inner_smul_right ..)

lemma lin_mean (x : E) : (∫ q, ⟪x,q⟫ ∂stdGaussian E) = 0 := by
  rw [integral_inner IsGaussian.integrable_fun_id, integral_id_stdGaussian, inner_zero_right]

lemma int_support {s : Finset E} (hs : s.Nonempty) :
    Integrable (fun q => s.sup' hs (⟪·,q⟫)) (stdGaussian E) := by
  refine int_hom (by fun_prop) fun c x hc => ?_
  simp_rw [real_inner_smul_right]
  exact (Finset.apply_sup'_eq_sup'_comp hs (c * ·) (fun _ _ => mul_max_of_nonneg _ _ hc)).symm

lemma gwidth_nonneg_impl (s : Finset E) : 0 ≤ gwidth s := by
  rw [gwidth_eq]
  split
  case isTrue hs =>
    obtain ⟨x,hx⟩ := hs
    apply mul_nonneg (by positivity)
    rw [← lin_mean x]
    exact integral_mono (int_lin x) (int_support _) (fun q => Finset.le_sup' (⟪·,q⟫) hx)
  exact le_rfl

lemma gwidth_image_impl [DecidableEq F] (s : Finset E) (f : E →ₗᵢ[ℝ] F) :
    gwidth (s.image f) = gwidth s := by
  simp_rw [gwidth_eq]
  simp only [Finset.image_nonempty]
  split
  · simp_rw [Finset.sup'_image, Function.comp_def, ← inner_adj]
    rw [← map_adj f, integral_map (by fun_prop) (Continuous.aestronglyMeasurable (by fun_prop))]
  exact rfl

lemma rg_int {b : ℝ} (hb : 0 < b) :
    (∫ r : ℝ in Set.Ioi 0, r * Real.exp (-b * r^2)) = (2*b)⁻¹ := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  push_cast
  exact integral_mul_cexp_neg_mul_sq (by simpa)

lemma real_part : (∫ r : ℝ, max r 0 ∂stdGaussian ℝ) = (zed ℝ)⁻¹ := by
  have hz : 0 < zed ℝ := zed_pos
  rw [gaussian, density_int (by fun_prop)
    (.of_forall fun _ => by change (0:ℝ) ≤ _; positivity)]
  simp_rw [smul_eq_mul, mul_assoc, Real.norm_eq_abs, sq_abs]
  rw [integral_const_mul]
  refine (congrArg ((zed ℝ)⁻¹ * ·) ?_).trans (mul_one _)
  convert! rg_int (show 0 < (1/2:ℝ) by norm_num) using 1
  · rw [← integral_indicator measurableSet_Ioi]
    congr 1
    ext r
    cases lt_or_ge 0 r <;> simp [*, mul_comm]
    exact le_of_lt (by assumption)
  norm_num

omit [MeasurableSpace E] [BorelSpace E] in
lemma project_vec {x : E} (hx : x ≠ 0) :
    ∃ f : ℝ →ₗᵢ[ℝ] E, ∀ q, ⟪x,q⟫ = ‖x‖ * adj f q := by
  refine ⟨rayIso (e := ‖x‖⁻¹ • x) (by simp [norm_smul, hx]), fun q => ?_⟩
  simp [real_inner_smul_left, hx]

lemma pos_part (x : E) :
    (∫ q, max ⟪x,q⟫ 0 ∂stdGaussian E) = ‖x‖ * (zed ℝ)⁻¹ := by
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨f,hf⟩ := project_vec hx
  rw [← real_part, ← map_adj f, integral_map (by fun_prop) (by fun_prop), ← integral_const_mul]
  simp_rw [hf, mul_max_of_nonneg _ _ (norm_nonneg _), mul_zero]

lemma gauss_ae_ne {x : E} (hx : x ≠ 0) : ∀ᵐ q ∂stdGaussian E, ⟪x,q⟫ ≠ 0 := by
  obtain ⟨f,hf⟩ := project_vec hx
  have : ∀ᵐ q ∂(stdGaussian E).map (adj f), q ≠ 0 := by
    rw [map_adj, gauss_ae]
    simp [ae_iff]
  filter_upwards [ae_of_ae_map (by fun_prop) this] with q hq
  exact hf q ▸ mul_ne_zero (norm_ne_zero_iff.mpr hx) hq

lemma gwidth_pair_impl [DecidableEq E] (x y : E) :
    gwidth {x,y} = dist x y := by
  have H (q : E) : max ⟪x,q⟫ ⟪y,q⟫ = max ⟪x-y,q⟫ 0 + ⟪y,q⟫ := by
    simp [inner_sub_left, ← max_add_add_right]
  rw [gwidth_eq, _root_.dite_eq_left (by simp)]
  simp only [Finset.sup'_insert (Finset.singleton_nonempty y), Finset.sup'_singleton, H]
  rw [integral_add _ (int_lin _), pos_part,
    lin_mean, add_zero, dist_eq_norm, ← zed_real]
  field_simp [zed_pos.ne']
  exact (int_lin _).sup (integrable_zero ..)

/-! Rayleigh moments -/

lemma gauss_pos_int (n : ℕ) :
    IntegrableOn (fun r : ℝ => r ^ n * Real.exp (-(1/2) * r^2)) (Set.Ioi 0) := by
  simpa using integrableOn_rpow_mul_exp_neg_mul_sq (show 0 < (1/2 : ℝ) by norm_num)
    (show -(1:ℝ) < n by exact (by norm_num : (-1:ℝ) < 0).trans_le (by positivity))

lemma rg_mean :
    (∫ r : ℝ in Set.Ioi 0, r^2 * Real.exp (-(1/2) * r^2)) = zed ℝ / 2 := by
  rw [eq_div_iff (by norm_num), mul_comm, ← integral_comp_abs]
  simp_rw [sq_abs]
  have h : (∫ r : ℝ, r^2 ∂stdGaussian ℝ) = 1 := by
    have := variance_dual_stdGaussian (ContinuousLinearMap.id ℝ ℝ)
    rw [variance_eq_integral (by fun_prop), integral_strongDual_stdGaussian] at this
    simpa using this
  have hz : 0 < zed ℝ := zed_pos
  rw [gaussian, density_int (by fun_prop)
    (.of_forall fun _ => by change (0:ℝ) ≤ _; positivity)] at h
  simp_rw [smul_eq_mul, mul_assoc, Real.norm_eq_abs, sq_abs, mul_comm (Real.exp _),
    integral_const_mul, inv_mul_eq_one₀ hz.ne'] at h
  exact h.symm

abbrev posVol : Measure ℝ := volume.restrict (Set.Ioi 0)

lemma posVol_ae : ∀ᵐ r ∂posVol, 0 < r := ae_restrict_mem measurableSet_Ioi

lemma ray_eq : ray = posVol.withDensity (fun r =>
    ENNReal.ofReal (r * Real.exp (-(1/2) * r^2))) := by
  simp_rw [ray, show ∀ r : ℝ, -(r^2/2) = -(1/2)*r^2 from fun _ => by ring]

instance ray_prob : IsProbabilityMeasure ray := by
  constructor
  rw [ray_eq, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal
      (integrable_mul_exp_neg_mul_sq (by norm_num)).integrableOn
      (posVol_ae.mono fun r hr => mul_nonneg hr.le (Real.exp_pos _).le)]
  rw [rg_int (by norm_num)]
  norm_num

lemma ray_ae : ∀ᵐ r ∂ray, 0 < r :=
  (withDensity_absolutelyContinuous _ _).ae_le posVol_ae

lemma ray_int {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : ℝ → V) :
    (∫ r, f r ∂ray) = ∫ r : ℝ in Set.Ioi 0, (r * Real.exp (-(1/2) * r^2)) • f r := by
  rw [ray_eq]
  exact density_int (by fun_prop) (posVol_ae.mono fun r hr =>
    mul_nonneg hr.le (Real.exp_pos _).le) _

lemma ray_mean : (∫ r, r ∂ray) = zed ℝ / 2 := by
  rw [ray_int, ← rg_mean]
  congr 1
  ext r
  rw [smul_eq_mul]
  ring

lemma ray_first : Integrable (fun r => r) ray :=
  int_of_ne (ray_mean ▸ div_ne_zero zed_pos.ne' (by norm_num))

lemma ray_sq : Integrable (fun r => r^2) ray := by
  rw [ray_eq, integrable_withDensity_iff_integrable_smul₀' (by fun_prop)
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine Integrable.congr (gauss_pos_int 3) ?_
  filter_upwards [posVol_ae] with r hr
  rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  ring

/-! Packet -/

instance packet_prob : IsProbabilityMeasure (packet : Measure E) := by
  rw [packet_eq_map]
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

lemma packet_sq : Integrable (fun x : E => ‖x‖^2) packet := by
  rw [packet_eq_map, integrable_map_measure (by fun_prop) (by fun_prop)]
  simp_rw [Function.comp_def, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  exact ray_sq.mul_prod gauss_sq

lemma packet_hom {f : E → ℝ} (hf : Continuous f)
    (hh : ∀ (c : ℝ) x, 0 ≤ c → f (c • x) = c * f x) :
    (∫ q, f q ∂packet) = zed ℝ / 2 * ∫ q, f q ∂stdGaussian E := by
  rw [packet_eq_map, integral_map (by fun_prop) (by fun_prop),
    ← ray_mean, ← integral_prod_mul]
  apply integral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ray_ae] with z hz
  exact hh _ _ hz.le

lemma packet_char (u : E) :
    charFun packet u = (1+(‖u‖:ℂ)^2)⁻¹ := by
  rw [charFun_apply, packet_eq_map, integral_map (by fun_prop) (by fun_prop),
    integral_prod _ ((integrable_const (1:ℝ)).mono' (by fun_prop)
      (.of_forall fun _ => (Complex.norm_exp_ofReal_mul_I _).le))]
  simp_rw [real_inner_smul_left, ← real_inner_smul_right, ← charFun_apply,
    charFun_stdGaussian, norm_smul, Complex.ofReal_mul, mul_pow,
    ← Complex.ofReal_pow, Real.norm_eq_abs, sq_abs]
  rw [ray_int]
  let b := (1+‖u‖^2)/2
  convert! integral_mul_cexp_neg_mul_sq
    (show 0 < (b:ℂ).re by rw [Complex.ofReal_re]; unfold b; positivity) using 1
  · congr 1
    ext r
    simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_exp,
      mul_assoc, ← Complex.exp_add]
    congr 2
    unfold b
    push_cast
    ring
  · unfold b
    push_cast
    ring

lemma packet_real : (packet : Measure ℝ) =
    volume.withDensity (fun x => ENNReal.ofReal (Real.exp (-|x|)/2)) := by
  have hi : Integrable (fun x : ℝ => Real.exp (-|x|)) volume := by
    apply int_of_ne
    rw [integral_comp_abs (f := fun x => Real.exp (-x)), integral_exp_neg_Ioi]
    positivity
  have := isFiniteMeasure_withDensity_ofReal (hi.div_const 2).2
  apply Measure.ext_of_charFun
  funext u
  rw [packet_char, Real.norm_eq_abs, ← Complex.ofReal_pow, sq_abs, Complex.ofReal_pow,
    charFun_apply, density_int (by fun_prop)
      (.of_forall fun _ => by change (0:ℝ) ≤ _; positivity)]
  simp_rw [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_ofNat,
    div_mul_eq_mul_div, integral_div]
  rw [← integral_add_compl (measurableSet_Ioi (a := 0)) (hi.mono' (by fun_prop)
    (.of_forall fun x => by simp [Complex.norm_exp])),
    Set.compl_Ioi]
  simp_rw [Complex.ofReal_exp, ← Complex.exp_add, Real.inner_apply]
  let a := -1 + u * Complex.I
  let b := 1 + u * Complex.I
  have ha : a.re < 0 := by simp [a]
  have hb : 0 < b.re := by simp [b]
  symm
  trans ((∫ x : ℝ in Set.Ioi 0, Complex.exp (a*x)) +
    (∫ x : ℝ in Set.Iic 0, Complex.exp (b*x))) / 2
  · congr 2
    · apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      simp only [abs_of_pos (show 0 < x from hx)]
      unfold a
      push_cast
      ring_nf
    · apply setIntegral_congr_fun measurableSet_Iic
      intro x hx
      simp only [abs_of_nonpos (show x ≤ 0 from hx)]
      unfold b
      push_cast
      ring_nf
  rw [integral_exp_mul_complex_Ioi ha, integral_exp_mul_complex_Iic hb,
    Complex.ofReal_zero, mul_zero, mul_zero, Complex.exp_zero]
  have ha0 : a ≠ 0 := by intro h; simp [h] at ha
  have hb0 : b ≠ 0 := by intro h; simp [h] at hb
  rw [show 1+(u:ℂ)^2 = -(a*b) by
    unfold a b; linear_combination (u:ℂ)^2 * Complex.I_sq]
  field_simp
  unfold a b
  ring

lemma map_packet (f : E →ₗᵢ[ℝ] F) : packet.map (adj f) = packet := by
  apply Measure.ext_of_charFun
  ext u
  rw [charFun_apply, integral_map (by fun_prop) (by fun_prop)]
  simp_rw [real_inner_comm _ (adj f _), inner_adj, real_inner_comm _ (f u), ← charFun_apply]
  rw [packet_char, packet_char, LinearIsometry.norm_map]

lemma packet_tail {a : ℝ} (ha : 0 ≤ a) :
    (∫ x, max (x-a) 0 ∂packet) = Real.exp (-a)/2 := by
  trans Real.exp (-a) * ∫ x : ℝ, max x 0 ∂packet
  · have hp := @density_int ℝ ℝ _ volume _ _ (fun x => Real.exp (-|x|) / 2)
      (by fun_prop) (.of_forall fun _ => by change (0:ℝ) ≤ _; positivity)
    rw [packet_real, hp, hp, ← integral_add_right_eq_self _ a, ← integral_const_mul]
    simp only [smul_eq_mul, add_sub_cancel_right]
    congr 1
    ext x
    rcases le_total x 0 with h|h
    · simp [h]
    rw [abs_of_nonneg h, abs_of_nonneg (add_nonneg h ha), neg_add, Real.exp_add]
    ring
  · rw [packet_hom (by fun_prop) (fun c x hc => by
      rw [mul_max_of_nonneg _ _ hc, mul_zero, smul_eq_mul]), real_part]
    field_simp [zed_pos.ne']

lemma gauss_ae_nonzero [Nontrivial E] : ∀ᵐ x ∂stdGaussian E, x ≠ 0 := by
  rw [gauss_ae]
  simp [ae_iff]

lemma packet_nonzero [Nontrivial E] : ∀ᵐ x : E ∂packet, x ≠ 0 := by
  rw [packet_eq_map, ae_map_iff (by fun_prop) (by exact (measurableSet_singleton 0).compl)]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ray_ae,
    Measure.quasiMeasurePreserving_snd.ae gauss_ae_nonzero] with z hf hs
  exact smul_ne_zero hf.ne' hs

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Frequency
