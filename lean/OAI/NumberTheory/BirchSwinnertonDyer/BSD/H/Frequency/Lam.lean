module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Frequency.Gaussian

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

/-! Λ facts: projections, scaling, density and shells. -/

/-- Mixing space, inverse dilation parameter then Gaussian point. -/
abbrev space : Measure (ℝ × E) := posVol.prod coordinateGaussian

lemma space_eq : (space : Measure (ℝ × E)) = posVol.prod (stdGaussian E) :=
  congrArg posVol.prod coordinateGaussian_eq

/-- Projection from mixing space. -/
abbrev emit (p : ℝ × E) : E := p.1⁻¹ • p.2

omit [BorelSpace E] in
lemma Lam_zero [Subsingleton E] : (Lam : Measure E) = 0 := by
  rw [Lam, show {(0:E)} = Set.univ by ext; simp [Subsingleton.elim _ (0:E)], Set.compl_univ, Measure.restrict_empty]

lemma Lam_eq [Nontrivial E] : (Lam : Measure E) =
    ENNReal.ofReal (zed ℝ) • space.map emit := by
  rw [Lam_eq_restrict, space_eq, zed_real, Measure.restrict_smul, Measure.restrict_eq_self_of_ae_mem]
  apply (mem_ae_map_iff (by fun_prop) (measurableSet_singleton 0).compl).mpr
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae posVol_ae,
    Measure.quasiMeasurePreserving_snd.ae gauss_ae_nonzero] with z hf hs
  exact smul_ne_zero (inv_ne_zero hf.ne') hs

lemma mp_Lam_impl [Nontrivial E] (f : E →ₗᵢ[ℝ] F) :
    MeasurePreserving (adj f) Lam Lam := by
  have : Nontrivial F := f.injective.nontrivial
  refine ⟨by fun_prop, ?_⟩
  rw [Lam_eq, Lam_eq, Measure.map_smul _ (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  have H : space.map (Prod.map id (adj f)) = space := by
    simp only [space_eq]
    rw [← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop), map_adj, Measure.map_id]
  rw [← H, Measure.map_map (by fun_prop) (by fun_prop)]
  simp [Function.comp_def, emit]

lemma density_scale {d : E → ℝ} (hd : Measurable d) {a : ℝ} (ha : 0 < a) :
    (volume.withDensity (fun x => ENNReal.ofReal (d x))).map (a • ·) =
      volume.withDensity (fun x => ENNReal.ofReal ((a⁻¹)^Module.finrank ℝ E * d (a⁻¹ • x))) := by
  ext s hs
  rw [Measure.map_apply (by fun_prop) hs,
    withDensity_apply _ (hs.preimage (by fun_prop)), withDensity_apply _ hs]
  have H := setLIntegral_map (μ := volume) (g := (a • ·)) hs
    (f := fun x => ENNReal.ofReal (d (a⁻¹ • x))) (by fun_prop) (by fun_prop)
  simp only [inv_smul_smul₀ ha.ne'] at H
  rw [← H, Measure.map_addHaar_smul _ ha.ne', setLIntegral_smul_measure,
    smul_eq_mul, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, abs_of_pos (by positivity)]
  simp_rw [ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr ha.le) _), inv_pow]

variable (E) in
def rho : ℝ :=
  zed ℝ * ((zed E)⁻¹ * ∫ r : ℝ in Set.Ioi 0,
    r^Module.finrank ℝ E * Real.exp (-(1/2)*r^2))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma rho_pos : 0 < rho E := by
  unfold rho
  refine mul_pos zed_pos (mul_pos (inv_pos.mpr zed_pos)
    ((integral_pos_iff_support_of_nonneg_ae ?_ (gauss_pos_int _)).mpr ?_))
  · filter_upwards [posVol_ae] with r hr
    exact mul_nonneg (by positivity) (Real.exp_pos _).le
  · refine lt_of_lt_of_le (b := (volume.restrict (Set.Ioi 0)) (Set.Ioi (0:ℝ))) (by simp)
      (measure_mono fun r hr => ?_)
    have : 0 < r := hr
    exact Function.mem_support.mpr (by positivity)

lemma posVol_scale {c : ℝ} (hc : 0 < c) :
    posVol.map (c * ·) = ENNReal.ofReal c⁻¹ • posVol := by
  have he : (c * ·) ⁻¹' Set.Ioi 0 = Set.Ioi 0 := by ext; simp [hc]
  have H := Measure.restrict_map (μ := volume) (f := (c * ·)) (by fun_prop)
    (measurableSet_Ioi (a := 0))
  rw [he] at H
  rw [posVol, ← H, show (c * ·) = (c • ·) from rfl, Measure.map_addHaar_smul _ hc.ne',
    Measure.restrict_smul]
  simp [abs_of_pos hc]

lemma scale_pos {c : ℝ} (hc : 0 < c) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ r, f r ∂posVol) = ENNReal.ofReal c * ∫⁻ r, f (c*r) ∂posVol := by
  symm
  rw [← lintegral_map hf (by fun_prop), posVol_scale hc, lintegral_smul_measure,
    smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul hc.le, mul_inv_cancel₀ hc.ne',
    ENNReal.ofReal_one, one_mul]

lemma Lam_density_eq :
    Lam = volume.withDensity (fun x : E =>
      ENNReal.ofReal (rho E / ‖x‖^(Module.finrank ℝ E + 1))) := by
  cases subsingleton_or_nontrivial E
  · rw [Lam_zero]
    simp [Subsingleton.elim _ (0:E)]
  ext s hs
  rw [Lam_eq, space_eq, Measure.smul_apply, Measure.map_apply (by fun_prop) hs,
    Measure.prod_apply (hs.preimage (by fun_prop)), withDensity_apply _ hs, smul_eq_mul]
  let d := Module.finrank ℝ E
  let g (y : ℝ) (x : E) := y^d * ((zed E)⁻¹ * Real.exp (-(1/2)*‖y • x‖^2))
  trans ENNReal.ofReal (zed ℝ) * ∫⁻ y, ∫⁻ x in s, ENNReal.ofReal (g y x) ∂volume ∂posVol
  · congr 1
    apply lintegral_congr_ae
    filter_upwards [posVol_ae] with y hy
    change stdGaussian E ((y⁻¹ • ·) ⁻¹' s) = _
    rw [← Measure.map_apply (by fun_prop) hs, gaussian,
      density_scale (by fun_prop) (inv_pos.mpr hy), inv_inv, withDensity_apply _ hs]
  rw [lintegral_lintegral_swap (by unfold Function.uncurry g; fun_prop),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr_ae
  apply ae_restrict_of_ae
  have hz : 0 < zed E := zed_pos
  have hz' : 0 < zed ℝ := zed_pos
  filter_upwards [show ∀ᵐ x : E, x ≠ 0 by simp [ae_iff]] with x hx
  have hp := norm_pos_iff.mpr hx
  rw [scale_pos (inv_pos.mpr hp) (by unfold g; fun_prop)]
  have hg (r : ℝ) : g (‖x‖⁻¹*r) x =
      (‖x‖⁻¹ ^ d * (zed E)⁻¹) * (r^d * Real.exp (-(1/2)*r^2)) := by
    unfold g
    rw [norm_smul, mul_pow _ ‖x‖, Real.norm_eq_abs, sq_abs, ← mul_pow,
      show ‖x‖⁻¹ * r * ‖x‖ = r by field_simp]
    ring
  simp_rw [hg, ENNReal.ofReal_mul (show 0 ≤ ‖x‖⁻¹ ^ d * (zed E)⁻¹ by positivity)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← ofReal_integral_eq_lintegral_ofReal (gauss_pos_int d)
      (posVol_ae.mono fun r hr => mul_nonneg (pow_nonneg hr.le _) (Real.exp_pos _).le),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul hz'.le, rho]
  dsimp [d]
  ring_nf

lemma Lam_density_impl :
    ∃ c : ℝ, 0 < c ∧
      Lam = volume.withDensity (fun x : E =>
        ENNReal.ofReal (c / ‖x‖ ^ (Module.finrank ℝ E + 1))) :=
  ⟨_, rho_pos, Lam_density_eq⟩

lemma Lam_real_impl :
    (Lam : Measure ℝ) = volume.withDensity (fun x => ENNReal.ofReal (1/x^2)) := by
  have h : rho ℝ = 1 := by
    simp [rho, zed_pos.ne']
    simpa using rg_int (show 0 < (1/2:ℝ) by norm_num)
  rw [Lam_density_eq]
  simp [h]

lemma ae_Lam_impl [Nontrivial E] : ae (Lam : Measure E) = ae volume := by
  rw [Lam_density_eq]
  apply density_ae (by fun_prop)
  filter_upwards [show ∀ᵐ x : E, x ≠ 0 by simp [ae_iff]] with x hx
  exact div_pos rho_pos (by positivity)

lemma Lam_dilate_impl {c : ℝ} (hc : 0 < c) :
    MeasurePreserving (fun x : E => c • x) Lam (ENNReal.ofReal c • Lam) := by
  refine ⟨by fun_prop, ?_⟩
  rw [Lam_density_eq, density_scale (by fun_prop) hc]
  ext s hs
  rw [Measure.smul_apply, withDensity_apply _ hs, withDensity_apply _ hs,
    smul_eq_mul, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  ext x
  rw [← ENNReal.ofReal_mul hc.le, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hc), mul_pow, inv_pow]
  congr 1
  rw [inv_pow, pow_succ c]
  field_simp

lemma Lam_finite_impl {s : Set E} (h : sᶜ ∈ 𝓝 0) : Lam s < ∞ := by
  cases subsingleton_or_nontrivial E
  · simp [Lam_zero]
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp h
  refine lt_of_le_of_lt (measure_mono (Set.subset_compl_comm.mp he)) ?_
  have ms := (measurableSet_ball (x := (0:E)) (ε := ε)).compl
  rw [Lam_eq, space_eq, Measure.smul_apply, Measure.map_apply (by fun_prop) ms,
    Measure.prod_apply_symm (ms.preimage (by fun_prop)), smul_eq_mul]
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
  apply lt_of_le_of_lt _ ((gauss_norm (E := E)).div_const ε).lintegral_lt_top
  apply lintegral_mono
  intro x
  dsimp [posVol]
  rw [Measure.restrict_apply' measurableSet_Ioi]
  apply le_trans (b := volume (Set.Ioc 0 (‖x‖/ε))) (measure_mono ?_)
  · simp
  rintro r ⟨hr, hr0 : 0 < r⟩
  simp [emit, norm_smul, abs_of_pos hr0] at hr
  refine ⟨hr0, (le_div_iff₀ hε).mpr ?_⟩
  exact (le_inv_mul_iff₀ hr0).mp hr

abbrev shell (a b : ℝ) (e : E) : Set E :=
  {q | |⟪e,q⟫| ∈ Set.Ioc a b}

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
lemma shell_slice {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {e q : E} (hq : ⟪e,q⟫ ≠ 0)
    {f : E → ℝ} (hh : ∀ (c : ℝ) x, 0 ≤ c → f (c • x) = c * f x) :
    let g := fun y => (shell a b e).indicator f (emit (y,q))
    Integrable g posVol ∧
      (∫ y, g y ∂posVol) = Real.log (b/a) * f q := by
  intro g
  have hb := ha.trans_le hab
  let w := |⟪e,q⟫|
  have hw : 0 < w := abs_pos.mpr hq
  let s := Set.Ico (w/b) (w/a)
  have hp := div_pos hw hb
  have hs : s ⊆ Set.Ioi 0 := fun _ hy => hp.trans_le hy.1
  have hg : g =ᵐ[posVol] s.indicator (fun y => y⁻¹ * f q) := by
    filter_upwards [posVol_ae] with y hy
    have h : emit (y,q) ∈ shell a b e ↔ y ∈ s := by
      simp [shell, s, emit, w, real_inner_smul_right, abs_mul, abs_of_pos hy,
        div_le_iff₀ hb, lt_div_iff₀ ha, lt_inv_mul_iff₀ hy, inv_mul_le_iff₀ hy, and_comm]
    simp only [g, Set.indicator, h, emit]
    rw [hh _ _ (by positivity)]
  constructor
  · apply Integrable.congr _ hg.symm
    apply Integrable.restrict
    rw [integrable_indicator_iff measurableSet_Ico]
    apply IntegrableOn.mono_set _ Set.Ico_subset_Icc_self
    exact ((continuousOn_id.inv₀ (fun _ hy => (hp.trans_le hy.1).ne')).mul_const _
      ).integrableOn_Icc
  rw [integral_congr_ae hg, integral_indicator measurableSet_Ico, posVol,
    Measure.restrict_restrict measurableSet_Ico, Set.inter_eq_self_of_subset_left hs,
    integral_mul_const, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (div_le_div_of_nonneg_left hw.le ha hab),
    integral_inv_of_pos hp (div_pos hw ha),
    show w/a/(w/b) = b/a by field_simp]

lemma shell_result {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {e : E} (he : e ≠ 0) {f : E → ℝ} (hf : Continuous f)
    (hh : ∀ (c : ℝ) x, 0 ≤ c → f (c • x) = c * f x) :
    IntegrableOn f (shell a b e) Lam ∧
    (∫ q in shell a b e, f q ∂Lam) =
      Real.log (b/a) * Real.sqrt (2 * Real.pi) * ∫ q, f q ∂stdGaussian E := by
  have : Nontrivial E := ⟨_, _, he⟩
  let g := (shell a b e).indicator f
  have ms : MeasurableSet (shell a b e) :=
    measurableSet_Ioc.preimage (by fun_prop)
  have mg := hf.measurable.indicator ms
  have hi : Integrable (g ∘ emit) space := by
    rw [space_eq, integrable_prod_iff' ((mg.comp (by fun_prop)).aestronglyMeasurable)]
    constructor
    · exact (gauss_ae_ne he).mono fun q hq => (shell_slice ha hab hq hh).1
    refine ((int_hom hf hh).norm.const_mul (Real.log (b/a))).congr ?_
    filter_upwards [gauss_ae_ne he] with q hq
    simpa only [Function.comp_apply, norm_indicator_eq_indicator_norm] using
      (shell_slice ha hab hq (f := fun x => ‖f x‖) (fun c x hc => by
        rw [hh _ _ hc, norm_mul, Real.norm_eq_abs, abs_of_nonneg hc])).2.symm
  constructor
  · rw [← integrable_indicator_iff ms, Lam_eq]
    exact ((integrable_map_measure mg.aestronglyMeasurable (by fun_prop)).mpr hi
      ).smul_measure ENNReal.ofReal_ne_top
  rw [← integral_indicator ms, Lam_eq, integral_smul_measure,
    integral_map (by fun_prop) mg.aestronglyMeasurable]
  have H : (∫ z, g (emit z) ∂space) = Real.log (b/a) * ∫ q, f q ∂stdGaussian E := by
    rw [space_eq] at hi ⊢
    rw [integral_prod_symm _ (by exact hi), ← integral_const_mul]
    exact integral_congr_ae ((gauss_ae_ne he).mono fun q hq => (shell_slice ha hab hq hh).2)
  rw [H, ENNReal.toReal_ofReal zed_pos.le, zed_real, smul_eq_mul]
  ring

lemma shell_integrable_impl {a b : ℝ} (ha : 0 < a) (e : E) :
    IntegrableOn (‖·‖) {q | |⟪e,q⟫| ∈ Set.Icc a b} Lam := by
  by_cases he : e = 0
  · simp [he, not_le.mpr ha]
  have hab := (half_le_self ha.le).trans (le_max_left a b)
  exact (shell_result (half_pos ha) hab he continuous_norm (fun c x hc => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc])).1.mono_set
      (fun _ h => ⟨(half_lt_self ha).trans_le h.1, h.2.trans (le_max_right _ _)⟩)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Frequency
