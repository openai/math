module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.DisplacementDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.OrbitMove

/-!
# Archimedean displacements

Explicit densities, inversion, local integrability (including a linear
vanishing factor near the identity).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open MeasureTheory Set Displacement
open scoped ENNReal

variable {F : Level}

namespace Displacement

lemma idDensity_nonneg (t) : 0 ≤ idDensity t := by unfold idDensity; positivity
lemma conjDensity_pos (t) : 0 < conjDensity t := by unfold conjDensity; positivity

lemma conjDensity_le (t) : conjDensity t ≤ 1 / 2 := by
  unfold conjDensity
  gcongr
  linarith [Real.exp_pos (-t)]

@[fun_prop] lemma measurable_idDensity : Measurable idDensity := by unfold idDensity; fun_prop

@[fun_prop] lemma continuous_conjDensity : Continuous conjDensity := by
  unfold conjDensity
  fun_prop (disch := intro; positivity)

lemma continuousAt_idDensity {t} (ht : t ≠ 0) : ContinuousAt idDensity t := by
  have : 1 - Real.exp (-t) ≠ 0 := sub_ne_zero.mpr (Ne.symm (by simpa using ht))
  unfold idDensity
  fun_prop (disch := positivity)

lemma idDensity_neg (t) : idDensity (-t) = Real.exp (-t) * idDensity t := by
  have h : 1 - Real.exp (- -t) = -(Real.exp t * (1 - Real.exp (-t))) := by
    rw [mul_sub, ← Real.exp_add]; simp
  unfold idDensity
  rw [h, abs_neg, abs_mul, abs_of_pos (Real.exp_pos _), Real.exp_neg]
  simp only [one_div, mul_inv]
  ac_rfl

lemma conjDensity_neg (t) : conjDensity (-t) = Real.exp (-t) * conjDensity t := by
  have h : 1 + Real.exp (- -t) = Real.exp t * (1 + Real.exp (-t)) := by
    rw [mul_add, ← Real.exp_add]; simp [add_comm]
  unfold conjDensity
  rw [h, Real.exp_neg]
  simp only [one_div, mul_inv]
  ac_rfl

lemma idDensity_of_pos {t} (ht : 0 < t) : idDensity t = 1 / (2 * (1 - Real.exp (-t))) := by
  rw [idDensity, abs_of_pos (sub_pos.mpr <| Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht))]

lemma idDensity_pos_sub {t} (ht : 0 < t) :
    idDensity t - idDensity (-t) = 1 / 2 := by
  rw [idDensity_neg, idDensity_of_pos ht]
  have : 0 < 1 - Real.exp (-t) := sub_pos.mpr <| Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht)
  field_simp

lemma conjDensity_add_neg (t) : conjDensity t + conjDensity (-t) = 1 / 2 := by
  rw [conjDensity_neg, conjDensity]
  field_simp

lemma conjDensity_le_idDensity {t} (ht : t ≠ 0) : conjDensity t ≤ idDensity t := by
  have : 1 - Real.exp (-t) ≠ 0 := sub_ne_zero.mpr (Ne.symm (by simpa using ht))
  unfold conjDensity idDensity
  gcongr
  rw [abs_le]; constructor <;> linarith [Real.exp_pos (-t)]

lemma idDensity_le {t a} (ha : 0 < a) (ht : a ≤ t) : idDensity t ≤ idDensity a := by
  have : 0 < 1 - Real.exp (-a) := sub_pos.mpr <| Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha)
  rw [idDensity_of_pos ha, idDensity_of_pos (ha.trans_le ht)]
  gcongr

lemma abs_mul_idDensity_le (t) : |t| * idDensity t ≤ (1 + |t|) / 2 := by
  have h (s : ℝ) (hs : 0 < s) : s * idDensity (-s) ≤ 1/2 := by
    have hp := Real.add_one_le_exp s
    have : 0 < Real.exp s - 1 := by linarith
    rw [idDensity, neg_neg, abs_sub_comm, abs_of_pos this]
    field_simp
    linarith
  rcases lt_trichotomy t 0 with ht | ht | ht
  · rw [abs_of_neg ht]
    specialize h (-t) (by linarith)
    rw [neg_neg] at h
    linarith
  · simp [ht]
  · rw [abs_of_pos ht, sub_eq_iff_eq_add.mp (idDensity_pos_sub ht)]
    linarith [h t ht]

variable (g : F.G) {ρ : ℝ → ℝ}

lemma isClosedEmbedding_slice :
    Topology.IsClosedEmbedding fun t => (⟨t, g⟩ : F.Time) :=
  Function.LeftInverse.isClosedEmbedding (f := TimeType.t) (fun _ => rfl)
    (by fun_prop) (by fun_prop)

lemma archSlice_apply (ρ) (s : Set F.Time) :
    archSlice g ρ s =
      ∫⁻ t in {t | (⟨t, g⟩ : F.Time) ∈ s}, ENNReal.ofReal (ρ t) := by
  rw [archSlice, (isClosedEmbedding_slice g).measurableEmbedding.map_apply, withDensity_apply']
  rfl

lemma lintegral_archSlice (hm : Measurable ρ) {f : F.Time → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x ∂archSlice g ρ) =
      ∫⁻ t, ENNReal.ofReal (ρ t) * f ⟨t, g⟩ := by
  rw [archSlice, lintegral_map hf (by fun_prop),
    lintegral_withDensity_eq_lintegral_mul _ hm.ennreal_ofReal (by fun_prop)]
  rfl

lemma integrable_archSlice_iff (hm : Measurable ρ) (hn : ∀ t, 0 ≤ ρ t) (f : F.Time → ℝ) :
    Integrable f (archSlice g ρ) ↔ Integrable fun t => ρ t * f ⟨t, g⟩ := by
  rw [archSlice, (isClosedEmbedding_slice g).measurableEmbedding.integrable_map_iff]
  change Integrable _ (volume.withDensity fun t => (Real.toNNReal (ρ t) : ℝ≥0∞)) ↔ _
  rw [integrable_withDensity_iff_integrable_smul₀ hm.real_toNNReal.aemeasurable]
  simp [NNReal.smul_def, hn]

lemma integral_archSlice (hm : Measurable ρ) (hn : ∀ t, 0 ≤ ρ t) (f : F.Time → ℝ) :
    (∫ x, f x ∂archSlice g ρ) =
      ∫ t, ρ t * f ⟨t, g⟩ := by
  rw [archSlice, (isClosedEmbedding_slice g).measurableEmbedding.integral_map]
  change (∫ t, _ ∂volume.withDensity fun t => (Real.toNNReal (ρ t) : ℝ≥0∞)) = _
  rw [integral_withDensity_eq_integral_smul hm.real_toNNReal]
  simp [NNReal.smul_def, hn]

lemma lintegral_archSlice_inv (hg : g⁻¹ = g)
    (hm : Measurable ρ) (he : ∀ t, ρ (-t) = Real.exp (-t) * ρ t)
    {f : F.Time → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, ENNReal.ofReal x⁻¹.R * f x⁻¹ ∂archSlice g ρ) =
      ∫⁻ x, f x ∂archSlice g ρ := by
  rw [lintegral_archSlice _ hm (by fun_prop), lintegral_archSlice _ hm hf]
  refine Eq.trans ?_ (lintegral_neg_eq_self _)
  apply lintegral_congr
  intro t
  change ENNReal.ofReal (ρ t) * (ENNReal.ofReal (Real.exp (-t)) * f ⟨-t, g⁻¹⟩) =
    ENNReal.ofReal (ρ (-t)) * f ⟨-t, g⟩
  rw [hg, he, ENNReal.ofReal_mul (Real.exp_pos _).le]
  ac_rfl

instance (ρ) : NullSingletonClass (archSlice g ρ) := by
  constructor
  intro x
  rw [archSlice_apply]
  have he : {t | (⟨t, g⟩ : F.Time) ∈ ({x} : Set _)} ⊆ {x.t} :=
    fun _ h => mem_singleton_iff.mpr (congrArg TimeType.t (mem_singleton_iff.mp h))
  rw [Measure.restrict_eq_zero.mpr (measure_mono_null he (measure_singleton _))]
  simp

lemma archSlice_lt_top {s : Set F.Time} (hs : IsCompact s)
    (hc : ∀ t, (⟨t, g⟩ : F.Time) ∈ s → ContinuousAt ρ t) (hn : ∀ t, 0 ≤ ρ t) :
    archSlice g ρ s < ∞ := by
  rw [archSlice_apply]
  have hi : IntegrableOn ρ {t | (⟨t, g⟩ : F.Time) ∈ s} :=
    ContinuousOn.integrableOn_compact ((isClosedEmbedding_slice g).isCompact_preimage hs)
      (fun t ht => (hc t ht).continuousWithinAt)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hn)]
  exact ENNReal.ofReal_lt_top

end Displacement

variable (w : IPlace F)

lemma gamma_infinite_apply (s : Set F.Time) :
    gamma F (.infinite w) s =
      (∫⁻ t in {t | (⟨t, 1⟩ : F.Time) ∈ s}, ENNReal.ofReal (idDensity t)) +
      ∫⁻ t in {t | (⟨t, w.conjOver ℚ⟩ : F.Time) ∈ s}, ENNReal.ofReal (conjDensity t) := by
  rw [gamma, Measure.add_apply, archSlice_apply, archSlice_apply]

instance : NullSingletonClass (gamma F (.infinite w)) := by
  rw [gamma]
  exact ⟨fun x => by simp⟩

lemma ae_gamma_infinite : ∀ᵐ x ∂gamma F (.infinite w), x.g = 1 ∨ x.g = w.conjOver ℚ := by
  rw [ae_iff, gamma_infinite_apply]
  simp

lemma ae_gamma_infinite_sq : ∀ᵐ x ∂gamma F (.infinite w), x.g^2 = 1 := by
  filter_upwards [ae_gamma_infinite w] with x hx
  rcases hx with h | h
  · simp [h]
  rw [h]
  exact w.conjOver_sq ℚ

lemma gamma_infinite_lt_top {s : Set F.Time} (hs : IsCompact s) (h1 : 1 ∉ s) :
    gamma F (.infinite w) s < ∞ := by
  rw [gamma, Measure.add_apply]
  refine ENNReal.add_lt_top.mpr ⟨archSlice_lt_top _ hs ?_ idDensity_nonneg,
    archSlice_lt_top _ hs (fun _ _ => continuous_conjDensity.continuousAt)
      (fun t => (conjDensity_pos t).le)⟩
  intro t ht
  apply continuousAt_idDensity
  rintro rfl
  exact h1 ht

lemma lintegral_gamma_infinite {f : F.Time → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x ∂gamma F (.infinite w)) =
      (∫⁻ t, ENNReal.ofReal (idDensity t) * f ⟨t, 1⟩) +
      ∫⁻ t, ENNReal.ofReal (conjDensity t) * f ⟨t, w.conjOver ℚ⟩ := by
  rw [gamma, lintegral_add_measure, lintegral_archSlice _ measurable_idDensity hf,
    lintegral_archSlice _ continuous_conjDensity.measurable hf]

lemma lintegral_gamma_infinite_inv {f : F.Time → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, ENNReal.ofReal x⁻¹.R * f x⁻¹ ∂gamma F (.infinite w)) =
      ∫⁻ x, f x ∂gamma F (.infinite w) := by
  have hc : (w.conjOver ℚ)⁻¹ = w.conjOver ℚ :=
    inv_eq_of_mul_eq_one_right (by rw [← sq]; exact w.conjOver_sq ℚ)
  rw [gamma, lintegral_add_measure, lintegral_add_measure,
    lintegral_archSlice_inv _ inv_one measurable_idDensity idDensity_neg hf,
    lintegral_archSlice_inv _ hc continuous_conjDensity.measurable conjDensity_neg hf]

open Level in
lemma lintegral_gamma_infinite_restr {E : Level} (h : E ≤ F)
    {f : E.Time → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f (restrTime h x) ∂gamma F (.infinite w)) =
      ∫⁻ x, f x ∂gamma E (below h (.infinite w)) := by
  rw [lintegral_gamma_infinite w (by fun_prop), below_infinite, lintegral_gamma_infinite _ hf]
  simp [restr_conjOver]

lemma integrable_gamma_infinite_iff (f : F.Time → ℝ) :
    Integrable f (gamma F (.infinite w)) ↔
      (Integrable fun t => idDensity t * f ⟨t, 1⟩) ∧
      (Integrable fun t => conjDensity t * f ⟨t, w.conjOver ℚ⟩) := by
  rw [gamma, integrable_add_measure, integrable_archSlice_iff _ measurable_idDensity idDensity_nonneg,
    integrable_archSlice_iff _ continuous_conjDensity.measurable (fun t => (conjDensity_pos t).le)]

lemma integral_gamma_infinite {f : F.Time → ℝ} (hi : Integrable f (gamma F (.infinite w))) :
    (∫ x, f x ∂gamma F (.infinite w)) =
      (∫ t, idDensity t * f ⟨t, 1⟩) + (∫ t, conjDensity t * f ⟨t, w.conjOver ℚ⟩) := by
  rw [gamma, integrable_add_measure] at hi
  rw [gamma, integral_add_measure hi.1 hi.2, integral_archSlice _ measurable_idDensity idDensity_nonneg,
    integral_archSlice _ continuous_conjDensity.measurable (fun t => (conjDensity_pos t).le)]

lemma integrable_gamma_infinite {f : F.Time → ℝ}
    (hm : Measurable f) (hk : HasCompactSupport f)
    {C D : ℝ} (hC : ∀ x, |f x| ≤ C) (hD : ∀ t, |f ⟨t, 1⟩| ≤ D * |t|) :
    Integrable f (gamma F (.infinite w)) := by
  have hD' : 0 ≤ D := by
    have := hD 1
    rw [abs_one, mul_one] at this
    exact (abs_nonneg _).trans this
  have aux (g : F.G) (ρ B : ℝ → ℝ) (hρ : Measurable ρ) (hB : Continuous B)
      (h : ∀ t, |ρ t * f ⟨t, g⟩| ≤ B t) :
      Integrable fun t => ρ t * f ⟨t, g⟩ := by
    have hs := (isClosedEmbedding_slice g).isCompact_preimage hk
    have hsub : Function.support (fun t => ρ t * f ⟨t, g⟩) ⊆
        (fun t => (⟨t, g⟩ : F.Time)) ⁻¹' tsupport f := by
      intro t ht
      apply subset_tsupport f
      intro h
      exact ht (mul_eq_zero_of_right _ h)
    apply (integrableOn_iff_integrable_of_support_subset hsub).mp
    exact (hB.continuousOn.integrableOn_compact hs).mono'
      (hρ.mul (hm.comp (by fun_prop))).aestronglyMeasurable
      (ae_of_all _ fun t => by simpa [Real.norm_eq_abs] using h t)
  rw [integrable_gamma_infinite_iff]
  constructor
  · refine aux _ _ (fun t => D * ((1+|t|)/2)) measurable_idDensity (by fun_prop) ?_
    intro t
    rw [abs_mul, abs_of_nonneg (idDensity_nonneg _)]
    refine (mul_le_mul_of_nonneg_left (hD t) (idDensity_nonneg _)).trans ?_
    rw [mul_left_comm, mul_comm (idDensity t)]
    exact mul_le_mul_of_nonneg_left (abs_mul_idDensity_le t) hD'
  · refine aux _ _ (fun _ => (1/2)*C) continuous_conjDensity.measurable continuous_const ?_
    intro t
    rw [abs_mul, abs_of_pos (conjDensity_pos _)]
    exact mul_le_mul (conjDensity_le _) (hC _) (abs_nonneg _) (by norm_num)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
