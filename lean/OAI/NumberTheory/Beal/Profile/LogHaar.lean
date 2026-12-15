module
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Function.JacobianOneDim

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal.Profile
open MeasureTheory Set Filter Real
open scoped ENNReal

/-- Logarithmic measure on positive reals, as a measure on `ℝ`. -/
def logHaar : Measure ℝ := volume.map exp

variable {a b : ℝ}

lemma exp_measurableEmbedding : MeasurableEmbedding exp :=
  continuous_exp.measurableEmbedding exp_injective

lemma logHaar_apply (s : Set ℝ) : logHaar s = volume (exp ⁻¹' s) :=
  exp_measurableEmbedding.map_apply _ _

lemma logHaar_ae_pos : ∀ᵐ r ∂logHaar, 0 < r := by
  rw [logHaar, ae_map_iff exp_measurableEmbedding.measurable.aemeasurable measurableSet_Ioi]
  exact Eventually.of_forall exp_pos

lemma logHaar_withDensity :
    logHaar = (volume.restrict (Ioi (0 : ℝ))).withDensity (fun r => ENNReal.ofReal r⁻¹) := by
  ext s hs
  rw [withDensity_apply _ hs, Measure.restrict_restrict hs,
    lintegral_deriv_eq_volume_image_of_monotoneOn (hs.inter measurableSet_Ioi)
      (f := log) (f' := fun r => r⁻¹)]
  · rw [logHaar_apply]; congr 1
    ext x
    constructor
    · intro hx; exact ⟨exp x, ⟨hx, exp_pos _⟩, log_exp x⟩
    · rintro ⟨y, ⟨hy,hy'⟩, rfl⟩; rwa [mem_preimage, exp_log hy']
  · intro x hx; exact (hasDerivAt_log (ne_of_gt hx.2)).hasDerivWithinAt
  · intro x hx y _ h; exact Real.log_le_log hx.2 h

lemma logHaar_ac : logHaar ≪ volume := by
  rw [logHaar_withDensity]
  exact (withDensity_absolutelyContinuous _ _).trans
    (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)

instance : NullSingletonClass logHaar where
  measure_singleton _ := logHaar_ac (measure_singleton _)

instance : SigmaFinite logHaar :=
  exp_measurableEmbedding.sigmaFinite_map

lemma logHaar_Ioc (ha : 0 < a) (hb : 0 < b) :
    logHaar (Ioc a b) = ENNReal.ofReal (log b - log a) := by
  rw [logHaar_apply, show exp ⁻¹' Ioc a b = Ioc (log a) (log b) from by
    ext x; rw [mem_preimage, mem_Ioc, mem_Ioc, log_lt_iff_lt_exp ha, le_log_iff_exp_le hb],
    volume_Ioc]

lemma logHaar_Icc (ha : 0 < a) (hb : 0 < b) :
    logHaar (Icc a b) = ENNReal.ofReal (log b - log a) := by
  rw [measure_congr Ioc_ae_eq_Icc.symm, logHaar_Ioc ha hb]

lemma logHaar_Ico (ha : 0 < a) (hb : 0 < b) :
    logHaar (Ico a b) = ENNReal.ofReal (log b - log a) := by
  rw [measure_congr Ico_ae_eq_Icc, logHaar_Icc ha hb]

lemma logHaar_Ioo (ha : 0 < a) (hb : 0 < b) :
    logHaar (Ioo a b) = ENNReal.ofReal (log b - log a) := by
  rw [measure_congr Ioo_ae_eq_Ioc, logHaar_Ioc ha hb]

lemma logHaar_real_Ioc (ha : 0 < a) (hab : a ≤ b) :
    logHaar.real (Ioc a b) = log b - log a := by
  rw [Measure.real, logHaar_Ioc ha (ha.trans_le hab),
    ENNReal.toReal_ofReal (sub_nonneg.mpr (Real.log_le_log ha hab))]

lemma logHaar_real_Icc (ha : 0 < a) (hab : a ≤ b) :
    logHaar.real (Icc a b) = log b - log a := by
  rw [Measure.real, logHaar_Icc ha (ha.trans_le hab),
    ENNReal.toReal_ofReal (sub_nonneg.mpr (Real.log_le_log ha hab))]

lemma logHaar_real_Ico (ha : 0 < a) (hab : a ≤ b) :
    logHaar.real (Ico a b) = log b - log a := by
  rw [Measure.real, logHaar_Ico ha (ha.trans_le hab),
    ENNReal.toReal_ofReal (sub_nonneg.mpr (Real.log_le_log ha hab))]

lemma logHaar_real_Ioo (ha : 0 < a) (hab : a ≤ b) :
    logHaar.real (Ioo a b) = log b - log a := by
  rw [Measure.real, logHaar_Ioo ha (ha.trans_le hab),
    ENNReal.toReal_ofReal (sub_nonneg.mpr (Real.log_le_log ha hab))]

lemma logHaar_mul (ha : 0 < a) :
    MeasurePreserving (fun r => a * r) logHaar logHaar := by
  have m := (measurePreserving_add_left volume (log a))
  refine ⟨by fun_prop, ?_⟩
  rw [logHaar, Measure.map_map (by fun_prop) continuous_exp.measurable,
    show (fun r => a * r) ∘ exp = exp ∘ (fun x => log a + x) from by
      ext x; simp only [Function.comp_apply, exp_add, exp_log ha],
    ← Measure.map_map continuous_exp.measurable m.measurable, m.map_eq]

lemma logHaar_inv : MeasurePreserving Inv.inv logHaar logHaar := by
  refine ⟨measurable_inv, ?_⟩
  rw [logHaar, Measure.map_map measurable_inv continuous_exp.measurable,
    show Inv.inv ∘ exp = exp ∘ Neg.neg from by
      ext x; simp only [Function.comp_apply, exp_neg],
    ← Measure.map_map continuous_exp.measurable measurable_neg,
    Measure.map_neg_eq_self]

lemma mul_me (ha : 0 < a) : MeasurableEmbedding (fun r => a * r) :=
  (continuous_const.mul continuous_id').measurableEmbedding
    (fun _ _ e => mul_left_cancel₀ ha.ne' e)

lemma logHaar_preimage_mul (ha : 0 < a) (s : Set ℝ) :
    logHaar ((fun r => a * r) ⁻¹' s) = logHaar s := by
  rw [← (mul_me ha).map_apply, (logHaar_mul ha).map_eq]

lemma logHaar_image_mul (ha : 0 < a) (s : Set ℝ) :
    logHaar ((fun r => a * r) '' s) = logHaar s := by
  rw [← logHaar_preimage_mul ha, preimage_image_eq _ (mul_me ha).injective]

lemma logHaar_integral_mul (ha : 0 < a) (f : ℝ → ℝ) :
    ∫ r, f (a * r) ∂logHaar = ∫ r, f r ∂logHaar :=
  (logHaar_mul ha).integral_comp (mul_me ha) _

lemma logHaar_integrable_mul (ha : 0 < a) (f : ℝ → ℝ) :
    Integrable (fun r => f (a * r)) logHaar ↔ Integrable f logHaar :=
  (logHaar_mul ha).integrable_comp_emb (mul_me ha)

lemma logHaar_integrableOn_Ioi_inv (ha : 0 < a) :
    IntegrableOn (fun r => r⁻¹) (Ioi a) logHaar := by
  rw [IntegrableOn, logHaar, exp_measurableEmbedding.restrict_map,
    exp_measurableEmbedding.integrable_map_iff,
    show exp ⁻¹' Ioi a = Ioi (log a) from by
      ext x; rw [mem_preimage, mem_Ioi, mem_Ioi, log_lt_iff_lt_exp ha]]
  simpa only [IntegrableOn, Function.comp_def, ← exp_neg] using integrableOn_exp_neg_Ioi (log a)

lemma logHaar_integral_Ioi_inv (ha : 0 < a) :
    ∫ r in Ioi a, r⁻¹ ∂logHaar = a⁻¹ := by
  rw [logHaar, exp_measurableEmbedding.setIntegral_map,
    show exp ⁻¹' Ioi a = Ioi (log a) from by
      ext x; rw [mem_preimage, mem_Ioi, mem_Ioi, log_lt_iff_lt_exp ha]]
  simpa only [exp_neg, exp_log ha] using integral_exp_neg_Ioi (log a)

lemma logHaar_integrableOn_Ici_inv (ha : 0 < a) :
    IntegrableOn (fun r => r⁻¹) (Ici a) logHaar := by
  rw [IntegrableOn, ← Measure.restrict_congr_set Ioi_ae_eq_Ici]
  exact logHaar_integrableOn_Ioi_inv ha

lemma logHaar_integral_Icc_inv (ha : 0 < a) (hab : a ≤ b) :
    ∫ r in Icc a b, r⁻¹ ∂logHaar = a⁻¹ - b⁻¹ := by
  rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc, ← Ioi_sdiff_Ioi,
    setIntegral_sdiff measurableSet_Ioi (logHaar_integrableOn_Ioi_inv ha) (Ioi_subset_Ioi hab),
    logHaar_integral_Ioi_inv ha, logHaar_integral_Ioi_inv (ha.trans_le hab)]

end OAI.NumberTheory.Beal.Profile
