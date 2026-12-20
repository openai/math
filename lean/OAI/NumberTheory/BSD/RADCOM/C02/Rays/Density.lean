module
public import OAI.NumberTheory.BSD.RADCOM.C02.Fan.Base

/-!
# Angular density API
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Fan
open Set MeasureTheory
open OAI.NumberTheory.RankCircuits.Momentum
open scoped ENNReal RealInnerProductSpace

/-- Axial marginal of Λ. -/
def dR : Measure ℝ :=
  volume.withDensity (fun r => ENNReal.ofReal ((r^2)⁻¹))

instance : NullSingletonClass dR := by unfold dR; infer_instance

instance : SFinite dR := by unfold dR; infer_instance

lemma setIntegral_dR (f : ℝ → ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    (∫ r in s, f r ∂dR) = ∫ r in s, f r / r^2 := by
  rw [dR, restrict_withDensity hs, integral_withDensity_eq_integral_toReal_smul
    (by fun_prop) (.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp [ENNReal.toReal_ofReal, div_eq_inv_mul, sq_nonneg]

lemma integrableOn_dR (f : ℝ → ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    IntegrableOn f s dR ↔ IntegrableOn (fun r => f r / r^2) s := by
  rw [IntegrableOn, IntegrableOn, dR, restrict_withDensity hs,
    integrable_withDensity_iff_integrable_smul' (by fun_prop)
      (.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp [ENNReal.toReal_ofReal, div_eq_inv_mul, sq_nonneg]

lemma integral_dR (f : ℝ → ℝ) :
    (∫ r, f r ∂dR) = ∫ r, f r / r^2 := by simpa using setIntegral_dR f MeasurableSet.univ

lemma integrable_dR (f : ℝ → ℝ) :
    Integrable f dR ↔ Integrable (fun r => f r / r^2) := by
  simpa using integrableOn_dR f MeasurableSet.univ

lemma dR_Icc_lt_top {a b : ℝ} (ha : 0 < a) : dR (Icc a b) < ∞ := by
  suffices h : IntegrableOn (fun _ => (1:ℝ)) (Icc a b) dR by
    rw [integrableOn_const_iff] at h; simpa using h
  rw [integrableOn_dR _ measurableSet_Icc]
  apply ContinuousOn.integrableOn_Icc
  exact continuousOn_const.div (by fun_prop) fun _ h => pow_ne_zero _ (ha.trans_le h.1).ne'

lemma dR_Ioo_lt_top {a b : ℝ} (ha : 0 < a) : dR (Ioo a b) < ∞ :=
  (measure_mono Ioo_subset_Icc_self).trans_lt (dR_Icc_lt_top ha)

lemma dR_Ico_lt_top {a b : ℝ} (ha : 0 < a) : dR (Ico a b) < ∞ :=
  (measure_mono Ico_subset_Icc_self).trans_lt (dR_Icc_lt_top ha)

/-- Spread of angular ratios. -/
def speed (y : ℝ) : ℝ := (Real.sqrt (1 + y^2) ^ 3)⁻¹

def slope : Measure ℝ :=
  volume.withDensity (fun y => ENNReal.ofReal (speed y / 2))

instance : NullSingletonClass slope := by unfold slope; infer_instance
instance : SFinite slope := by unfold slope; infer_instance

lemma speed_pos (y : ℝ) : 0 < speed y := by unfold speed; positivity

lemma speed_le (y : ℝ) : speed y ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ (Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg y))))

@[fun_prop] lemma continuous_speed : Continuous speed := by
  unfold speed
  fun_prop (disch := intro; positivity)

def ang (ι : Tilt) (q : Base) : ℝ × ℝ :=
  (⟪r ι, q⟫, ⟪z ι, q⟫ / |⟪r ι, q⟫|)

lemma Ap.wedge_iff (A : Ap) (ι : Tilt) (q : Base) :
    q ∈ A.wedge ι ↔ 0 < (ang ι q).1 ∧ (ang ι q).2 ∈ Ioo A.left A.right := by
  simp only [ang, mem_Ioo]
  by_cases h : 0 < ⟪r ι, q⟫
  · rw [abs_of_pos h, lt_div_iff₀ h, div_lt_iff₀ h, and_iff_right h]
    exact Iff.rfl
  · exact ⟨fun e => (h (A.r_pos e)).elim, fun e => (h e.1).elim⟩

class Density : Prop where
  mp (ι : Tilt) : MeasurePreserving (ang ι) (Λ Base) (dR.prod slope)
  slope_prob : IsProbabilityMeasure slope
  slope_Ioo {a b : ℝ} (h : a ≤ b) : slope.real (Ioo a b) ≤ (b-a)/2

attribute [instance] Density.slope_prob

variable [Density]

lemma measurePreserving_r (ι : Tilt) :
    MeasurePreserving (fun q => ⟪r ι, q⟫) (Λ Base) dR :=
  measurePreserving_fst.comp (Density.mp ι)

lemma Ap.wedge_band (A : Ap) (ι : Tilt) {s : Set ℝ} (hs : MeasurableSet s)
    (h : s ⊆ Ioi 0) {f : ℝ → ℝ} (hf : IntegrableOn f s dR) :
    IntegrableOn (fun q => f ⟪r ι, q⟫) (A.wedge ι ∩ {q | ⟪r ι, q⟫ ∈ s}) (Λ Base) ∧
      (∫ q in (A.wedge ι ∩ {q | ⟪r ι, q⟫ ∈ s}), f ⟪r ι, q⟫ ∂(Λ Base)) =
        slope.real (Ioo A.left A.right) * ∫ x in s, f x ∂dR := by
  let t := Ioo A.left A.right
  let ρ := fun q : Base => ⟪r ι, q⟫
  let μ := (Λ Base).restrict (ang ι ⁻¹' (s ×ˢ t))
  have sub : A.wedge ι ∩ {q | ⟪r ι, q⟫ ∈ s} = ang ι ⁻¹' (s ×ˢ t) := by
    ext q; rw [mem_inter_iff, A.wedge_iff]
    exact ⟨fun ⟨⟨_, hx⟩, e⟩ => ⟨e,hx⟩, fun ⟨e,hx⟩ => ⟨⟨h e,hx⟩,e⟩⟩

  have hw := (Density.mp ι).restrict_preimage (hs.prod (show MeasurableSet t from measurableSet_Ioo))
  have he : μ.map ρ = slope t • (dR.restrict s) := by
    change Measure.map (Prod.fst ∘ (ang ι)) _ = _
    rw [← Measure.map_map measurable_fst hw.measurable, hw.map_eq, ← Measure.prod_restrict,
      Measure.map_fst_prod, Measure.restrict_apply_univ]
  have hi : Integrable f (μ.map ρ) := he.symm ▸ hf.smul_measure (measure_ne_top _ _)
  have hm : Measurable ρ := (measurePreserving_r ι).measurable
  rw [sub]
  refine ⟨hi.comp_measurable hm, ?_⟩
  rw [← integral_map hm.aemeasurable hi.aestronglyMeasurable, he, integral_smul_measure]
  rfl

end OAI.NumberTheory.BSD.RADCOM.Fan
