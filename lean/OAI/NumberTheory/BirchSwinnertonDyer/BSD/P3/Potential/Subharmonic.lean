module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.Defs
public import Mathlib.MeasureTheory.Integral.CircleAverage


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter MeasureTheory Metric Real Set
open scoped ENNReal Topology

noncomputable section

namespace BSD.P3.Potential

/-- Uniform probability on a circle. -/
def circ (z : ℂ) (r : ℝ) : Measure ℂ :=
  (ENNReal.ofReal (2*π))⁻¹ •
    (volume.restrict (Ioc 0 (2*π))).map (circleMap z r)

/-- Normalized area on a closed disk, for `0 < r`. -/
def area (z : ℂ) (r : ℝ) : Measure ℂ :=
  (volume (closedBall z r))⁻¹ • volume.restrict (closedBall z r)

/-- `f` is integrable (in particular finite a.e.) with mean at least `x`. -/
structure LeMean (x : ℝ) (f : ℂ → EReal) (μ : Measure ℂ) : Prop where
  ae : ∀ᵐ z ∂μ, f z ≠ ⊤ ∧ f z ≠ ⊥
  integrable : Integrable (fun z ↦ (f z).toReal) μ
  le : x ≤ ∫ z, (f z).toReal ∂μ

/-- Subharmonic function on the plane, possibly identically minus infinity. -/
structure Subharmonic (f : ℂ → EReal) : Prop where
  ne_top (z : ℂ) : f z ≠ ⊤
  usc : UpperSemicontinuous f
  leMean_circ {z : ℂ} (hz : f z ≠ ⊥) {r : ℝ} (hr : 0 < r) :
    LeMean (f z).toReal f (circ z r)

open Classical in
/-- The Riesz mass, i.e. the positive measure representing the distributional
Laplacian divided by `2π`, for a subharmonic function not identically minus infinity. -/
def riesz (f : ℂ → EReal) : Measure ℂ :=
  if h : ∃ μ, HasCurvature (fun z ↦ (f z).toReal) (.ofMeasure μ)
  then h.choose else 0

/-- Mean value increment for a circle about `z`, used with `f z` finite. -/
def increment (f : ℂ → EReal) (z : ℂ) (r : ℝ) : ℝ :=
  (∫ w, (f w).toReal ∂circ z r) - (f z).toReal

instance (z : ℂ) (r : ℝ) : IsProbabilityMeasure (circ z r) := by
  constructor
  rw [circ, Measure.smul_apply, Measure.map_apply (continuous_circleMap z r).measurable
    MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ, volume_Ioc, sub_zero]
  exact ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top

lemma ae_circ (z : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    ∀ᵐ w ∂circ z r, w ∈ sphere z r := by
  rw [ae_iff]
  change circ z r (sphere z r)ᶜ = 0
  rw [circ, Measure.smul_apply, Measure.map_apply (continuous_circleMap z r).measurable
    isClosed_sphere.measurableSet.compl, show circleMap z r ⁻¹' (sphere z r)ᶜ = ∅ from by
      ext; simp [hr]]
  simp

lemma integral_circ {f : ℂ → ℝ} (hf : Measurable f) (z : ℂ) (r : ℝ) :
    ∫ w, f w ∂circ z r = circleAverage f z r := by
  rw [circ, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 2*π),
    integral_map_of_stronglyMeasurable (continuous_circleMap z r).measurable
      hf.stronglyMeasurable, circleAverage_def,
    intervalIntegral.integral_of_le (by positivity : 0 ≤ 2*π)]

lemma isProbabilityMeasure_area (z : ℂ) {r : ℝ} (hr : 0 < r) :
    IsProbabilityMeasure (area z r) := by
  constructor
  rw [area, Measure.smul_apply, Measure.restrict_apply_univ]
  exact ENNReal.inv_mul_cancel (measure_closedBall_pos volume z hr).ne'
    measure_closedBall_lt_top.ne

lemma ae_area_eq (z : ℂ) (r : ℝ) :
    ae (area z r) = ae (volume.restrict (closedBall z r)) := by
  ext s
  rw [mem_ae_iff, area, Measure.smul_apply, smul_eq_mul, mul_eq_zero,
    ENNReal.inv_eq_zero, or_iff_right measure_closedBall_lt_top.ne,
    mem_ae_iff]

lemma ae_area (z : ℂ) (r : ℝ) :
    ∀ᵐ w ∂area z r, w ∈ closedBall z r := by
  rw [ae_area_eq]
  exact ae_restrict_mem measurableSet_closedBall

lemma area_apply (z : ℂ) (r : ℝ) (s : Set ℂ) :
    area z r s = volume (s ∩ closedBall z r) / volume (closedBall z r) := by
  rw [area, Measure.smul_apply, Measure.restrict_apply' measurableSet_closedBall,
    smul_eq_mul, div_eq_mul_inv, mul_comm]

variable {f g : ℂ → EReal} {μ : Measure ℂ} {x y : ℝ}

lemma LeMean.congr (h : LeMean x f μ) (e : f =ᵐ[μ] g) : LeMean x g μ where
  ae := by
    filter_upwards [h.ae, e] with z hz ez
    rwa [← ez]
  integrable := h.integrable.congr (e.fun_comp EReal.toReal)
  le := le_trans h.le (integral_congr_ae (e.fun_comp EReal.toReal)).le

lemma LeMean.add (h : LeMean x f μ) (k : LeMean y g μ) :
    LeMean (x + y) (fun z ↦ f z + g z) μ := by
  have e : (fun z ↦ (f z).toReal + (g z).toReal) =ᵐ[μ] fun z ↦ (f z + g z).toReal := by
    filter_upwards [h.ae, k.ae] with z hf hg
    rw [EReal.toReal_add hf.1 hf.2 hg.1 hg.2]
  constructor
  · filter_upwards [h.ae, k.ae] with z hf hg
    refine ⟨EReal.add_ne_top hf.1 hg.1, ?_⟩
    simpa [hf.2] using hg.2
  · exact (h.integrable.add k.integrable).congr e
  · rw [← integral_congr_ae e, integral_add h.integrable k.integrable]
    exact add_le_add h.le k.le

lemma LeMean.const (x : ℝ) (μ : Measure ℂ) [IsProbabilityMeasure μ] :
    LeMean x (fun _ ↦ ↑x) μ where
  ae := by simp
  integrable := integrable_const _
  le := by simp

namespace Subharmonic

lemma measurable (hf : Subharmonic f) : Measurable f := hf.usc.measurable

lemma measurable_toReal (hf : Subharmonic f) : Measurable fun z ↦ (f z).toReal :=
  hf.measurable.ereal_toReal

lemma bounded (hf : Subharmonic f) {s : Set ℂ} (hs : IsCompact s) :
    ∃ M : ℝ, ∀ z ∈ s, f z ≤ M := by
  rcases s.eq_empty_or_nonempty with rfl|hne
  · simp
  · obtain ⟨z, _, hz⟩ := (hf.usc.upperSemicontinuousOn s).exists_isMaxOn hne hs
    obtain ⟨M, hM, _⟩ := EReal.exists_between_coe_real (lt_top_iff_ne_top.mpr (hf.ne_top z))
    exact ⟨M, fun w hw ↦ (hz hw).trans hM.le⟩

lemma increment_nonneg (hf : Subharmonic f) {z : ℂ} (hz : f z ≠ ⊥) {r : ℝ} (hr : 0 < r) :
    0 ≤ increment f z r :=
  sub_nonneg.mpr (hf.leMean_circ hz hr).le

lemma add (hf : Subharmonic f) (hg : Subharmonic g) :
    Subharmonic (fun z ↦ f z + g z) where
  ne_top z := EReal.add_ne_top (hf.ne_top z) (hg.ne_top z)
  usc := hf.usc.add' hg.usc fun z ↦
    EReal.continuousAt_add (.inl (hf.ne_top z)) (.inr (hg.ne_top z))
  leMean_circ {z} hz _ hr := by
    obtain ⟨h, k⟩ : f z ≠ ⊥ ∧ g z ≠ ⊥ := by simpa using hz
    rw [EReal.toReal_add (hf.ne_top z) h (hg.ne_top z) k]
    exact (hf.leMean_circ h hr).add (hg.leMean_circ k hr)

lemma const (x : ℝ) : Subharmonic (fun _ ↦ ↑x) where
  ne_top := by simp
  usc := upperSemicontinuous_const
  leMean_circ _ _ _ := by simpa using LeMean.const x _

lemma bot : Subharmonic (fun _ ↦ ⊥) where
  ne_top := by simp
  usc := upperSemicontinuous_const
  leMean_circ h := (h rfl).elim

lemma zero : Subharmonic (fun _ ↦ 0) := const 0

lemma sum {ι : Type*} (s : Finset ι) {f : ι → ℂ → EReal}
    (hf : ∀ i ∈ s, Subharmonic (f i)) :
    Subharmonic (fun z ↦ ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (by simp)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

end Subharmonic

end BSD.P3.Potential

end
end OAI.NumberTheory.BirchSwinnertonDyer
