module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Density
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.ChargeBasic
import Mathlib.RingTheory.Complex
import Mathlib.MeasureTheory.Function.Jacobian

/-! # Dirichlet charge formula and local bounds
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open Set Filter Topology Metric
open MeasureTheory
open scoped NNReal ENNReal Real

variable {M N : Type*} [MetricSpace M] [MetricSpace N]
  {f : ℂ → M} {z : ℂ} {s : Set ℂ}
open scoped ComplexConjugate

lemma lintegral_patch_image (p : Chart ℂ) (hs : MeasurableSet s) (hp : s ⊆ p.source)
    (g : ℂ → ℝ≥0∞) :
    (∫⁻ x in p '' s, g x) = ∫⁻ x in s, ENNReal.ofReal (‖deriv p x‖^2) * g (p x) := by
  let D x := (ContinuousLinearMap.toSpanSingleton ℂ (deriv p x)).restrictScalars ℝ
  have hd x (hx : x ∈ s) : HasFDerivWithinAt p (D x) s x :=
    (((holAt_complex.mp (p.holAt (hp hx))).differentiableAt.hasDerivAt.hasFDerivAt).restrictScalars ℝ).hasFDerivWithinAt
  have he x : (D x).det = ‖deriv p x‖^2 := by
    rw [← Complex.normSq_eq_norm_sq,← Algebra.norm_complex_apply,Algebra.norm_apply]
    have h : (D x).toLinearMap = Algebra.lmul ℝ ℂ (deriv p x) :=
      LinearMap.ext fun y ↦ mul_comm y (deriv p x)
    rw [← h]
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul _ hs hd (p.injOn.mono hp)]
  simp_rw [he,abs_of_nonneg (sq_nonneg (_:ℝ))]

lemma hasSpeed_patch_iff (p : Chart ℂ) (hz : z ∈ p.source) :
    HasSpeed (f ∘ p) z ↔ HasSpeed f (p z) := by
  refine ⟨fun h ↦ ?_,fun h ↦ h.comp
    ((holAt_complex.mp (p.holAt hz)).differentiableAt.hasFDerivAt.restrictScalars ℝ)⟩
  have h' : HasSpeed (f ∘ p) (p.symm (p z)) := by rw [p.left_inv hz]; exact h
  have hd := (holAt_complex.mp (p.symm.holAt (p.map_source hz))).differentiableAt
  exact (h'.comp (hd.hasFDerivAt.restrictScalars ℝ)).congr
    ((p.right_eventually (p.map_source hz)).mono fun _ ↦ congrArg f)


lemma dir_law : dirLaw (dir M) := by
  refine Classical.epsilon_spec ?_
  let m (f : ℂ → M) :=
    (volume.restrict {x | LipAt f x}).withDensity (fun z ↦ ENNReal.ofReal (dirDensity f z))
  suffices h : Charge.Law m from h.exists_charge
  refine ⟨fun f ↦ ?_,?_⟩
  · simp only [m,niceAt_iff_lipAt]
    rw [withDensity_apply _ isOpen_lipAt.measurableSet.compl, Measure.restrict_restrict isOpen_lipAt.measurableSet.compl]
    simp
  · intro p f g s hs hp he
    have hm := p.measurable_image hs hp
    unfold m
    rw [withDensity_apply _ hm,Measure.restrict_restrict hm,
      withDensity_apply _ hs,Measure.restrict_restrict hs]
    have him : p '' s ∩ {x | LipAt g x} = p '' (s ∩ {x | LipAt f x}) := by
      rw [← image_inter_preimage]
      congr 1
      ext z
      refine and_congr_right fun hz ↦ ?_
      change LipAt g (p z) ↔ LipAt f z
      rw [← niceAt_iff_lipAt, ← (p.étAt (hp hz)).niceAt_comp_iff,niceAt_iff_lipAt]
      exact ⟨fun h ↦ h.congr (he z hz).symm,fun h ↦ h.congr (he z hz)⟩
    rw [him, lintegral_patch_image p (hs.inter isOpen_lipAt.measurableSet) (inter_subset_left.trans hp)]
    refine lintegral_congr_ae ((ae_restrict_iff' (hs.inter isOpen_lipAt.measurableSet)).mpr ?_)
    filter_upwards [ae_hasSpeed f] with z h hz
    have hg := (hasSpeed_patch_iff p (hp hz.1)).mp ((h hz.2).congr (he z hz.1))
    rw [dirDensity_congr (he z hz.1), hg.dir_comp
      (holAt_complex.mp (p.holAt (hp hz.1))).differentiableAt.hasDerivAt, ENNReal.ofReal_mul (sq_nonneg _)]

lemma dir_mass_eq (f : ℂ → M) :
    (dir M).mass f =
      (volume.restrict {x | LipAt f x}).withDensity (fun z ↦ ENNReal.ofReal (dirDensity f z)) :=
  dir_law f

lemma dir_mass (hs : MeasurableSet s) (hf : ∀ z ∈ s, LipAt f z) :
    (dir M).mass f s = ∫⁻ z in s, ENNReal.ofReal (dirDensity f z) := by
  rw [dir_mass_eq,withDensity_apply _ hs,Measure.restrict_restrict hs,
    inter_eq_left.mpr (show s ⊆ {x | LipAt f x} from fun x hx ↦ hf x hx)]

lemma dir_mass_real (hs : MeasurableSet s) (hf : ∀ z ∈ s, LipAt f z) :
    ((dir M).mass f).real s = ∫ z in s, dirDensity f z := by
  rw [measureReal_def, dir_mass hs hf]
  exact (integral_eq_lintegral_of_nonneg_ae (.of_forall (dirDensity_nonneg _))
    (aemeasurable_dirDensity hf).aestronglyMeasurable).symm

lemma integrable_dirDensity (hs : MeasurableSet s) (hf : ∀ z ∈ s, LipAt f z)
    (h : (dir M).mass f s < ∞) : IntegrableOn (dirDensity f) s := by
  rw [dir_mass hs hf] at h
  exact ⟨(aemeasurable_dirDensity hf).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (.of_forall (dirDensity_nonneg _))).mpr h⟩

lemma integrable_speed_sq (hs : MeasurableSet s) (hf : ∀ z ∈ s, LipAt f z)
    (h : (dir M).mass f s < ∞) (v : ℂ) :
    IntegrableOn (fun z ↦ speed f z v ^ 2) s := by
  refine ((integrable_dirDensity hs hf h).integrable.const_mul (2*‖v‖^2)).mono
    ((aemeasurable_speed hf v).pow_const 2).aestronglyMeasurable ?_
  filter_upwards [ae_hasSpeed_of_lip hf] with z hz
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact (hz.sq_le v).trans (le_abs_self _)

lemma dir_ac (f : ℂ → M) : (dir M).mass f ≪ volume := by
  rw [dir_mass_eq]
  exact (withDensity_absolutelyContinuous _ _).trans
    (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)

lemma dir_mass_bound (hs : MeasurableSet s) (hf : ∀ z ∈ s, LipAt f z) {K : ℝ}
    (h : ∀ z ∈ s, ∀ᶠ w in 𝓝 z, dist (f w) (f z) ≤ K * dist w z) :
    (dir M).mass f s ≤ ENNReal.ofReal (K^2) * volume s := by
  rw [dir_mass hs hf,← setLIntegral_const]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_hasSpeed_of_lip hf,ae_restrict_mem hs] with z hz hzs
  exact ENNReal.ofReal_le_ofReal (hz.dir_bound (h z hzs))

lemma dir_mass_bound_lip (hs : MeasurableSet s) {t : Set ℂ} {K : ℝ≥0}
    (ht : ∀ z ∈ s, t ∈ 𝓝 z) (hf : LipschitzOnWith K f t) :
    (dir M).mass f s ≤ K^2 * volume s := by
  have he : ENNReal.ofReal ((K:ℝ)^2) = (K:ℝ≥0∞)^2 := by simp [ENNReal.ofReal_pow]
  rw [← he]
  exact dir_mass_bound hs (fun z hz ↦ hf.lipAt (ht z hz))
    (fun z hz ↦ mem_of_superset (ht z hz) (fun w hw ↦
      hf.dist_le_mul w hw z (mem_of_mem_nhds (ht z hz))))


section
variable {X : Type} [TopologicalSpace X] [Surface X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] {f : X → M} {x : X}

lemma NiceAt.dir_finite (hf : NiceAt f x) : ((dir M).mass f).FiniteAtFilter (𝓝 x) := by
  obtain ⟨p,hz,rfl⟩ := exists_chart_zero x
  obtain ⟨K,s,hs,hl⟩ := (niceAt_chart p hz).mp hf
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp (inter_mem hs (p.source_mem_nhds hz))
  refine ⟨_,p.image_mem_nhds hz (ball_mem_nhds _ hr),?_⟩
  rw [(dir M).patch _ _ measurableSet_ball (subset_trans h inter_subset_right)]
  exact (dir_mass_bound_lip measurableSet_ball (fun z hz ↦ mem_of_superset
    (isOpen_ball.mem_nhds hz) (subset_trans h inter_subset_left)) hl).trans_lt
    (ENNReal.mul_lt_top (by simp) measure_ball_lt_top)

lemma dir_mass_lt_top {s : Set X} (hs : IsCompact s) (hf : ∀ x ∈ s, NiceAt f x) :
    (dir M).mass f s < ∞ :=
  hs.measure_lt_top_of_nhdsWithin (fun x hx ↦
    (hf x hx).dir_finite.filter_mono nhdsWithin_le_nhds)

lemma dir_const (m : M) : (dir M).mass (fun _ : X ↦ m) = 0 := by
  ext s hs
  apply measure_eq_chart hs
  intro p t ht hp _
  rw [(dir M).patch _ _ ht hp]
  simpa [Function.comp_def] using dir_mass_bound_lip ht (fun _ _ ↦ univ_mem) (LipschitzWith.const m).lipschitzOnWith


instance dir_nullSingletonClass (f : X → M) : NullSingletonClass ((dir M).mass f) := by
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨p,hz,rfl⟩ := exists_chart_zero x
  rw [← image_singleton,(dir M).patch _ _ (measurableSet_singleton _) (singleton_subset_iff.mpr hz)]
  exact dir_ac _ (measure_singleton _)

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
