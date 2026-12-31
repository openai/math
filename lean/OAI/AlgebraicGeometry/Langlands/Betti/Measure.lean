module

public import OAI.MeasureTheory.Langlands.MapOrZero

public import OAI.AlgebraicGeometry.Langlands.Betti.Form.Reference
public import OAI.AlgebraicGeometry.Langlands.Betti.Null
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Function.Jacobian

/-!
Gluing the reference measure and computing on patches.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Betti

open Filter Topology Set _root_.MeasureTheory
open scoped ENNReal

lemma glueMeasure {α : Type*} [MeasurableSpace α] {ι : Type*}
    (s : ι → Set α) (hs : ∀ i, MeasurableSet (s i))
    (m : ι → Measure α)
    (h : ∀ i j, (m i).restrict (s j) = (m j).restrict (s i))
    (hh : ∀ i, (m i).restrict (s i) = m i)
    (i : ι) : (⨆ j, m j).restrict (s i) = m i := by
  have hle : (⨆ j, m j) ≤ m i + (⨆ j, m j).restrict (s i)ᶜ := by
    refine iSup_le fun j => ?_
    calc
      m j = (m j).restrict (s i) + (m j).restrict (s i)ᶜ :=
        (Measure.restrict_add_restrict_compl (hs i)).symm
      _ ≤ _ := add_le_add (by rw [h]; exact Measure.restrict_le_self)
        (Measure.restrict_mono Subset.rfl (le_iSup m j))
  refine le_antisymm ((Measure.restrict_mono Subset.rfl hle).trans ?_)
    ((hh i).ge.trans (Measure.restrict_mono Subset.rfl (le_iSup m i)))
  rw [Measure.restrict_add, hh, Measure.restrict_restrict (hs i),
    inter_compl_self, Measure.restrict_empty, add_zero]

variable {X Y : Type} [TopologicalSpace X] [PlotSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Y] [PlotSpace Y] [MeasurableSpace Y] [BorelSpace Y]

namespace Window
variable (e : Window X Y)

omit [MeasurableSpace Y] [BorelSpace Y] in
lemma ms : MeasurableSet e.source := e.open_source.measurableSet
omit [MeasurableSpace X] [BorelSpace X] in
lemma mt : MeasurableSet e.target := e.open_target.measurableSet

lemma mpre {s : Set Y} (hs : MeasurableSet s) :
    MeasurableSet (e.source ∩ e ⁻¹' s) := by
  have h := e.ms.subtype_image ((continuousOn_iff_continuous_domRestrict.mp
    e.continuousOn).measurable hs)
  change MeasurableSet (Subtype.val '' ((Subtype.val : e.source → X) ⁻¹' (e ⁻¹' s))) at h
  rwa [image_preimage_eq_inter_range, Subtype.range_val, inter_comm] at h

lemma mimg {s : Set X} (hs : MeasurableSet s) (hs' : s ⊆ e.source) :
    MeasurableSet (e '' s) := by
  rw [e.image_eq_target_inter_inv_preimage hs']
  exact e.flip.mpre hs
end Window

namespace Form

open MeasureTheory.Langlands

variable [Nice X] {n : ℕ} [PureDim X n] (e : Patch X n)

def patchMeasure : Measure X :=
  mapOrZero e ((volume.withDensity fun z => ENNReal.ofReal (weight e z)).restrict e.source)

lemma patchMeasure_apply {s : Set X} (hs : MeasurableSet s) :
    patchMeasure e s = ∫⁻ z in e.source ∩ e ⁻¹' s, ENNReal.ofReal (weight e z) := by
  rw [patchMeasure, mapOrZero_eq_map (e.continuousOn.aemeasurable e.ms),
    Measure.map_apply_of_aemeasurable
    (e.continuousOn.aemeasurable e.ms) hs,
    Measure.restrict_apply' e.ms, inter_comm, withDensity_apply _ (e.mpre hs)]

lemma patchMeasure_self : (patchMeasure e).restrict e.target = patchMeasure e := by
  ext s hs
  rw [Measure.restrict_apply hs, patchMeasure_apply e (hs.inter e.mt), patchMeasure_apply e hs]
  have h : e.source ∩ e ⁻¹' (s ∩ e.target) = e.source ∩ e ⁻¹' s :=
    Set.ext fun _ => ⟨fun h => ⟨h.1,h.2.1⟩, fun h => ⟨h.1,h.2,e.map_source h.1⟩⟩
  rw [h]

lemma patchMeasure_overlap (d : Patch X n) :
    (patchMeasure e).restrict d.target = (patchMeasure d).restrict e.target := by
  ext s hs
  rw [Measure.restrict_apply hs, Measure.restrict_apply hs,
    patchMeasure_apply e (hs.inter d.mt), patchMeasure_apply d (hs.inter e.mt)]
  let f := d.symm ∘ e
  let t := e.source ∩ e ⁻¹' (s ∩ d.target)
  have ht : MeasurableSet t := e.mpre (hs.inter d.mt)
  have hi z (hz : z ∈ t) : IsoAt f z :=
    (d.flip.isoAt hz.2.2).comp (e.isoAt hz.1)
  have hd z (hz : z ∈ t) : HasFDerivWithinAt f (fderiv ℝ f z) t z :=
    (plot_iff.mpr (hi z hz).holoAt).analyticAt.restrictScalars.differentiableAt.hasFDerivAt.hasFDerivWithinAt
  have hj : InjOn f t := fun _ hz _ hw h =>
    e.injOn hz.1 hw.1 (d.symm.injOn hz.2.2 hw.2.2 h)
  have him : f '' t = d.source ∩ d ⁻¹' (s ∩ e.target) := by
    ext w
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨d.map_target hz.2.2, show d (d.symm (e z)) ∈ s ∩ e.target from
        (d.right_inv hz.2.2).symm ▸ ⟨hz.2.1,e.map_source hz.1⟩⟩
    · rintro ⟨hw,hs',he⟩
      exact ⟨e.symm (d w),
        ⟨e.map_target he, show e (e.symm (d w)) ∈ s ∩ d.target from
          (e.right_inv he).symm ▸ ⟨hs',d.map_source hw⟩⟩,
        by rw [show f _ = d.symm (e _) from rfl, e.right_inv he, d.left_inv hw]⟩
  rw [← him, lintegral_image_eq_lintegral_abs_det_fderiv_mul _ ht hd hj]
  apply setLIntegral_congr_fun ht
  intro z hz
  have hp := (hi z hz).jac_pos
  dsimp only
  rw [weight_change hz.1 hz.2.2, abs_of_pos hp, ENNReal.ofReal_mul hp.le]
  rfl

def measure (X : Type) [TopologicalSpace X] [PlotSpace X] [MeasurableSpace X] [BorelSpace X]
    [Nice X] (n : ℕ) [PureDim X n] : Measure X :=
  ⨆ e : Patch X n, patchMeasure e

lemma restrict_target : (measure X n).restrict e.target = patchMeasure e :=
  glueMeasure _ (fun e => e.mt) patchMeasure patchMeasure_overlap patchMeasure_self e

lemma measure_image {s : Set (V n)} (hs : MeasurableSet s) (hs' : s ⊆ e.source) :
    measure X n (e '' s) = ∫⁻ z in s, ENNReal.ofReal (weight e z) := by
  have him : e '' s ⊆ e.target := image_subset_iff.mpr fun _ hz => e.map_source (hs' hz)
  rw [← inter_eq_left.mpr him, ← Measure.restrict_apply' e.mt, restrict_target,
    patchMeasure_apply e (e.mimg hs hs'), inter_comm, e.injOn.preimage_image_inter hs']

lemma restrict_image {s : Set (V n)} (hs : MeasurableSet s) (hs' : s ⊆ e.source) :
    (measure X n).restrict (e '' s) =
      Measure.map e ((volume.withDensity fun z => ENNReal.ofReal (weight e z)).restrict s) := by
  ext t ht
  have hm : MeasurableSet (s ∩ e ⁻¹' t) := by
    simpa [← inter_assoc, inter_eq_left.mpr hs'] using hs.inter (e.mpre ht)
  rw [Measure.restrict_apply ht, inter_comm, ← image_inter_preimage,
    measure_image e hm (inter_subset_left.trans hs'),
    Measure.map_apply_of_aemeasurable ((e.continuousOn.mono hs').aemeasurable hs) ht,
    Measure.restrict_apply' hs, inter_comm (e ⁻¹' t), withDensity_apply _ hm]

omit [MeasurableSpace X] [BorelSpace X] in
lemma weight_on : ContinuousOn (weight e) e.source :=
  fun _ hz => (weight_cont hz).continuousWithinAt

lemma lintegral_image {s : Set (V n)} (hs : MeasurableSet s) (hs' : s ⊆ e.source)
    {g : X → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x in e '' s, g x ∂measure X n =
    ∫⁻ z in s, ENNReal.ofReal (weight e z) * g (e z) := by
  rw [restrict_image e hs hs',
    lintegral_map' hg.aemeasurable ((e.continuousOn.mono hs').aemeasurable hs),
    restrict_withDensity hs]
  exact lintegral_withDensity_eq_lintegral_mul₀
    (((weight_on e).mono hs').aemeasurable hs).ennreal_ofReal
    (hg.comp_aemeasurable ((e.continuousOn.mono hs').aemeasurable hs))

instance : IsLocallyFiniteMeasure (measure X n) := by
  refine ⟨fun x => ?_⟩
  obtain ⟨e,z,hz,rfl⟩ := PureDim.param n x
  obtain ⟨s,hc,hs,hs'⟩ := exists_compact_subset e.open_source hz
  refine ⟨_, e.image_mem_nhds hz (mem_interior_iff_mem_nhds.mp hs), ?_⟩
  rw [measure_image e hc.measurableSet hs']
  exact Integrable.lintegral_lt_top (((weight_on e).mono hs').integrableOn_compact hc)

instance : Measure.IsOpenPosMeasure (measure X n) := by
  refine ⟨?_⟩
  rintro U hU ⟨x,hx⟩ h0
  obtain ⟨e,z,hz,rfl⟩ := PureDim.param n x
  have hs := e.continuousOn.isOpen_inter_preimage e.open_source hU
  have hp : 0 < volume (e.source ∩ e ⁻¹' U) := hs.measure_pos _ ⟨z,hz,hx⟩
  have hm := measure_mono_null
    (image_subset_iff.mpr (inter_subset_right (s := e.source) (t := e ⁻¹' U))) h0
  rw [measure_image e hs.measurableSet inter_subset_left,
    lintegral_eq_zero_iff'
      (((weight_on e).mono inter_subset_left).aemeasurable hs.measurableSet).ennreal_ofReal,
    EventuallyEq, ae_restrict_iff' hs.measurableSet] at hm
  apply hp.ne'
  simpa only [ae_iff, not_not, ofPred_mem_eq] using (show ∀ᵐ z ∂volume, z ∉ e.source ∩ e ⁻¹' U from hm.mono fun z h hz =>
    (ENNReal.ofReal_pos.mpr (weight_pos hz.1)).ne' (h hz))

lemma patchNull_zero {s : Set X} (hs : MeasurableSet s) (h : PatchNull n s) :
    measure X n s = 0 := by
  obtain ⟨ι,inst,e,hc⟩ := countable_patches X n
  have heq : s = ⋃ i, s ∩ (e i).target := by
    rw [← inter_iUnion, eq_univ_of_forall (fun x => mem_iUnion.mpr (hc x)), inter_univ]
  rw [heq]
  apply measure_iUnion_null
  intro i
  rw [← Measure.restrict_apply hs, restrict_target, patchMeasure_apply _ hs,
    Measure.restrict_eq_zero.mpr (h (e i)), lintegral_zero_measure]

end Form
end OAI.AlgebraicGeometry.Langlands.Betti
