module

public import OAI.AlgebraicGeometry.Langlands.Betti.Iso
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Function.Jacobian

/-!
Negligible sets in complex manifolds.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Betti

open Set MeasureTheory
open TopologicalSpace

variable {X Y : Type} [TopologicalSpace X] [PlotSpace X]
  [TopologicalSpace Y] [PlotSpace Y] {m n : ℕ}

/-- Negligible (in every patch), for a space of pure dimension n. -/
def PatchNull (n : ℕ) (s : Set X) : Prop :=
  ∀ e : Patch X n, volume (e.source ∩ e ⁻¹' s) = 0

namespace PatchNull
variable {s t : Set X}

lemma mono (ht : PatchNull n t) (h : s ⊆ t) : PatchNull n s :=
  fun e => measure_mono_null (inter_subset_inter_right _ (preimage_mono h)) (ht e)

lemma empty : PatchNull n (∅ : Set X) := fun e => by simp

lemma iUnion {ι : Sort*} [Countable ι] {s : ι → Set X} (hs : ∀ i, PatchNull n (s i)) :
    PatchNull n (⋃ i, s i) := fun e => by
  rw [preimage_iUnion, inter_iUnion]
  exact measure_iUnion_null fun i => hs i e

lemma union (hs : PatchNull n s) (ht : PatchNull n t) : PatchNull n (s ∪ t) :=
  fun e => by
    rw [preimage_union, inter_union_distrib_left]
    exact measure_union_null (hs e) (ht e)

lemma dense_compl [PureDim X n] (hs : PatchNull n s) : Dense sᶜ := by
  intro x
  rw [closure_compl]
  intro hx
  obtain ⟨e,z,hz,rfl⟩ := PureDim.param n x
  have h := Filter.inter_mem (e.open_source.mem_nhds hz)
    ((e.plot hz).continuousAt (mem_interior_iff_mem_nhds.mp hx))
  exact (volume.measure_pos_of_mem_nhds h).ne' (hs e)
end PatchNull

lemma volume_image_lower (hm : m < n) {s : Set (V m)} {f : V m → V n}
    (hf : ∀ z ∈ s, DifferentiableAt ℝ f z) :
    volume (f '' s) = 0 := by
  let e := Fin.castLEEmb hm.le
  let L : V n →L[ℂ] V m := .pi fun i => .proj (e i)
  have hsur : Function.Surjective L := fun x =>
    ⟨Function.extend e x 0, funext (e.injective.extend_apply x 0)⟩
  have hn : ¬ Function.Injective L := fun hi => hm.not_ge (by
    simpa [V] using LinearMap.finrank_le_finrank_of_injective (f := L.toLinearMap) hi)
  rw [← image_preimage_eq s hsur, image_image]
  apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero _
    (f' := fun z => (fderiv ℝ f (L z)).comp (L.restrictScalars ℝ))
  · exact fun z hz => ((hf _ hz).hasFDerivAt.comp z
      (L.restrictScalars ℝ).hasFDerivAt).hasFDerivWithinAt
  · intro z _
    rw [ContinuousLinearMap.det, LinearMap.det_eq_zero_iff_ker_ne_bot, Ne,
      LinearMap.ker_eq_bot]
    exact fun hi => hn fun _ _ eq => hi (congrArg (fderiv ℝ f (L z)) eq)

lemma patchNull_plot_image (hm : m < n) {s : Set (V m)} {p : V m → X}
    (hp : ∀ z ∈ s, Plot p z) :
    PatchNull n (p '' s) := by
  intro e
  have h : volume ((e.symm ∘ p) '' (s ∩ p ⁻¹' e.target)) = 0 :=
    volume_image_lower hm fun z hz =>
      (((e.holoAt_symm hz.2).plot
        (hp z hz.1)).analyticAt.restrictScalars.differentiableAt)
  refine measure_mono_null ?_ h
  rintro z ⟨hz,w,hw,he⟩
  exact ⟨w, ⟨hw, show p w ∈ _ from he.symm ▸ e.map_source hz⟩,
    by rw [Function.comp_apply, he, e.left_inv hz]⟩

lemma countable_patches (X : Type) [TopologicalSpace X] [PlotSpace X]
    [SecondCountableTopology X] (n) [PureDim X n] :
    ∃ (ι : Type) (_ : Countable ι) (e : ι → Patch X n),
      ∀ x, ∃ i, x ∈ (e i).target := by
  obtain ⟨t,ht,hc⟩ := isOpen_iUnion_countable
    (fun e : Patch X n => e.target) (fun e => e.open_target)
  refine ⟨t, ht, Subtype.val, fun x => ?_⟩
  obtain ⟨e,he,hx⟩ := mem_iUnion₂.mp
    (hc.symm ▸ mem_iUnion.mpr (PureDim.patch (n := n) x))
  exact ⟨⟨_,he⟩,hx⟩

lemma Holo.patchNull_range [SecondCountableTopology Y] [PureDim Y m]
    {f : Y → X} (hf : Holo f) (hm : m < n) :
    PatchNull n (range f) := by
  obtain ⟨ι,inst,e,h⟩ := countable_patches Y m
  have hs i : PatchNull n ((f ∘ (e i)) '' (e i).source) :=
    patchNull_plot_image hm (fun _ hz => hf.plot ((e i).plot hz))
  apply (PatchNull.iUnion hs).mono
  rintro _ ⟨y,rfl⟩
  obtain ⟨i,hy⟩ := h y
  exact mem_iUnion.mpr ⟨i, _, (e i).map_target hy, congrArg f ((e i).right_inv hy)⟩

end OAI.AlgebraicGeometry.Langlands.Betti
