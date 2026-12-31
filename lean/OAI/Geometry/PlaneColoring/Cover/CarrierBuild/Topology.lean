module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import Mathlib.Topology.LocallyFinite

/-! Topology for the carrier construction. -/

public section
open Set Filter _root_.Topology Metric
namespace OAI.Geometry.PlaneColoring.Cover.CarrierBuild

lemma proper_of_close {f : ℂ → ℂ} (hf : Continuous f) {ε : ℝ}
    (h : ∀ x, dist x (f x) < ε) : IsProperMap f := by
  refine isProperMap_iff_isCompact_preimage.mpr ⟨hf, ?_⟩
  intro K hK
  obtain ⟨r,hr⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  exact (isCompact_closedBall 0 (ε+r)).of_isClosed_subset
    (hK.isClosed.preimage hf) (fun x hx =>
      (dist_triangle x (f x) 0).trans (add_le_add (h x).le (mem_closedBall.mp (hr hx))))

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

lemma connected_of_image {f : X → Y} (hf : IsClosedMap f)
    {K : Set X} (hK : IsClosed K) (h : IsConnected (f '' K))
    (hfib : ∀ y ∈ f '' K, IsPreconnected (K ∩ f ⁻¹' {y})) : IsConnected K := by
  refine ⟨h.nonempty.of_image,isPreconnected_closed_iff.mpr ?_⟩
  rintro s t hs ht hst ⟨a,ha,has⟩ ⟨b,hb,hbt⟩
  obtain ⟨y,hy,⟨x,⟨hx,hxs⟩,hx'⟩,x₂,⟨hx₂,hx₂t⟩,hx₂'⟩ :=
    isPreconnected_closed_iff.mp h.isPreconnected (f '' (K ∩ s)) (f '' (K ∩ t))
      (hf _ (hK.inter hs)) (hf _ (hK.inter ht))
      (by
        rw [← image_union,← inter_union_distrib_left]
        exact image_mono (subset_inter Subset.rfl hst))
      ⟨f a,mem_image_of_mem _ ha,mem_image_of_mem _ ⟨ha,has⟩⟩
      ⟨f b,mem_image_of_mem _ hb,mem_image_of_mem _ ⟨hb,hbt⟩⟩
  obtain ⟨z,⟨hz,_⟩,hzst⟩ := isPreconnected_closed_iff.mp (hfib y hy) s t hs ht
    (inter_subset_left.trans hst) ⟨x,⟨hx,hx'⟩,hxs⟩ ⟨x₂,⟨hx₂,hx₂'⟩,hx₂t⟩
  exact ⟨z,hz,hzst⟩

/-- Closed union with a locally finite bound on indices. -/
lemma closed_union {ι : Type*} {bound : ι → Set X} (hl : LocallyFinite bound)
    {R : ι → X → Prop} (hc : ∀ i, IsClosed {x | R i x})
    (hb : ∀ i x, R i x → x ∈ bound i) : IsClosed {x | ∃ i, R i x} := by
  rw [ofPred_exists]
  exact (hl.subset (fun i => fun {_} => hb i _)).isClosed_iUnion hc

lemma closed_union_finite {ι : Type*} [Finite ι]
    {R : ι → X → Prop} (hc : ∀ i, IsClosed {x | R i x}) :
    IsClosed {x | ∃ i, R i x} := by
  rw [ofPred_exists]
  exact isClosed_iUnion_of_finite hc

end OAI.Geometry.PlaneColoring.Cover.CarrierBuild
