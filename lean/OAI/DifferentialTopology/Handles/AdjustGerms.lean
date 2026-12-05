module

public import OAI.DifferentialTopology.Handles.TraceIsotopy

namespace OAI

@[expose] public section

/-! Adjust collar germs independently at one point per handle, fixing cores. Reflection of the normal coordinate allowed. -/

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {M X : Type}
 [TopologicalSpace M] [SmoothRetract M] [CompactSpace M]
 [TopologicalSpace X] [SmoothRetract X] [CompactSpace X]
variable {I : Type} [Finite I] {k h : I → ℕ}
  {f : AttachingMaps k h M} {g : AttachingMaps h k X} {c : M → X}

omit [CompactSpace M] [Finite I] in
lemma AdmissibleAttachingMaps.thickening (a : AdmissibleAttachingMaps f) (i x) :
    ThickeningAt (f i) (coreSphere f i) x :=
  ⟨a.localDiffeoAt _ _ (by simp), EventuallyEq.refl _ _⟩

omit [CompactSpace M] [Finite I] in
lemma AdmissibleAttachingMaps.core_embeddingOn (a : AdmissibleAttachingMaps f) (i) : EmbeddingOn
    (coreSphere f i) univ := by
  refine ⟨fun x _ => (a.thickening i x).immersionAt,
    fun x _ y _ h => congr_arg Prod.fst (a.parameters_eq (z := (x, 0)) (w := (y, 0))
      (by simp) (by simp) h)⟩

def attachingImage (f : AttachingMaps k h M) i := f i '' closedAttachingDomain _ _

omit [CompactSpace M] [Finite I] in
lemma AdmissibleAttachingMaps.disjoint_attachingImages (a : AdmissibleAttachingMaps f) :
    Pairwise (Disjoint on attachingImage f) :=
  fun _ _ n => disjoint_left.mpr (by
    rintro _ ⟨_, v, rfl⟩ ⟨_, w, h⟩
    exact n (a.index_eq v w h.symm))

omit [CompactSpace M] [Finite I] in
lemma AdmissibleAttachingMaps.attachingImage_nhds (a : AdmissibleAttachingMaps f) i x :
    attachingImage f i ∈ 𝓝 (coreSphere f i x) :=
  (a.localDiffeoAt i (x, 0) (by simp)).image_mem_nhds
    ((continuousAt_snd.norm).eventually (ge_mem_nhds (by simp)))

omit [CompactSpace M] [Finite I] in
lemma AdmissibleAttachingMaps.relativeChartCondition (a : AdmissibleAttachingMaps f) (i x) :
    RelativeChartCondition (coreSphere f i) x (coreImages f) := by
  have y : RelativeChartCondition (coreSphere f i) x (range (coreSphere f i)) := by
    simpa using (a.core_embeddingOn i).relativeChartCondition_image isCompact_univ (mem_univ x)
  intro W u
  filter_upwards [a.attachingImage_nhds i x, y W u] with z b d e
  obtain ⟨j, t, rfl⟩ := mem_iUnion.mp e
  by_cases n : i = j
  · subst j; exact d ⟨t, rfl⟩
  exact False.elim (((a.disjoint_attachingImages n).notMem_of_mem_left b) (mem_of_mem_nhds (a.attachingImage_nhds j t)))

lemma FramedSurgery.adjust_germs {p : AttachingMaps k h M}
    (a : FramedSurgery f g c)
    (t : ∀ i, unitEuclideanSphere (k i))
    (d : ∀ i, ThickeningAt (p i) (coreSphere f i) (t i)) :
    ∃ e b c, ∃ n : FramedSurgery e b c,
      n.trace.withCylinder = a.trace.withCylinder ∧
      (∀ i, coreSphere e i = coreSphere f i) ∧
      (∀ i, e i =ᶠ[𝓝 (t i,0)] p i) := by
  have : Fintype I := Fintype.ofFinite I
  choose z m q k0 w using fun i =>
    abelianHolonomy (a.sourceAdmissible.relativeChartCondition i (t i)) (a.sourceAdmissible.attachingImage_nhds i _) (a.sourceAdmissible.thickening i _) (d i)
  obtain ⟨v, g0, v₀, e,-⟩ := ambientIsotopy_apart a.sourceAdmissible.disjoint_attachingImages q k0 Finset.univ
  let n (i : I) := LinearIsometryEquiv.refl ℝ (euclidean (k i))
  have r := a.reframe (k' := k) (h' := h) (e :=.refl I) n z
  refine ⟨_, _, _, r.cast (e := v) (d :=.refl X) g0.diffeo (IsAmbientIsotopyEnd.refl univ).diffeo,?_,?_,?_⟩
  · rw [r.cast_trace (e := v) (d :=.refl X) g0.diffeo (IsAmbientIsotopyEnd.refl univ).diffeo]
    exact (r.commutesWithCylinder.w_ambientIsotopy g0.symm (IsAmbientIsotopyEnd.refl univ)).trans
      (congr_arg Trace.withCylinder (a.trace_reframe (k' := k) (h' := h) (e :=.refl _) n z))
  · intro i
    funext x
    change v (f i (x, z i 0)) = _
    rw [map_zero]
    exact v₀ (mem_coreImages f i x)
  · intro i
    have s := (w i).filter_mono (nhds_le_nhdsSet (mem_singleton _))
    have u : ∀ᶠ x : attachingChartDomain (k i) (h i) in 𝓝 (t i,0), ‖x.2‖ ≤ 1 :=
      (continuousAt_snd.norm).eventually (ge_mem_nhds (by simp))
    filter_upwards [s, u] with x ds l
    exact (e i (Finset.mem_univ _) (show f i _ ∈ attachingImage f i from
      ⟨(x.1, z i x.2), by simpa [closedAttachingDomain] using l, rfl⟩)).trans ds

lemma FramedSurgery.match_by_isometries (a : FramedSurgery f g c)
    (u v : ∀ i, unitEuclideanSphere (k i)) :
    ∃ t : ∀ i, euclidean (k i) ≃ₗᵢ[ℝ] euclidean (k i),
      (∀ i, sphereIsometry (t i) (u i) = v i) ∧
      let r := a.reframe (k' := k) (h' := h) (e :=.refl I)
        t (fun _ => .refl ℝ _)
      r.trace.withCylinder = a.trace.withCylinder := by
  choose t d using fun i => sphereIsometry_point (u i) (v i)
  exact ⟨t, d, congr_arg Trace.withCylinder (a.trace_reframe _ _)⟩

end DifferentialTopology.Handles

end

end

end OAI
