module

public import OAI.DifferentialTopology.Handles.SumFamilies
public import OAI.DifferentialTopology.AmbientTransversality
public import OAI.DifferentialTopology.Handles.ResizeTrace

namespace OAI

@[expose] public section

/-! Disjoint attaching data move. -/

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {X : Type}
 [TopologicalSpace X] [SmoothRetract X] [CompactSpace X]
variable {I J : Type} [Finite I] [Finite J] {k h : I → ℕ} {s t : J → ℕ}
  {f : AttachingMaps k h X}
  {z : AttachingMaps s t X}

omit [CompactSpace X] [Finite I] in
lemma AdmissibleAttachingMaps.core_smoothAt (a : AdmissibleAttachingMaps f) (i x) :
    SmoothAt (coreSphere f i) x :=
  ((SmoothAt.id x).mk (.const _ 0)).thenComp (a.localDiffeoAt i _ (by simp)).smoothAt

/-- Transversality to the core spheres of the other attaching family. -/
lemma AdmissibleAttachingMaps.transverse_core_spheres (a : AdmissibleAttachingMaps f)
    (b : AdmissibleAttachingMaps z) :
    ∃ᶠ g in compactOpenNhds (univ : Set X) id,
      ∃ e : X ≃ₜ X, ⇑e = g ∧ IsAmbientIsotopyEnd e univ ∧
        ∀ i j x y, localDim x + localDim y ≤ localDim (coreSphere z j y) →
         e (coreSphere f i x) = coreSphere z j y →
         TransverseAt (⇑e ∘ coreSphere f i) (coreSphere z j) x y := by
  let A (i) := parametrizeMap (coreSphere f i)
  let B (j) := parametrizeMap (coreSphere z j)
  refine (frequently_transverse_isotopy (K := (univ : Set X)) isCompact_univ (U := univ) univ_mem
      (Set.countable_range A) (Set.countable_range B)).mono ?_
  rintro _ ⟨e, rfl, d, w⟩
  refine ⟨_, rfl, d, fun i j x y => ?_⟩
  exact w _ (mem_range_self i) _ (mem_range_self j) x y
    (a.core_smoothAt i x) (b.core_smoothAt j y) trivial

lemma AdmissibleAttachingMaps.move_to_disjoint_cores (a : AdmissibleAttachingMaps f)
    (b : AdmissibleAttachingMaps z) {n}
    (u : HasDimension X n) (p : ∀ i j, k i + s j ≤ n+1) :
    ∃ᶠ g in compactOpenNhds (univ : Set X) id,
      ∃ e : X ≃ₜ X, ⇑e = g ∧ IsAmbientIsotopyEnd e univ ∧ Disjoint (coreImages (mapAttachingFamily e f)) (coreImages z) := by
  refine (a.transverse_core_spheres b).mono ?_
  rintro _ ⟨e, rfl, d, w⟩
  refine ⟨_, rfl, d, disjoint_left.mpr ?_⟩
  intro r h l
  obtain ⟨i, x, rfl⟩ := mem_iUnion.mp h
  obtain ⟨j, y, r⟩ := mem_iUnion.mp l
  have a := size_unitSphere x
  have b := size_unitSphere y
  simp only [euclidean_rank] at a b
  specialize p i j
  have c := (w i j x y (by rw [u]; omega) r.symm).size_le
  rw [u] at c
  omega

omit [CompactSpace X] in
lemma AdmissibleAttachingMaps.small (a : AdmissibleAttachingMaps f) {U} (w : U ∈ 𝓝ˢ (coreImages f)) :
    ∀ᶠ r in 𝓝 (0:ℝ), range (attachingMap (resized r f)) ⊆ U := by
  have d : ∀ᶠ r in 𝓝 (0:ℝ), ∀ i z, attachingMap (resized r f) ⟨i,z⟩ ∈ U := by
    rw [eventually_all]
    intro i
    suffices v : ∀ᶠ r in 𝓝 (0:ℝ), ∀ x ∈ closedAttachingDomain (k i) (h i), f i (rescaleNormal r x) ∈ U from
      v.mono fun _ h z => h _ (attachingCoordinates_closedAttachingDomain z)
    apply (compact_closedAttachingDomain _ _).eventually_uniform_on_compact
    intro z _
    exact (((smooth_rescaleNormal 0).thenComp (g := f i)
        (a.localDiffeoAt i (rescaleNormal 0 z) (by simp [rescaleNormal])).smoothAt).continuousAt.tendsto) (show U ∈ 𝓝 (f i (rescaleNormal 0 z)) from by
      simp only [rescaleNormal, zero_smul]
      exact nhds_le_nhdsSet (mem_coreImages f i z.1) w)
  exact d.mono fun _ v => range_subset_iff.mpr fun z => v _ _

omit [CompactSpace X] in
lemma AdmissibleAttachingMaps.disjoint_after_resizing (a : AdmissibleAttachingMaps f)
    (b : AdmissibleAttachingMaps z)
    (v : Disjoint (coreImages f) (coreImages z)) :
    ∀ᶠ r in 𝓝 (0:ℝ), DisjointAttachments (resized r f) (resized r z) := by
  obtain ⟨U, V, s, t, m, n, d⟩ := normal_separation a.isCompact_coreImages.isClosed b.isCompact_coreImages.isClosed v
  filter_upwards [a.small (s.mem_nhdsSet.mpr m), b.small (t.mem_nhdsSet.mpr n)]
    with r p q x y e
  exact disjoint_left.mp d (p ⟨x, e⟩) (q ⟨y, rfl⟩)

end DifferentialTopology.Handles

end

end

end OAI
