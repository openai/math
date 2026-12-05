module

public import OAI.DifferentialTopology.Handles.WhitneyDisk.FramedChart
public import OAI.DifferentialTopology.Handles.DiskFillingCriterion

/-! The framing at the right endpoint of the boundary arcs. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles.WhitneyDisk

variable {M : Type}
 [TopologicalSpace M] [SmoothRetract M]

variable {N : Type}
 {A B D : Set M} {q : M → complexTwoSpace}
 {J : N → complexTwoSpace → M}
 {r : ℝ} {U : Set complexTwoSpace}

namespace FramedNeighborhood
variable (h : FramedNeighborhood A B D q J r U) (i : N)
def rightChart (q : M → complexTwoSpace) (J : N → complexTwoSpace → M) (i : N) :
    ambientSelfMap := q ∘ J i ∘ cornerChart true

include h
lemma eventually_right_corner_chart :
    ∀ᶠd in 𝓝[>] 0, MapsTo (cornerChart true) (puncturedBidisk d) (modelExterior U) ∧
       DiffeoOn (cornerChart true) (puncturedBidisk d) ∧
     ∀ x ∈ puncturedBidisk d, (cornerChart true x ∈ openCollar r ↔ PositiveRays x) ∧ cornerChart true x ∉ scaledDiskChart r '' attachingCircle := by

 obtain ⟨W, o, v, j⟩ := (cornerChart_localDiffeoAt true).diffeoOn_singleton.extends_to_open isCompact_singleton

 have x : cornerChart true 0 ∈ U := cornerChart_zero _ ▸ h.containsCollar (bigonBoundary_truncatedBigon (corner_mem_both_sheets _).1)
 filter_upwards [eventually_bidisk_subset (o.mem_nhds (singleton_subset_iff.mp v)),
   eventually_on_bidisk ((cornerChart_localDiffeoAt true).smoothAt.continuousAt.eventually <| h.openDomain.eventually_mem x),
   cornerChart_avoids_sheets true h.radius_pos] with d z m k using
    ⟨fun _ a => ⟨m _ a, (k _ a).1, (k _ a).2.1⟩, j.mono z, fun _ a => (k _ a).2.2⟩

lemma mem_collarUnion_iff {x} (a : x ∈ modelExterior U) :
    ((q ∘ J i) x ∈ collarUnion h.boundaryCollar ↔ x ∈ openCollar r) := by
 refine ⟨fun y =>?_, fun l => mem_iUnion.mpr ⟨i, x, l, rfl⟩⟩
 obtain ⟨j, z, m, e⟩ := mem_iUnion.mp y
 by_cases v : i = j
 · subst j
   exact ((h.diffeoOn_modelExterior i).injOn (h.collar_subset_modelExterior m) a e) ▸ m
 exact (disjoint_left.mp (h.pairwise_disjoint_chart_images v) ⟨x, a, rfl⟩ ⟨z, h.collar_subset_modelExterior m, e⟩).elim
lemma mem_collar_interior {x} (a : x ∈ openCollar r) (b : x ∉ scaledDiskChart r '' attachingCircle) :
    (q ∘ J i) x ∈ (h.boundaryCollar i).interiorSupport := by
 rw [show (h.boundaryCollar i).interiorSupport = (q ∘ J i ∘ scaledDiskChart r) '' diskExterior from h.outerRegion_eq_image i,
     show _ ∘ _ ∘ _ = _ from (comp_assoc q _ _).symm, image_comp]

 exact mem_image_of_mem _ <| (outer_openCollar h.radius_pos).le ⟨a, b⟩

variable [Finite N][Nonempty M]
lemma cornerTorusCondition : CornerTorusCondition h.boundaryCollar (rightChart q J) := by
 refine ⟨h.eventually_right_corner_chart.mono (fun _ ⟨m, s, v⟩ i =>
    ⟨s.join (h.diffeoOn_modelExterior i) m, fun _ a =>
      ⟨h.mapsTo_exteriorImage i (m a), (h.mem_collarUnion_iff i (m a)).trans (v _ a).1,
        fun u => h.mem_collar_interior i ((v _ a).1.mpr u) (v _ a).2⟩⟩),
    h.eventually_right_corner_chart.mono (fun _ ⟨m, _, _⟩ _ _ n =>
      (h.pairwise_disjoint_chart_images n).mono
        (by dsimp only; rw[rightChart,←comp_assoc, image_comp]; exact image_mono <|image_subset_iff.mpr m)
        (by dsimp only; rw[rightChart,←comp_assoc, image_comp]; exact image_mono <|image_subset_iff.mpr m)),?_⟩

 obtain ⟨e, s, w, b⟩ := h.sheets.exists_exterior_chart
 intro K v k
 rw[←w] at v
 have c : IsClosed (e.symm '' K) :=
    (k.image_of_continuousOn <| e.continuousOn_symm.mono v).isClosed
 rw[eventually_all]
 intro i
 have j : cornerChart true 0 ∈ inFirstPlane bigonBoundary := by rw[cornerChart_zero]; exact (corner_mem_both_sheets _).1
 have n : J i (cornerChart true 0) ∉ e.symm '' K := by
    rintro ⟨x, y, r⟩
    have g : J i (cornerChart true 0) ∈ commonExterior A B := s ▸ r ▸ e.map_target (v y)
    exact ((h.mem_collar_iff i (bigonBoundary_truncatedBigon j)).mpr g).2 j

 have : ContinuousAt (J i ∘ cornerChart true) 0 :=
    ((h.charts_diffeoOn i).smoothAt _ (h.containsCollar <| bigonBoundary_truncatedBigon j)).continuousAt.comp (cornerChart_localDiffeoAt true).smoothAt.continuousAt
 filter_upwards[h.eventually_right_corner_chart, eventually_on_bidisk <|this.eventually (c.isOpen_compl.eventually_mem n)]
   with d m a
 apply disjoint_left.mpr
 rintro _ ⟨x, y, rfl⟩ z
 exact a _ y ⟨_, z, by rw [rightChart, ←b, comp_apply, e.left_inv (s.symm ▸ h.mapsTo_commonExterior i (m.1 y))]⟩

lemma ambientTowerDomain : AmbientTowerDomain h.boundaryCollar :=
    h.cornerTorusCondition.ambientTowerDomain_of_disjoint_collars h.sheets.isOpen_exteriorImage h.sheets.inessential h.disjoint_collars

end FramedNeighborhood

end DifferentialTopology.Handles.WhitneyDisk

end

end

end OAI
