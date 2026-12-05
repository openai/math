module

public import OAI.DifferentialTopology.Handles.AxisChords

/-! Performing a finite family of prescribed finger moves simultaneously. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {X : Type}
 [TopologicalSpace X] [SmoothRetract X]

variable {U V R B P : Set X} {T : Set (timeParameter → X)}
lemma FingerDomain.exists_pairwise_disjoint_arcs (m : FingerDomain U V R B P T)
 (D : Set (FingerRequest U R B)) (d : D.Finite) :
 ∃ g : FingerRequest U R B → fingerCoordinates → X,
   (∀ j ∈ D, FramedFingerArc U V R B P (g j) ∧ j.ForcesCommutation (axisPath (g j))) ∧
    D.PairwiseDisjoint (arcImage ∘ g) := by
 classical
 induction D, d using Set.Finite.induction_on with
 | empty => exact ⟨fun j _ => j.path 0, by simp, by simp [Set.PairwiseDisjoint]⟩
 | @insert a S i s ih =>
   obtain ⟨g, u, v⟩ := ih
   let L :=⋃j ∈ S, arcImage (g j)
   obtain ⟨p, n, e, k⟩ := a.exists_disjoint_framed_arc m
          (L:=L)
          (s.isClosed_biUnion fun j h => (u j h).1.isCompact_arcImage.isClosed)
          (countablyParametrized_biUnion s.countable fun j h => arcImage_parametrizedDimension (u j h).1.diffeoOn)
          (by simp only[L, iUnion_sdiff]; exact s.biUnion fun j h => (u j h).1.finite_intersections_outside)
   refine ⟨update g a p,?_,?_⟩
   · rintro j (rfl|b)
     · rw [update_self]; exact ⟨n, e⟩
     · rw[update_of_ne (ne_of_mem_of_not_mem b i)]; exact u _ b

   rw[pairwiseDisjoint_insert]
   constructor
   · intro j h l m b
     change Disjoint (arcImage (update g a p j)) (arcImage (update g a p l))
     rw[update_of_ne (ne_of_mem_of_not_mem h i), update_of_ne (ne_of_mem_of_not_mem m i)]
     exact v h m b
   · simp only[L, disjoint_iUnion_right] at k
     intro j _ b
     simpa[b.symm] using k j ‹_›

variable {I : Type}

structure DisjointFingerCharts (U V R B P : Set X) (z : I → FingerChart X) : Prop where
 admissible :∀ i, (z i).Admissible U V R B P
 disjoint : Pairwise fun i j => Disjoint (z i).image (z j).image

def ImpliesCommutation (U : Set X) (z : I → FingerChart X) (T : Set (timeParameter → X)) :=
  ∀ {G : Type} [Group G] (H : (timeParameter → X) → G), IsPathTransport U H →
    (∀ i, HasChordRelation U H (z i).axis) →∀ p ∈ T, H p = 1

lemma FingerDomain.exists_finger_chart_family (m : FingerDomain U V R B P T) :
 ∃ J : Type, Finite J ∧ ∃ z : J → FingerChart X,
      DisjointFingerCharts U V R B P z ∧ ImpliesCommutation U z T := by
 obtain ⟨d, s⟩ := m.exists_finite_requests
 obtain ⟨g, v, w⟩ := m.exists_pairwise_disjoint_arcs (↑d) d.finite_toSet
 have e : (↑d : Set _).PairwiseDisjoint fun r => 𝓝ˢ (arcImage (g r)) :=
   fun x i y j n => disjoint_nhdsSet_nhdsSet
       (v x i).1.isCompact_arcImage.isClosed (v y j).1.isCompact_arcImage.isClosed (w i j n)
 obtain ⟨t, a, c⟩ := e.exists_mem_filter d.finite_toSet
 choose z b h l using fun i :↥d =>
     (v i.val i.prop).1.exists_chart_in_neighborhood (a i.val)
 refine ⟨↥d, inferInstance, z, ⟨h,?_⟩,?_⟩

 · exact fun i j n => Disjoint.mono (l _) (l _) (c i.prop j.prop (Subtype.coe_injective.ne n))
 · exact fun H k u => s H k (fun r i =>
       (v r i).2 H k (by simpa only[FingerChart.axis, b] using u ⟨r, i⟩))

end DifferentialTopology.Handles

end

end

end OAI
