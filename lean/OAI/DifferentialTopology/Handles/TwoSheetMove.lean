module

public import OAI.DifferentialTopology.Handles.FiniteFingerMoves
public import OAI.DifferentialTopology.Handles.LoadedIntersections

/-! A finger move between two distinguished sheets of a system. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {X : Type}
 [TopologicalSpace X] [SmoothRetract X]

variable {I : Type}

lemma combine_isotopies_finite_set {w:I→Set X}{d:I→X≃ₜX}
 (h : Pairwise fun i j => Disjoint (w i) (w j))
 (k :∀ i, IsAmbientIsotopyEnd (d i) (w i))
 (S : Set I) (s : S.Finite) :
 ∃e:X≃ₜX, IsAmbientIsotopyEnd e (⋃i∈S,w i) ∧ ∀i∈S, EqOn ⇑e ⇑(d i) (w i):=by
 induction S, s using Set.Finite.induction_on with
 | empty => exact ⟨_, IsAmbientIsotopyEnd.refl _, by simp⟩
 | @insert a S i _ ih =>
   obtain ⟨e, b, c⟩ := ih
   have v : Disjoint (w a) (⋃j ∈ S, w j) := by
       simp only[disjoint_iUnion_right]
       exact fun _ j => h (Ne.symm (ne_of_mem_of_not_mem j i))
   rw[biUnion_insert]
   refine ⟨_, ((k a).weaken subset_union_left).trans (b.weaken subset_union_right),?_⟩
   rintro t (rfl|m) x q
   · exact b.fixed_outside _ (fun y => disjoint_left.mp v ((k t).mapsTo_support q) y)
   · exact show e (d a x) = d t x from
      ((k a).fixed_outside _ (fun y => disjoint_left.mp v y (mem_biUnion m q))).symm ▸ (c t m q)

lemma combine_isotopies_of_disjoint [Finite I]
 {w:I→Set X}{d:I→X≃ₜX}
 (h : Pairwise fun i j => Disjoint (w i) (w j))
 (k :∀ i, IsAmbientIsotopyEnd (d i) (w i)) :
 ∃e:X≃ₜX, IsAmbientIsotopyEnd e (⋃i,w i) ∧ ∀i, EqOn ⇑e ⇑(d i) (w i):=by
 simpa using combine_isotopies_finite_set h k univ finite_univ

variable {U A C R B V P : Set X} {o : I → FingerChart X} {p : I → FingerMove X} {T : Set (timeParameter → X)}

/-- The two sheets and their common exterior. Each specified region avoids the opposite sheet. -/
structure TwoSheetExterior (A C U R B : Set X) : Prop where
 complement : U = (A ∪ C)ᶜ
 firstDisjoint : Disjoint R C
 secondDisjoint : Disjoint B A
 firstClosed : IsClosed A
 secondClosed : IsClosed C

def StandardSheets (A C : Set X) (o : FingerChart X) (Z : Set fingerCoordinates) :=
 A ∩ o.image = sheetImage o fixedPanel ∧ C ∩ o.image = sheetImage o Z

omit [SmoothRetract X] [TopologicalSpace X] in lemma localSheet_eq {o : FingerChart X} {Z : Set fingerCoordinates}
 (i :∀ q ∈ o.domain, o.chart q ∈ A ↔ q ∈ Z) :
 A ∩ o.image = sheetImage o Z := by
 unfold sheetImage FingerChart.image
 rw [←image_preimage_inter]
 congr 1
 ext v
 exact ⟨fun p => ⟨p.2, (i v p.2).1 p.1⟩, fun p => ⟨(i v p.1).2 p.2, p.1⟩⟩

lemma FingerChart.Admissible.panelIncidence_before_move {o : FingerChart X}
 (n : TwoSheetExterior A C U R B)
 (m : o.Admissible U V R B P) :
 StandardSheets A C o movingPanel := by
 have l (q : fingerCoordinates) (i : q ∈ o.domain) :
    (o.chart q ∈ A ↔ q ∈ fixedPanel) ∧ (o.chart q ∈ C ↔ q ∈ movingPanel) := by
    have s := m.incidence q i
    have t := s.panel_iff
    rw[n.complement, mem_compl_iff, not_not] at t
    have L := fun r => disjoint_left.mp n.firstDisjoint (s.fixedSheet r)
    have D := fun r => disjoint_left.mp n.secondDisjoint (s.movingSheet r)
    rw[mem_union, mem_union] at t
    exact ⟨⟨fun a => (t.mp (.inl a)).resolve_right (fun r => D r a),
            fun r => (t.mpr (.inl r)).resolve_right (L r)⟩,
           ⟨fun b => (t.mp (.inr b)).resolve_left (fun r => L r b),
            fun r => (t.mpr (.inr r)).resolve_left (D r)⟩⟩
 exact ⟨localSheet_eq (fun _ i => (l _ i).1), localSheet_eq (fun _ i => (l _ i).2)⟩

lemma ambientIsotopy_preserves {e:X≃ₜX}
 (a : IsAmbientIsotopyEnd e U) : e '' U = U :=
 Subset.antisymm (image_subset_iff.2 a.mapsTo_support)
     (fun _ i => ⟨_, a.symm.mapsTo_support i, e.apply_symm_apply _⟩)

lemma CreatesCrossing.panelIncidence_after_move {o:FingerChart X}{p:FingerMove X}{e:X≃ₜX}
 (n : StandardSheets A C o movingPanel) (t : CreatesCrossing o p)
 (m : RegularFingerChart o) (u : EqOn ⇑e ⇑p.homeomorph o.image) :
 StandardSheets A (e '' C) o (displacedPanel p.height) := by
 refine ⟨n.1,?_⟩
 have h : e '' (C ∩ o.image) = _ := image_inter e.injective
 rw[u.image_eq, ambientIsotopy_preserves t.ambientIsotopy] at h
 rw[←h, (u.mono inter_subset_right).image_eq, n.2, t.displacedPanel_eq_image m]

lemma StandardSheets.complement_iff_panel_union {o : FingerChart X} {p : FingerMove X}
 (z : StandardSheets A C o (displacedPanel p.height))
 (m : RegularFingerChart o) (w : fingerCoordinates) (i : w ∈ o.domain) :
 o.chart w ∉ (A ∪ C)ᶜ ↔ w ∈ fixedPanel ∪ displacedPanel p.height := by
 rw[mem_compl_iff, not_not, mem_union, mem_union,
    ←m.mem_sheetImage_iff i,←m.mem_sheetImage_iff (Z := displacedPanel p.height) i,←z.1,←z.2,
    mem_inter_iff, mem_inter_iff]
 simp [show o.chart w ∈ o.image from mem_image_of_mem _ i]

lemma SimultaneousFingers.exists_simultaneous_displacement [Finite I]
 (h : SimultaneousFingers o p U V R B P T)
 (a : TwoSheetExterior A C U R B) :
 ∃e:X≃ₜX, IsAmbientIsotopyEnd e (fingerNeighborhoods o) ∧
     (∀ i, StandardSheets A (e '' C) (o i) (displacedPanel (p i).height)) ∧ ModifiedExterior o p U (A ∪ e '' C)ᶜ := by
 obtain ⟨e, s, t⟩ := combine_isotopies_of_disjoint h.disjoint (fun i => (h.crossings i).ambientIsotopy)
 have y :∀ i, StandardSheets A (e '' C) (o i) (displacedPanel (p i).height) := fun i =>
   (h.crossings i).panelIncidence_after_move ((h.admissible i).panelIncidence_before_move a) (h.admissible i).toRegularFingerChart (t i)
 refine ⟨e, s, y, ⟨(a.firstClosed.union (e.isClosedMap C a.secondClosed)).isOpen_compl,
       fun i => (y i).complement_iff_panel_union (h.admissible i).toRegularFingerChart, agreeOutside_of ?_⟩⟩
 intro x i
 rw [a.complement, mem_compl_iff, mem_compl_iff, mem_union, mem_union,
       (show image ⇑e = preimage ⇑e.symm from Homeomorph.image_symm e.symm), mem_preimage,
      s.symm.fixed_outside _ i]

lemma SimultaneousFingers.transverse_after_displacement {Y Z : Type}
  [TopologicalSpace Y][SmoothRetract Y][TopologicalSpace Z][SmoothRetract Z]
  {e:X≃ₜX}{f:Y→X}{g:Z→X}{u:Y}{v:Z}
  (h : SimultaneousFingers o p U V R B P T)
  (a : IsAmbientIsotopyEnd e (fingerNeighborhoods o))
  (k :∀ i, StandardSheets A (e '' C) (o i) (displacedPanel (p i).height))
  (r : range f ⊆ A) (w : range g ⊆ C)
  (s : ImmersionAt f u) (t : ImmersionAt g v)
  (d : localDim u = 2) (n : localDim v = 2)
  (q : f u = g v → TransverseAt f g u v)
  (l : f u = e (g v)) : TransverseAt f (e ∘ g) u v := by
 by_cases y : f u ∈ fingerNeighborhoods o
 · obtain ⟨i, j⟩ := mem_iUnion.mp y
   have z := h.admissible i
   exact (h.crossings i).transverse_crossing z.toRegularFingerChart s (t.join (a.localDiffeoAt _).toImmersionAt) l d n
     ((s.smoothAt.continuousAt.eventually (z.isOpen_chartImage.eventually_mem j)).mono fun _ j =>
       (k i).1 ▸ ⟨r (mem_range_self _), j⟩)
     ((((e.continuous.tendsto _).comp t.smoothAt.continuousAt).eventually
        (z.isOpen_chartImage.eventually_mem (l ▸ j))).mono fun _ b => (k i).2 ▸ ⟨mem_image_of_mem e (w (mem_range_self _)), b⟩)

 have z : g v ∉ fingerNeighborhoods o := fun i => y (l.symm ▸ a.mapsTo_support i)
 exact (q (l.trans (a.fixed_outside _ z))).congrNear (.refl ..)
      (t.smoothAt.continuousAt.eventually (a.germ.filter_mono (nhds_le_nhdsSet (show g v ∈ (fingerNeighborhoods o)ᶜ from z))))

end DifferentialTopology.Handles

end

end

end OAI
