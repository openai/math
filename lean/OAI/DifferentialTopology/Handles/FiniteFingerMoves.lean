module

public import OAI.DifferentialTopology.Handles.StableCommutators
public import OAI.DifferentialTopology.Handles.PropagateRelation

/-! Reduction to a finite family of finger moves. -/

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

def fingerArcs (o : I → FingerChart X) :=⋃i, arcImage (o i).chart
def fingerNeighborhoods (o : I → FingerChart X) :=⋃i, (o i).image

structure ModifiedExterior (o : I → FingerChart X) (p : I → FingerMove X) (U Z : Set X) : Prop where
 openExterior : IsOpen Z
 localModel : ∀ i,∀ w ∈ (o i).domain, (o i).chart w ∉ Z ↔ w ∈ fixedPanel ∪ displacedPanel (p i).height
 agreesOutside : AgreeOutside U Z (fingerNeighborhoods o)

structure SimultaneousFingers (o : I → FingerChart X) (p : I → FingerMove X) (U V R B P : Set X)
          (T : Set (timeParameter → X)) : Prop
    extends DisjointFingerCharts U V R B P o where
 crossings :∀ i, CreatesCrossing (o i) (p i)
 implications :∀ Z, ModifiedExterior o p U Z → AllTransportsTrivialOn Z T

variable {o : I → FingerChart X} {p : I → FingerMove X} {U V R B P Z D : Set X} {T : Set (timeParameter → X)}

lemma ModifiedExterior.exteriorModel_after_move (a : ModifiedExterior o p U Z) (i : I)
   (n : RegularFingerChart (o i)) (t : CreatesCrossing (o i) (p i)) : ExteriorModel (o i) (p i).height Z :=
  ⟨n, t.toAdmissibleHeight, a.openExterior, a.localModel i⟩

lemma RegularFingerChart.arc_subset_chart (z : I) (a : RegularFingerChart (o z)) :
    DifferentialTopology.Handles.arcImage (o z).chart ⊆ (o z).image := image_mono a.axis_subset_domain

lemma DisjointFingerCharts.neighborhoods_subset (z : DisjointFingerCharts U V R B P o) :
    fingerNeighborhoods o ⊆ V \ P :=
 iUnion_subset fun i => (z.admissible i).chartImage_subset
lemma DisjointFingerCharts.arcs_subset_neighborhoods (z : DisjointFingerCharts U V R B P o) :
    fingerArcs o ⊆ fingerNeighborhoods o :=
 iUnion_mono fun i => RegularFingerChart.arc_subset_chart i (z.admissible i).toRegularFingerChart
lemma DisjointFingerCharts.off_axis_avoids_arcs (z : DisjointFingerCharts U V R B P o) (i : I) {x : ℝ}
    (q : InPositiveRadius (o i) x) (n : x ≠ 0) (t : timeParameter) : originalChord (o i) x t ∉ fingerArcs o := by
 intro j
 obtain ⟨j, h⟩ := mem_iUnion.mp j
 by_cases y : i = j
 · subst j; exact (z.admissible i).toRegularFingerChart.chord_avoids_arc q n t h
 exact disjoint_left.mp (z.disjoint y)
   ((z.admissible i).toRegularFingerChart.chord_mem_chart q t) (RegularFingerChart.arc_subset_chart j (z.admissible j).toRegularFingerChart h)

lemma DisjointFingerCharts.outside_fingerArcs (z : DisjointFingerCharts U V R B P o) {x : X}
    (i : x ∈ U ∩ P) : x ∈ U\fingerArcs o := ⟨i.1, fun h => (z.neighborhoods_subset (z.arcs_subset_neighborhoods h)).2 i.2⟩

variable {x : I → ℝ}
lemma ModifiedExterior.agrees_outside_support (a : ModifiedExterior o p U Z)
    (m : DisjointFingerCharts U V R B P o)
    (t :∀ i, SupportedHeight (o i) (p i) D (x i)) :
    AgreeOutside U Z D := by
 refine agreeOutside_of ?_
 intro y i
 by_cases h : y ∈ fingerNeighborhoods o
 swap
 · exact a.agreesOutside.mem_iff h
 obtain ⟨j, c⟩ := mem_iUnion.mp h
 obtain ⟨s, u, rfl⟩ := c
 refine not_iff_not.mp ?_
 rw[((m.admissible j).incidence s u).panel_iff, a.localModel _ _ u]
 have v : s ∈ movingPanel ↔ s ∈ displacedPanel (p j).height := by
   by_cases r : (p j).height s.2 = 1
   · simp[movingPanel, displacedPanel, r]
   obtain ⟨n, k⟩ := (t j).supportControl _ u.2 r
   exact iff_of_false
      (fun e => i (show (o j).chart s ∈ D from (show s = (1, s.2) from Prod.ext e.1 rfl).symm ▸ n))
      (fun e => i (show (o j).chart s ∈ D from
           (show s = ((p j).height s.2, s.2) from Prod.ext e.1 rfl).symm ▸ k))
 simp only[mem_union, v]

variable [Finite I]

lemma DisjointFingerCharts.isCompact_fingerArcs (m : DisjointFingerCharts U V R B P o) :
    IsCompact (fingerArcs o) :=
   isCompact_iUnion fun i => isCompact_axis.image_of_continuousOn
       ((m.admissible i).diffeoOn.mono (m.admissible i).toRegularFingerChart.axis_subset_domain).cont
lemma DisjointFingerCharts.parametrizedDimension (m : DisjointFingerCharts U V R B P o) :
    CountablyParametrized 1 (fingerArcs o) :=
   countablyParametrized_iUnion fun i => arcImage_parametrizedDimension ((m.admissible i).diffeoOn.mono (m.admissible i).toRegularFingerChart.axis_subset_domain)

lemma DisjointFingerCharts.stableChordRelations (m : DisjointFingerCharts U V R B P o) (w : IsOpen U)
    (r :∀ i, InPositiveRadius (o i) (x i)) (n :∀ i, x i ≠ 0) :
    ∃ D : I → Set X, ∃ y : I → MarkedChord X, ∀ i, D i ∈ 𝓝ˢ (fingerArcs o) ∧
       StableChordRelation U (fingerArcs o) (D i) (originalChord (o i) (x i)) (y i) := by
 choose D t y s using fun i => exists_stable_chord_relation
    (((m.admissible i).exterior_before_move w).regularChord (r i) one_ne_zero)
    m.isCompact_fingerArcs.isClosed (m.off_axis_avoids_arcs i (r i) (n i))
 exact ⟨D, y, fun i => ⟨t i, s i⟩⟩

lemma DisjointFingerCharts.chordImplication_on_complement (m : DisjointFingerCharts U V R B P o)
    (v : FingerDomain U V R B P T)
    (l : ImpliesCommutation U o T)
    (r :∀ i, InPositiveRadius (o i) (x i))
    (E : I → Set X) (y : I → MarkedChord X)
    (b :∀ i, StableChordRelation U (fingerArcs o) (E i) (originalChord (o i) (x i)) (y i)) :
    ChordImplication (U\fingerArcs o) y T univ := by
 intro G _ H h k q i
 obtain ⟨J, n, j⟩ := extend_transport_across_thin_set v.dimension m.parametrizedDimension (by decide) v.openInner
      (v.openInner.sdiff m.isCompact_fingerArcs.isClosed) h
 rw [←j.agreesOnPaths ((v.vanishing _ i).mono fun _ s => m.outside_fingerArcs s)]
 refine l _ n ?_ _ i
 intro a
 exact ((m.admissible a).chordRelation_iff_axis v.openInner (r a) n).1
   (((b a).stable rfl (((m.admissible a).exterior_before_move v.openInner).regularChord (r a) one_ne_zero).toExteriorChord J n).2
      (j.transport_test (b a).avoids (k a trivial)))

abbrev SetNeighborhood (L : Set X) : Type := {D : Set X//D ∈ 𝓝ˢ L}

instance (L : Set X) : Nonempty (SetNeighborhood L) := ⟨⟨_, univ_mem⟩⟩

instance (L : Set X) : IsCodirectedOrder (SetNeighborhood L) :=
   ⟨fun i j => ⟨⟨_, inter_mem i.prop j.prop⟩, inter_subset_left, inter_subset_right⟩⟩

def attainableExteriors (o : I → FingerChart X) (x : I → ℝ) (U : Set X)
    (d : SetNeighborhood (fingerArcs o)) : Set (Set X) :=
    {Z|∃ p, (∀ i, SupportedHeight (o i) (p i) d.val (x i)) ∧ ModifiedExterior o p U Z}

lemma DisjointFingerCharts.eventually_preserves_transport_relations
    (m : DisjointFingerCharts U V R B P o)
    (v : FingerDomain U V R B P T)
    (l : ImpliesCommutation U o T)
    (r :∀ i, InPositiveRadius (o i) (x i)) (n :∀ i, x i ≠ 0) :
    ∀ᶠd:SetNeighborhood (fingerArcs o) in atBot,∀Z∈attainableExteriors o x U d,AllTransportsTrivialOn Z T:=by
  obtain ⟨D, y, b⟩ := m.stableChordRelations v.openInner r n
  refine eventually_trivial_transport v.finiteConditions (m.chordImplication_on_complement v l r D y (fun i => (b i).2)) ?_ ?_
  · intro K k j
    have a : Kᶜ ∈ 𝓝ˢ (fingerArcs o) := k.isClosed.isOpen_compl.mem_nhdsSet.mpr
         (fun _ i z => (j z).2 i)
    filter_upwards[eventually_le_atBot (⟨_, a⟩ : SetNeighborhood (fingerArcs o))] with d e Z i w z
    obtain ⟨p, t, s⟩ := i
    exact ((s.agrees_outside_support m t).mem_iff (fun i => e i z)).1 (j z).1

  intro i
  filter_upwards[eventually_le_atBot (⟨_, (b i).1⟩ : SetNeighborhood (fingerArcs o))] with d e Z j
  obtain ⟨p, t, s⟩ := j
  intro G _ H h
  have a := (t i).toCreatesCrossing
  have u := s.exteriorModel_after_move i (m.admissible i).toRegularFingerChart a
  exact ((b i).2.stable ((s.agrees_outside_support m t).mono_support e)
        ((by rw[←movingChord_eq_of_height_one _ (t i).equalsOne]; exact
           (u.regularChord (r i) (fun n => one_ne_zero ((t i).equalsOne.symm.trans n))).toExteriorChord)) H h).1
      (a.chordRelation_of_crossing u (r i) (t i).equalsOne h)

/-- A finite family of finger moves realizing the prescribed commutation conditions. -/
theorem FingerDomain.exists_finite_finger_moves (m : FingerDomain U V R B P T) :
    ∃ I : Type, Finite I ∧ ∃ (o : I → FingerChart X) (p : I → FingerMove X), SimultaneousFingers o p U V R B P T := by
 obtain ⟨I, u, o, q, t⟩ := m.exists_finger_chart_family
 let x := fun i => (o i).radius/2
 have r :∀ i, 0<x i := fun i => half_pos (q.admissible i).radius_pos
 obtain ⟨d, h⟩ := (q.eventually_preserves_transport_relations m t
    (fun i => ⟨(r i).le, half_lt_self (q.admissible i).radius_pos⟩)
    (fun i => (r i).ne')).exists
 choose p v using fun i => (q.admissible i).toRegularFingerChart.exists_supported_height
    (nhdsSet_mono (show _ ⊆ fingerArcs o from subset_iUnion _ i) d.prop)
    (r i).ne'
 exact ⟨I, u, o, p, q, fun i => (v i).toCreatesCrossing, fun Z y => h _ ⟨_, v, y⟩⟩

end DifferentialTopology.Handles

end

end

end OAI
