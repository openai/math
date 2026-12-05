module

public import OAI.DifferentialTopology.Handles.RemoveCodimensionThree
public import OAI.DifferentialTopology.Handles.SimultaneousFingers

namespace OAI

@[expose] public section

/-! Stable commutation tests for chords missing a given closed set. -/

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {X : Type}
 [TopologicalSpace X] [SmoothRetract X]

def AgreeOutside (U Z D : Set X) : Prop := U ∩ Dᶜ = Z ∩ Dᶜ

variable {U V W D Z : Set X}
 {G : Type}[Group G] {H J : (timeParameter → X) → G} {f : timeParameter → X}
omit [TopologicalSpace X] [SmoothRetract X] in
lemma AgreeOutside.mem_iff (e : AgreeOutside U Z D) {x : X}
 (i : x ∉ D) : x ∈ U ↔ x ∈ Z :=
 ⟨fun w => (show x ∈ Z ∩ Dᶜ from e ▸ ⟨w, i⟩).1,
   fun w => (show x ∈ U ∩ Dᶜ from e.symm ▸ ⟨w, i⟩).1⟩

omit [TopologicalSpace X] [SmoothRetract X] in
lemma AgreeOutside.inter_eq {A : Set X} (e : AgreeOutside U Z D) (d : Disjoint A D) :
 U ∩ A = Z ∩ A := Set.ext fun _ =>
   ⟨fun p => ⟨(e.mem_iff (fun j => disjoint_left.mp d p.2 j)).1 p.1, p.2⟩,
    fun p => ⟨(e.mem_iff (fun j => disjoint_left.mp d p.2 j)).2 p.1, p.2⟩⟩

omit [SmoothRetract X] [TopologicalSpace X] in lemma AgreeOutside.mono_support (e : AgreeOutside U Z D) (d : D ⊆ V) :
 AgreeOutside U Z V := e.inter_eq (disjoint_compl_left.mono_right d)

omit [TopologicalSpace X] [SmoothRetract X] in lemma agreeOutside_of
   (i :∀ x, x ∉ D → (x ∈ U ↔ x ∈ Z)) : AgreeOutside U Z D :=
 Set.ext fun _ => ⟨fun a => ⟨(i _ a.2).1 a.1, a.2⟩, fun a => ⟨(i _ a.2).2 a.1, a.2⟩⟩

lemma IsProductPatch.productPatch_of_agreeOutside (m : IsProductPatch U W)
    (e : AgreeOutside U Z D) (d : Disjoint W D) :
   IsProductPatch Z W := by
 obtain ⟨a, b, f, t, rfl⟩ := m
 refine ⟨a, b, f, ⟨t.openBase, t.openFiber, t.convexBase, t.convexFiber, t.containsZero, t.diffeoOn,?_⟩, rfl⟩
 exact fun _ i =>
      (not_congr (e.mem_iff (fun u => disjoint_left.mp d (mem_image_of_mem _ i) u))).symm.trans
         (t.zeroSection_iff _ i)

structure MarkedChord.LiesIn (w : MarkedChord X) (U : Set X) : Prop where
 path : ContinuousInto w.path U
 sourceSubset : w.sourceRegion ⊆ U
 targetSubset : w.targetRegion ⊆ U

omit [SmoothRetract X] in lemma ExtendsTransport.transport_test {w : MarkedChord X}
 (a : ExtendsTransport U H J)
 (m : w.LiesIn U) (i : w.tests H) : w.tests J := by
 constructor
 rintro _ _ ⟨_, s, c, d, rfl⟩ ⟨_, t, e, f, rfl⟩
 rw[a.agreesOnPaths m.path, a.agreesOnPaths (s.mono m.sourceSubset), a.agreesOnPaths (t.mono m.targetSubset)]
 exact i.commute ⟨_, s, c, d, rfl⟩ ⟨_, t, e, f, rfl⟩

/-- Express HasChordRelation by a common fixed test over all exteriors changed within D. -/
structure StableChordRelation (U L D : Set X) (f : timeParameter → X) (y : MarkedChord X) : Prop where
 avoids : y.LiesIn (U\L)
 stable : ∀ {Z}, AgreeOutside U Z D → ExteriorChord Z f → ∀ {G : Type}[Group G] (H : (timeParameter → X) → G),
    IsPathTransport Z H → (HasChordRelation Z H f ↔ y.tests H)

def restrictedChord (U A B : Set X) (f : timeParameter → X) (a b : timeParameter) : MarkedChord X :=
   ⟨f ∘ intervalSegment a b, U ∩ A, U ∩ B⟩

variable {L A B : Set X}

lemma stableRelation_of_restriction (c : ExteriorChord U f) (v :∀ t, f t ∉ L)
 (l : IsProductPatch U A) (r : IsProductPatch U B)
 (n : L ⊆ D)
 (d : Disjoint A D) (e : Disjoint B D)
 {a b : timeParameter}
 (i : EndpointSegment A f 0 a) (j : EndpointSegment B f 1 b) :
 StableChordRelation U L D f (restrictedChord U A B f a b) := by
 refine ⟨⟨?_, fun _ p => ⟨p.1, fun z => disjoint_left.mp d p.2 (n z)⟩,
           fun _ p => ⟨p.1, fun z => disjoint_left.mp e p.2 (n z)⟩⟩,?_⟩
 · have t := c.restrict_segment i.interior j.interior
   exact ⟨t.continuous, fun _ => ⟨t.mapsInto _, v _⟩⟩
 intro Z u m G _ H h
 rw[hasChordRelation_iff (l.productPatch_of_agreeOutside u d) (r.productPatch_of_agreeOutside u e) i j h m, chordRestriction_def,←u.inter_eq d,←u.inter_eq e]
 unfold MarkedChord.tests restrictedChord
 simp

lemma exists_stable_chord_relation (c : RegularChord U f)
 (l : IsClosed L)
 (v :∀ t, f t ∉ L) :
 ∃ D ∈ 𝓝ˢ L,∃ y, StableChordRelation U L D f y := by
 obtain ⟨E, h, D, i, m⟩ := Filter.disjoint_iff.mp (disjoint_nhdsSet_nhdsSet
     (isCompact_range c.continuous).isClosed l
     (disjoint_left.mpr (by rintro _ ⟨_, rfl⟩; exact v _)))
 obtain ⟨A, a, n⟩ := c.startPatch
 obtain ⟨B, b, t⟩ := c.endPatch
 obtain ⟨_, r, x, y⟩ := n.shrink a c.startOutside (mem_nhdsSet_iff_forall.mp h _ ⟨_, rfl⟩)
 obtain ⟨_, u, z, w⟩ := t.shrink b c.endOutside (mem_nhdsSet_iff_forall.mp h _ ⟨_, rfl⟩)
 exact ⟨D, i,
    (endpointSegment_near c.continuous (r.isOpen.mem_nhds x)).exists.elim fun _ p =>
    (endpointSegment_near c.continuous (u.isOpen.mem_nhds z)).exists.elim fun _ q =>
      ⟨_, stableRelation_of_restriction c.toExteriorChord v r u (subset_of_mem_nhdsSet i)
          (m.mono_left y) (m.mono_left w) p q⟩⟩

end DifferentialTopology.Handles

end

end

end OAI
