module

public import OAI.DifferentialTopology.Handles.FiniteCommutators
public import OAI.DifferentialTopology.Handles.TransportTests

namespace OAI

@[expose] public section

/-! Requests for finger moves, and data about the domain. -/

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {X : Type}
 [TopologicalSpace X] [SmoothRetract X]

/--
The ambient domain, initial exterior, protected set and two families of sheets for a finger
move.
-/
structure FingerDomain (U V R B P : Set X) (T : Set (timeParameter → X)) : Prop where
  dimension : HasDimension X 4
  openInner : IsOpen U
  openOuter : IsOpen V
  subset : U ⊆ V
  closedObstacle : IsClosed P
  firstSubset : R ⊆ V \ P
  secondSubset : B ⊆ V \ P
  dimensionBound : CountablyParametrized 2 (V \ U)
  thinObstacle : CountablyParametrized 2 P
  transportRelation : VanishesUnderCommutation U R B T
  finiteConditions : T.Finite
  vanishing : ∀ p ∈ T, ContinuousInto p (U ∩ P)

structure FingerRequest (U R B : Set X) where
  leftRegion : Set X
  rightRegion : Set X
  path : timeParameter → X
  leftPatch : SheetPatch U R leftRegion
  rightPatch : SheetPatch U B rightRegion
  liesIn : ContinuousInto path U
  start_mem : path 0 ∈ leftRegion
  end_mem : path 1 ∈ rightRegion

variable {U V R B P : Set X} {T : Set (timeParameter → X)}
def FingerRequest.chord (z : FingerRequest U R B) : MarkedChord X :=
    ⟨z.path, U ∩ z.leftRegion, U ∩ z.rightRegion⟩
variable {G : Type}[Group G] {H : (timeParameter → X) → G}

/-- Transport along the chord enforces the requested commutation relation. -/
def FingerRequest.ForcesCommutation (z : FingerRequest U R B) (f : timeParameter → X) :=
   ∀ {G : Type}[Group G] (H : (timeParameter → X) → G), IsPathTransport U H → HasChordRelation U H f → z.chord.tests H

lemma FingerRequest.test_iff_commutesAfterTransport {z : FingerRequest U R B} :
 z.chord.tests H ↔ CommutesAfterTransport (U ∩ z.leftRegion) (U ∩ z.rightRegion) H (z.path 0) (z.path 1) (H z.path) := .rfl

lemma fingerRequest_all (k : VanishesUnderCommutation U R B T) :
  ChordImplication U (FingerRequest.chord (U := U) (R := R) (B := B)) T univ :=
    fun H h a => k H h (fun {_ _} b c {_} d e f =>
       a ⟨_, _, _, b, c, d, e, f⟩ (mem_univ _))

lemma FingerDomain.exists_finite_requests (m : FingerDomain U V R B P T) :
 ∃ D : Finset (FingerRequest U R B), ChordImplication U (FingerRequest.chord (U := U) (R := R) (B := B)) T ↑D :=
   finite_chords_suffice m.finiteConditions (fingerRequest_all m.transportRelation)

lemma FingerRequest.ForcesCommutation.eventually_forcesCommutation {z : FingerRequest U R B}
    {f : timeParameter → X}
   (i : z.ForcesCommutation f) (c : RegularChord U f) (u : IsOpen U) :
    ∀ᶠg in compactOpenNhds univ f, ExteriorChord U g→z.ForcesCommutation g:=
   (eventually_hasChordRelation_iff c.toExteriorChord u c.startPatch c.endPatch).mono
   fun _ a e _ _ H h b => i H h ((a e H h).mp b)

end DifferentialTopology.Handles

end

end

end OAI
