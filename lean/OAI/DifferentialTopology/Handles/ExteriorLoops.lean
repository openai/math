module

public import OAI.DifferentialTopology.Handles.MoveSheets

/-! Trivializing transport around a prescribed finite family of loops in the exterior. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {I : Type} {A : Set I} {d : I → ambientSelfMap} {U V : Set complexTwoSpace}

/-- Commutation in the exterior of transport around loops trivial in the ambient open set. -/
def CommutingLoops (U V : Set complexTwoSpace) {G : Type}[Group G]
    (H : (timeParameter → complexTwoSpace) → G) :=
 ∀ {p q : timeParameter → complexTwoSpace}, ContinuousInto p U → ContinuousInto q U → p 0 = p 1 → q 0 = q 1 → p 0 = q 0 →
   TrivialForAllTransports V p → TrivialForAllTransports V q → Commute (H p) (H q)

variable {T : Set (timeParameter → complexTwoSpace)} [Finite I] {P : Set complexTwoSpace}

theorem kill_exterior_loops
  (b : GenericDiskFamily d A V) (m : BoundaryOutside d A V)
  (o : IsOpen V) (c : IsClosed P) (l : Disjoint P (diskImages d A)) (p : CountablyParametrized 2 P)
  (s : T.Finite) (i :∀ f ∈ T, ContinuousInto f (V ∩ P))
  (law :∀ {G : Type}[Group G] (H : (timeParameter → complexTwoSpace) → G), IsPathTransport (diskExterior d A V) H → CommutingLoops (diskExterior d A V) V H →
      ∀ f ∈ T, H f = 1) :
 ∃ g : I → ambientSelfMap, GenericDiskFamily g A V ∧ BoundaryOutside g A V ∧ RelativeDiskPerturbation d g A (V\P) ∧ AllTransportsTrivialOn (diskExterior g A V) T := by
 have left := b.coveredByPatches m o c l
 have u : regularExterior d A V P ⊆ V\P := fun _ t => ⟨t.1.1, t.2⟩

 have h : FingerDomain (diskExterior d A V) V (regularExterior d A V P) (regularExterior d A V P) P T :=
    ⟨dimension_complexTwoSpace, b.trivialMeridian o, o, sdiff_subset, c, u, u,
      b.parametrizedDimension.subset (fun _ y => (diskExterior_iff y.1).mp y.2), p, fun H t v =>
         law H t (fun {_ _} => v.commute_of_patch_relations t left left), s,
      fun f x => (i f x).mono (fun _ k => ⟨⟨k.1, disjoint_left.mp l k.2⟩, k.2⟩)⟩
 obtain ⟨_, _, _, _, a⟩ := h.exists_finite_finger_moves
 obtain ⟨e, j⟩ := ExteriorFingerMoves.exists_perturbedDisks a b m
 exact ⟨_, j.generic_pushSheets, j.pushSheets_boundaryOutside, j.pushSheets_relative.mono le_rfl a.neighborhoods_subset,
         j.fingerMoves.implications _ (j.modifiedExterior o)⟩

end DifferentialTopology.Handles

end

end

end OAI
