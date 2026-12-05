module

public import OAI.DifferentialTopology.Handles.TraceEquivalence
public import OAI.DifferentialTopology.Handles.SurgeryDisks

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {X Y A : Type}
 [TopologicalSpace X] [CompactSpace X] [T2Space X]
 [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
 [TopologicalSpace A] [CompactSpace A] [T2Space A]

variable {I : Type}

abbrev euclidean (n : ℕ) := EuclideanSpace ℝ (Fin n)

@[simp] lemma euclidean_rank (n : ℕ) : Module.finrank ℝ (euclidean n) = n := by simp [euclidean]

abbrev attachingRegions (k m : I → ℕ) := Σ i, attachingRegion (euclidean (k i)) (euclidean (m i))
abbrev handleBlocks (k m : I → ℕ) := Σ i, handleBlock (euclidean (k i)) (euclidean (m i))
abbrev commonBoundaries (k m : I → ℕ) := Σ i, commonBoundary (euclidean (k i)) (euclidean (m i))

abbrev attachingFaces (k m : I → ℕ) : attachingRegions k m → handleBlocks k m :=
  sigmaMap (fun _ => attachingFace)
abbrev beltFaces (k m : I → ℕ) : attachingRegions m k → handleBlocks k m :=
  sigmaMap (fun _ => beltFace)
abbrev attachingEdges (k m : I → ℕ) : commonBoundaries k m → attachingRegions k m :=
  sigmaMap (fun _ => attachingEdge)
abbrev beltEdges (k m : I → ℕ) : commonBoundaries k m → attachingRegions m k :=
  sigmaMap (fun _ => beltEdge)

abbrev swapBoundaries (k m : I → ℕ) : commonBoundaries k m ≃ₜ commonBoundaries m k :=
  sigmaHomeomorph fun _ => Homeomorph.prodComm _ _
abbrev swapBlocks (k m : I → ℕ) : handleBlocks k m ≃ₜ handleBlocks m k :=
  sigmaHomeomorph fun _ => Homeomorph.prodComm _ _

lemma continuous_injective_boundaryInclusion (k m : I → ℕ) : ContinuousInjection
    (attachingEdges k m) := ContinuousInjection.sigmaMap fun _ => continuousInjection_attachingEdge

lemma gluing_handleFaces (k m : I → ℕ) :
    GluedEmbeddings (attachingEdges k m) (beltEdges k m) (attachingFaces k m) (beltFaces k m) :=
  GluedEmbeddings.sigmaMap fun _ => gluing_faces

variable {k m : I → ℕ} [Finite I]
         {l : attachingRegions k m → X} {r : attachingRegions m k → Y} {i : A → X} {j : A → Y}
         {d : commonBoundaries k m → A} {u : Trace X Y}

omit [T2Space A] in
/-- Adding a cylinder to the outgoing end of a bare family-of-handles trace
is equivalent to adding a cylinder to its incoming end. -/
lemma commutesWithCylinder_of_handleBlocks
    (ax : CompactPushout (attachingEdges k m) d l i) (bx : CompactPushout (beltEdges k m) d r j)
    (e : IsSurgeryTrace l r (attachingFaces k m) (beltFaces k m) (HasCommonPreimage i j) u) :
    CommutesWithCylinder u :=
  commutesWithCylinder ax bx e
    (fun _ => compactPushout_plug) (fun _ => compactPushout_reverse)
    (fun _ => boundaryGluing_blocks) (fun _ => boundaryGluing_reverse)

end DifferentialTopology.Handles

end

end

end OAI
