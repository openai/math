module

public import OAI.DifferentialTopology.Handles.TrivialLevel

namespace OAI

@[expose] public section

/-! Constructors for a trace consisting of a single surgery. -/

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {X Y : Type}
 [TopologicalSpace X] [SmoothRetract X] [CompactSpace X]
 [TopologicalSpace Y] [SmoothRetract Y] [CompactSpace Y]

abbrev SingleAttachingMap (p q : ℕ) (X : Type) := attachingChartDomain p q → X
abbrev singletonAttachment {p q} (f : SingleAttachingMap p q X) : AttachingMaps
    (constantIndex Unit p) (constantIndex Unit q) X :=
 fun _ => f

variable {p q : ℕ} {f : SingleAttachingMap p q X} {g : SingleAttachingMap q p Y} {c : X → Y}

def singletonFamilyEquiv (A : Type) [TopologicalSpace A] : A ≃ₜ (Σ _ : Unit, A) where
 toFun a := ⟨(), a⟩
 invFun z := z.2
 left_inv _ := rfl
 right_inv _ := rfl
 continuous_toFun := (continuousInjection_sigma (fun _ : Unit => A) ()).continuous
 continuous_invFun := continuous_sigma_iff.mpr fun _ => continuous_id

abbrev singleAttachingMap (f : SingleAttachingMap p q X) := f ∘ attachingCoordinates
abbrev singleEdgeInExterior (a : AdmissibleAttachingMaps (singletonAttachment f))
    (z : commonBoundary (euclidean p) (euclidean q)) := a.edgeInExterior ⟨(), z⟩

omit [CompactSpace X] in
lemma single_admissibleAttachments
   (a : ∀ z : attachingChartDomain p q, ‖z.2‖ ≤ 1 → LocalDiffeoAt f z)
   (b : Injective (singleAttachingMap f)) : AdmissibleAttachingMaps (singletonAttachment f) :=
  ⟨fun _ => a, (show Injective ((singleAttachingMap f) ∘ (singletonFamilyEquiv _).symm) from b.comp (singletonFamilyEquiv _).symm.injective)⟩

omit [CompactSpace X] in
lemma AdmissibleAttachingMaps.single_attachingRegion
    (a : AdmissibleAttachingMaps (singletonAttachment f)) :
  CompactPushout attachingEdge (singleEdgeInExterior a) (singleAttachingMap f) Subtype.val :=
 a.attachment_pushout.iso (a := attachingEdge) (b := singleEdgeInExterior a)
    (singletonFamilyEquiv (attachingRegion (euclidean p) (euclidean q))) (.refl _) (singletonFamilyEquiv (commonBoundary (euclidean p) (euclidean q))) (fun _ => rfl) fun _ => rfl

omit [CompactSpace Y] in
lemma FramedSurgery.singleton_pushout
    (n : FramedSurgery (singletonAttachment f) (singletonAttachment g) c) :
    CompactPushout beltEdge (singleEdgeInExterior n.sourceAdmissible) (singleAttachingMap g) (c ∘ Subtype.val) :=
 n.exterior_pushout.iso (a := beltEdge) (b := singleEdgeInExterior n.sourceAdmissible)
     (singletonFamilyEquiv (attachingRegion (euclidean q) (euclidean p))) (.refl _) (singletonFamilyEquiv (commonBoundary (euclidean p) (euclidean q))) (fun _ => rfl) fun _ => rfl

lemma FramedSurgery.singleton_surgeryTrace
    (n : FramedSurgery (singletonAttachment f) (singletonAttachment g) c) :
   IsSurgeryTrace (singleAttachingMap f) (singleAttachingMap g) attachingFace beltFace
      (HasCommonPreimage (Subtype.val : closedExterior (singletonAttachment f) → X) (c ∘ Subtype.val)) n.trace := by
 have a := n.isSurgeryTrace.iso
     (.refl _) (.refl _) (singletonFamilyEquiv (handleBlock (euclidean p) (euclidean q)))
     (singletonFamilyEquiv (attachingRegion (euclidean p) (euclidean q))) (singletonFamilyEquiv (attachingRegion (euclidean q) (euclidean p)))
     (l' := singleAttachingMap f) (r' := singleAttachingMap g) (f' := attachingFace) (g' := beltFace) (d := gluedOnExterior (singletonAttachment f) c)
     (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) fun _ _ => Iff.rfl
 simpa [Function.comp_def, gluedOnExterior_closedExterior] using a

variable {V : Type} [TopologicalSpace V] [CompactSpace V] [T2Space V]
 {a : attachingRegion (euclidean p) (euclidean q) → V} {b : attachingRegion (euclidean q) (euclidean p) → V}
 {s : commonBoundary (euclidean p) (euclidean q) × timeParameter → V}

omit [CompactSpace V] in
theorem FramedSurgery.singleton_trace_eq
    (n : FramedSurgery (singletonAttachment f) (singletonAttachment g) c)
   (u : BoundaryGluing attachingEdge beltEdge a b s)
   {t : Trace X Y}
   (v : ThickenedTrace (singleAttachingMap f) (singleAttachingMap g) Subtype.val (c ∘ Subtype.val) (singleEdgeInExterior n.sourceAdmissible) a b s t) :
   n.trace.withCylinder = t := by
 have : CompactSpace (closedExterior (singletonAttachment f)) := isCompact_iff_compactSpace.mp n.sourceAdmissible.closed.isCompact
 obtain ⟨h, l, r, e⟩ := boundaryGluing_blocks.compare u
 exact (n.singleton_surgeryTrace.thickenedTrace n.sourceAdmissible.single_attachingRegion compactPushout_plug).compare v
    n.sourceAdmissible.single_attachingRegion.cover n.singleton_pushout.cover h l r e

end DifferentialTopology.Handles

end

end

end OAI
