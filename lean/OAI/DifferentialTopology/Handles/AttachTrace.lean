module

public import OAI.DifferentialTopology.Handles.FramedSurgery

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {X Y : Type}
 [TopologicalSpace X] [SmoothRetract X] [CompactSpace X]
 [TopologicalSpace Y] [SmoothRetract Y] [CompactSpace Y]
variable {I : Type} [Finite I] {k h : I → ℕ}
  {f : AttachingMaps k h X} {g : AttachingMaps h k Y} {c : X → Y}

def gluedOnExterior (f : AttachingMaps k h X) (c : X → Y) (x : X) (y : Y) : Prop :=
  x ∈ closedExterior f ∧ c x = y

omit [TopologicalSpace X] [SmoothRetract X] [CompactSpace X] [TopologicalSpace Y] [SmoothRetract Y]
    [CompactSpace Y] [Finite I] in
lemma gluedOnExterior_closedExterior :
    HasCommonPreimage (Subtype.val : closedExterior f → X) (fun z => c z.val) = gluedOnExterior f c := by
  funext x y
  exact propext
   ⟨by rintro ⟨z, rfl, d⟩; exact ⟨z.prop, d⟩,
    fun ⟨w, d⟩ => ⟨(⟨x, w⟩ : closedExterior f), rfl, d⟩⟩

namespace FramedSurgery
variable (a : FramedSurgery f g c)
include a

omit [CompactSpace Y] in
lemma exists_trace :
    ∃ u, IsSurgeryTrace (attachingMap f) (attachingMap g) (attachingFaces k h) (beltFaces k h) (gluedOnExterior f c) u := by
  have : CompactSpace (closedExterior f) := isCompact_iff_compactSpace.mp a.sourceAdmissible.closed.isCompact
  rw [← gluedOnExterior_closedExterior]
  exact exists_surgeryTrace a.sourceAdmissible.attachment_pushout a.exterior_pushout (gluing_handleFaces k h)

def trace (a : FramedSurgery f g c) : Trace X Y := a.exists_trace.choose

omit [CompactSpace Y] in
lemma isSurgeryTrace : IsSurgeryTrace (attachingMap f) (attachingMap g) (attachingFaces k h)
    (beltFaces k h) (gluedOnExterior f c) a.trace :=
  a.exists_trace.choose_spec

lemma commutesWithCylinder : CommutesWithCylinder a.trace := by
  have : CompactSpace (closedExterior f) := isCompact_iff_compactSpace.mp a.sourceAdmissible.closed.isCompact
  exact commutesWithCylinder_of_handleBlocks a.sourceAdmissible.attachment_pushout a.exterior_pushout (by rw [gluedOnExterior_closedExterior]; exact a.isSurgeryTrace)

omit [CompactSpace Y] in
lemma trace_eq_of_presentation {u : Trace X Y}
    (w : IsSurgeryTrace (attachingMap f) (attachingMap g) (attachingFaces k h) (beltFaces k h) (gluedOnExterior f c) u) :
    a.trace = u :=
  a.isSurgeryTrace.unique w

omit [CompactSpace X] [CompactSpace Y] [Finite I] in
lemma gluedOnExterior_reverse {d : Y → X} (inv : LeftInvOn d c (openExterior f)) :
    gluedOnExterior g d = fun y x => gluedOnExterior f c x y := by
  funext y x
  refine propext ⟨?_,?_⟩
  · rintro ⟨w, rfl⟩
    obtain ⟨z, r, rfl⟩ := a.bij_closedExterior.surjOn w
    rw [inv (closedExterior_subset_openExterior f r)]
    exact ⟨r, rfl⟩
  rintro ⟨w, rfl⟩
  exact ⟨a.bij_closedExterior.mapsTo w, inv (closedExterior_subset_openExterior f w)⟩

lemma trace_inverse {d : Y → X} (b : FramedSurgery g f d) (inv : LeftInvOn d c (openExterior f)) :
    b.trace = a.trace.reverse := by
  apply b.trace_eq_of_presentation
  have h :
      IsSurgeryTrace (attachingMap g) (attachingMap f) (attachingFaces h k) (beltFaces h k) (gluedOnExterior g d)
        (homeomorphTrace (Homeomorph.refl Y) •• a.trace.reverse •• homeomorphTrace (Homeomorph.refl X).symm) := by
    rw [a.gluedOnExterior_reverse inv]
    refine a.isSurgeryTrace.swap.iso (.refl _) (.refl _) (swapBlocks h k) (.refl _) (.refl _)
      ?_ ?_ ?_ ?_ ?_ <;> intros <;> rfl
  simpa using h

lemma rev [Nonempty X] :
    ∃ d, ∃ b : FramedSurgery g f d, b.trace = a.trace.reverse ∧
      LeftInvOn d c (openExterior f) ∧ LeftInvOn c d (openExterior g) := by
  obtain ⟨d, b, v, w⟩ := a.swap
  exact ⟨d, b, a.trace_inverse b v, v, w⟩

end FramedSurgery
end DifferentialTopology.Handles

end

end

end OAI
