module

public import OAI.DifferentialTopology.Handles.SurgeryResult
public import OAI.DifferentialTopology.Handles.SplitBatch
public import OAI.DifferentialTopology.Handles.Reframe
public import OAI.DifferentialTopology.Handles.DisjointAttachments

/-! Presentation of a compact trace by framed handle attachments. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {X Y Z : Type}
 [TopologicalSpace X] [SmoothRetract X] [CompactSpace X]
 [TopologicalSpace Y] [SmoothRetract Y] [CompactSpace Y]
 [TopologicalSpace Z] [SmoothRetract Z] [CompactSpace Z]
variable {I J : Type} [Finite I] [Finite J]
    {k h : I → ℕ} {k' h' : J → ℕ}
    {u : Trace X Y} {v : Trace Y Z} {w : Trace X Z}

def HasSurgeryPresentation (k h : I → ℕ) (u : Trace X Y) : Prop :=
  ∃ f g c, ∃ a : FramedSurgery f g c (k := k) (h := h), u = a.trace.withCylinder

omit [CompactSpace Y] in
lemma FramedSurgery.surgeryPresentation {f : AttachingMaps k h X} {g : AttachingMaps h k Y} {c}
    (a : FramedSurgery f g c) :
    HasSurgeryPresentation k h a.trace.withCylinder := ⟨f, g, c, a, rfl⟩

lemma HasSurgeryPresentation.commutesWithCylinder (p : HasSurgeryPresentation k h u) :
    CommutesWithCylinder u := by
  obtain ⟨_, _, _, a, rfl⟩ := p
  exact a.commutesWithCylinder.withCylinder

omit [CompactSpace Y] in
lemma HasSurgeryPresentation.withCylinder_eq (p : HasSurgeryPresentation k h u) :
    u.withCylinder = u := by
  obtain ⟨_, _, _, a, rfl⟩ := p
  simp [Trace.withCylinder,← trace_assoc]

lemma HasSurgeryPresentation.rev [Nonempty X] (p : HasSurgeryPresentation k h u) :
    HasSurgeryPresentation h k u.reverse := by
  obtain ⟨f, g, c, a, rfl⟩ := p
  obtain ⟨_, b, e,-⟩ := a.rev
  rw [a.commutesWithCylinder.reverse_withCylinder, ← e]
  exact b.surgeryPresentation

lemma HasSurgeryPresentation.reindex (p : HasSurgeryPresentation k h u) (d : J ≃ I) :
    HasSurgeryPresentation (k ∘ d) (h ∘ d) u := by
  obtain ⟨_, _, _, n, rfl⟩ := p
  rw [← n.reindex_trace d]
  exact (n.reindex d).surgeryPresentation

omit [CompactSpace Y] in
lemma HasSurgeryPresentation.preserves_dimension (n) (p : HasSurgeryPresentation k h u)
    (a : HasDimension X n)
    (d : ∀ i, k i + h i = n+1) : HasDimension Y n := by
  obtain ⟨_, _, _, b,-⟩ := p
  exact b.preserves_dimension a d

lemma CommutesWithCylinder.of_homeomorph (e : X ≃ₜ Y) : CommutesWithCylinder
    (Handles.homeomorphTrace e) := cylinderTrace_homeomorphTrace e

omit [SmoothRetract Z] [CompactSpace Z] in
lemma homeomorphTrace_left_withCylinder (e : X ≃ₜ Y) (v : Trace Y Z) :
    homeomorphTrace e •• v.withCylinder = (homeomorphTrace e •• v).withCylinder := by
  unfold Trace.withCylinder
  rw [← trace_assoc, ← trace_assoc, cylinderTrace_homeomorphTrace]

lemma HasSurgeryPresentation.right {e : Y ≃ₜ Z} (p : HasSurgeryPresentation k h u)
    (a : IsDiffeomorphism ⇑e) :
    HasSurgeryPresentation k h (u •• homeomorphTrace e) := by
  obtain ⟨_, _, _, b, rfl⟩ := p
  convert (b.cast (e :=.refl X) (.identity X) a).surgeryPresentation using 1
  rw [b.cast_trace (e :=.refl X) (.identity _) a]
  simp [Trace.withCylinder, trace_assoc]

lemma HasSurgeryPresentation.left {e : X ≃ₜ Y} (p : HasSurgeryPresentation k h v)
    (a : IsDiffeomorphism ⇑e) :
    HasSurgeryPresentation k h (homeomorphTrace e •• v) := by
  obtain ⟨_, _, _, b, rfl⟩ := p
  convert (b.cast a.symm (d :=.refl Z) (.identity Z)).surgeryPresentation using 1
  rw [b.cast_trace a.symm (d :=.refl Z) (.identity _), homeomorphTrace_left_withCylinder]
  simp

/-- A trace without handle attachments is induced by a homeomorphism. -/
lemma FramedSurgery.homeomorph_of_empty_index [IsEmpty I] {f : AttachingMaps k h X}
    {g : AttachingMaps h k Y} {c}
    (a : FramedSurgery f g c) : ∃ e : X ≃ₜ Y, ⇑e = c ∧ IsDiffeomorphism c ∧ a.trace = homeomorphTrace e := by
  have s : openExterior f = univ := by simp [openExterior, coreImages]
  have t : openExterior g = univ := by simp [openExterior, coreImages]
  have b : IsDiffeomorphism c :=
    ⟨fun x => a.diffeoOn.localDiffeoAt _ (by rw [s]; trivial), bijOn_univ.mp (by simpa [s, t] using a.bij)⟩
  refine ⟨b.toHomeomorph, rfl, b,?_⟩
  obtain ⟨W, x, y, z, v, w, p, h'⟩ := a.isSurgeryTrace
  have d : Surjective y := fun l =>
    (w.cover l).resolve_right fun ⟨i, _⟩ => isEmptyElim i.1
  obtain ⟨l, rfl⟩ := w.leftInjection.exists_homeomorph d
  rw [← h']
  exact trace_iff.mpr ⟨l, fun u => ((p u _).mpr
    ⟨by simp [closedExterior], rfl⟩).symm, fun _ => rfl⟩ |>.symm

lemma HasSurgeryPresentation.of_empty_family [IsEmpty I] (k h : I → ℕ)
    {e : X ≃ₜ Y} (p : IsDiffeomorphism ⇑e) :
    HasSurgeryPresentation k h (homeomorphTrace e).withCylinder := by
  let f : AttachingMaps k h X := fun i => isEmptyElim i
  let g : AttachingMaps h k Y := fun i => isEmptyElim i
  have s : openExterior f = univ := by simp [openExterior, coreImages]
  have t : openExterior g = univ := by simp [openExterior, coreImages]
  have d : FramedSurgery f g (⇑e) :=
    ⟨⟨fun i => isEmptyElim i, fun {i} => isEmptyElim i.1⟩,
     ⟨fun i => isEmptyElim i, fun {i} => isEmptyElim i.1⟩, p.diffeoOn _,
     by rw [s, t, image_univ, e.surjective.range_eq],
     fun i => isEmptyElim i⟩
  obtain ⟨w, q,-, v⟩ := d.homeomorph_of_empty_index
  obtain rfl := DFunLike.coe_injective q
  rw [← v]
  exact d.surgeryPresentation

end DifferentialTopology.Handles

end

end

end OAI
