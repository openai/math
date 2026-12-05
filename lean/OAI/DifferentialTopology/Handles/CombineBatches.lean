module

public import OAI.DifferentialTopology.Handles.TransferAttachingRegion

namespace OAI

@[expose] public section

/-! Combine two independent batches. -/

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
variable {I J : Type} [Finite I] [Finite J] {k h : I → ℕ} {s t : J → ℕ}
  {f : AttachingMaps k h X} {g : AttachingMaps h k Y} {c : X → Y}
  {z : AttachingMaps s t X} {j : AttachingMaps s t Y}

  {o : AttachingMaps h k Z} {l : AttachingMaps t s Z} {d : Y → Z}

variable {a : FramedSurgery f g c} {b : FramedSurgery j l d}

namespace AttachmentTransfer

omit [CompactSpace X] [CompactSpace Y] [CompactSpace Z] [Finite I] [Finite J] in
lemma combine (u : AttachmentTransfer a z j) (v : AttachmentTransfer b g o) :
    FramedSurgery (sumAttachingMaps f z) (sumAttachingMaps o l) (d ∘ c) := by
  refine ⟨u.left, v.targetDisjoint.symm.sum_admissible v.targetAdmissible b.targetAdmissible,?_,?_,?_⟩
  · rw [openExterior_sumAttachingMaps]
    exact (a.diffeoOn.mono inter_subset_left).join b.diffeoOn fun _ h =>
      (u.bij.mapsTo h).2
  · rw [openExterior_sumAttachingMaps, image_comp, u.bij.image_eq, inter_comm, openExterior_sumAttachingMaps, v.bij.image_eq, inter_comm]
  rintro (i|i) x y r w
  · exact (congr_arg _ (a.switchesRadialCoordinates i x y w)).trans (v.agrees_on_attachment (radialCoordinates_mem _ _ w))
  exact (congr_arg _ (u.agrees_on_attachment (i := i) (radialCoordinates_mem x y w))).trans (b.switchesRadialCoordinates _ _ _ w)

lemma product {m : X → Z} (n : FramedSurgery (sumAttachingMaps f z) (sumAttachingMaps o l) m)
    (u : AttachmentTransfer a z j) (v : AttachmentTransfer b g o)
    (s0 : EqOn (d ∘ c) m (closedExterior (sumAttachingMaps f z))) :
    n.trace = a.trace •• b.trace := by
  apply n.trace_eq_of_presentation
  rw [← one_left (a.trace •• _),← one_right (a.trace •• b.trace)]
  have r := a.isSurgeryTrace.composite_surgeryTrace b.isSurgeryTrace (u.sourceDisjoint.sum_injection a.sourceAdmissible u.sourceAdmissible)
       (v.targetDisjoint.symm.sum_injection v.targetAdmissible b.targetAdmissible)
       (fun x => ⟨u.sourceDisjoint.mem_closedExterior x, u.agrees x⟩)
       (fun y => ⟨v.sourceDisjoint.mem_closedExterior y, v.agrees y⟩)
  refine r.iso (.refl _) (.refl _) (splitBlocks _ _ _ _)
    (splitRegions k h s t) (splitRegions h k t s)
    ?_ ?_ ?_ ?_ ?_
  all_goals try rintro ⟨(_|_), _⟩ <;> rfl
  rw [closedExterior_sumAttachingMaps] at s0
  intro p q
  simp [gluedOnExterior]
  rw [and_assoc]
  refine and_congr_right fun t => ?_
  rw [u.mem_closedExterior_iff (closedExterior_subset_openExterior f t)]
  exact and_congr_right fun w => by rw [← s0 ⟨t, w⟩]; rfl

lemma combine_trace (u : AttachmentTransfer a z j) (v : AttachmentTransfer b g o) :
    (u.combine v).trace = a.trace •• b.trace :=
  u.product _ v (fun _ _ => rfl)

end AttachmentTransfer

lemma FramedSurgery.compose_independent [Nonempty X] (a : FramedSurgery f g c)
    (b : FramedSurgery j l d) (m : DisjointAttachments g j) :
    ∃ z, ∃ o, ∃ n : FramedSurgery (sumAttachingMaps f z) (sumAttachingMaps o l) (d ∘ c),
      AttachmentTransfer a z j ∧ AttachmentTransfer b g o ∧ n.trace = a.trace •• b.trace := by
  obtain ⟨z, u⟩ := a.exists_transfer b.sourceAdmissible m
  have v := b.map_disjoint_attachment a.targetAdmissible m.symm
  exact ⟨_, _, u.combine v, u, v, u.combine_trace v⟩

end DifferentialTopology.Handles

end

end

end OAI
