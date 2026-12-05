module

public import OAI.DifferentialTopology.Handles.SumFamilies

namespace OAI

@[expose] public section

/-! Carry another attaching set through the surgery. -/

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {X Y : Type}
 [TopologicalSpace X] [SmoothRetract X] [CompactSpace X]
 [TopologicalSpace Y] [SmoothRetract Y] [CompactSpace Y]
variable {I J : Type} [Finite I] [Finite J] {k h : I → ℕ} {s t : J → ℕ}
  {f : AttachingMaps k h X} {g : AttachingMaps h k Y} {c : X → Y}
  {z : AttachingMaps s t X} {j : AttachingMaps s t Y}

structure AttachmentTransfer (a : FramedSurgery f g c) (z : AttachingMaps s t X)
    (j : AttachingMaps s t Y) : Prop where
  sourceAdmissible : AdmissibleAttachingMaps z
  targetAdmissible : AdmissibleAttachingMaps j
  sourceDisjoint : DisjointAttachments f z
  targetDisjoint : DisjointAttachments g j
  agrees : ∀ x, c (attachingMap z x) = attachingMap j x

omit [CompactSpace X] [CompactSpace Y] [Finite I] in
lemma FramedSurgery.mem_attachment_iff {x} (a : FramedSurgery f g c) (d : x ∈ openExterior f) :
    c x ∈ range (attachingMap g) ↔ x ∈ range (attachingMap f) := by
  by_cases r : x ∈ closedExterior f
  · constructor
    · rintro ⟨y, H⟩
      obtain ⟨z, rfl⟩ := (a.targetAdmissible.attachingMap_mem_iff y).mp (H.symm ▸ a.bij_closedExterior.mapsTo r)
      obtain ⟨w, rfl⟩ := (swapBoundaries k h).surjective z
      rw [show attachingMap g (attachingEdges h k (swapBoundaries k h w)) = _ from (a.seam w).symm] at H
      exact ⟨_, a.bij_closedExterior.injOn ((a.sourceAdmissible.attachingMap_mem_iff _).mpr ⟨_, rfl⟩) r H⟩
    rintro ⟨y, rfl⟩
    obtain ⟨z, rfl⟩ := (a.sourceAdmissible.attachingMap_mem_iff y).mp r
    exact ⟨_, (a.seam z).symm⟩
  exact iff_of_true ((framedCircle g _).resolve_right (mt (a.mem_closedExterior_iff d).mp r))
    ((framedCircle f x).resolve_right r)

omit [Finite J] [CompactSpace X] [CompactSpace Y] [Finite I] in
lemma FramedSurgery.map_disjoint_attachment (a : FramedSurgery f g c)
    (b : AdmissibleAttachingMaps z) (d : DisjointAttachments f z) :
    AttachmentTransfer a z (mapAttachingFamily c z) := by
  refine ⟨b, ⟨?_, fun {x y} e => b.injective (a.diffeoOn.injOn (d.mem_openExterior x) (d.mem_openExterior y) e)⟩, d,?_, fun _ => rfl⟩
  · intro i p m
    exact (b.localDiffeoAt i p m).join (a.diffeoOn.localDiffeoAt _ (d.mem_openExterior (indexedAttachment z i p m)))
  · intro x y e
    obtain ⟨w, p⟩ := (a.mem_attachment_iff (d.mem_openExterior y)).mp ⟨x, e⟩
    exact d _ _ p

namespace AttachmentTransfer
variable {a : FramedSurgery f g c} (u : AttachmentTransfer a z j)
include u

omit [CompactSpace X] [CompactSpace Y] [Finite I] [Finite J] in
lemma agrees_on_attachment {i : J} {w : attachingChartDomain (s i) (t i)}
    (r : ‖w.2‖ ≤ 1) : c (z i w) = j i w :=
  u.agrees (indexedAttachment z i w r)

omit [CompactSpace X] [CompactSpace Y] [Finite I] [Finite J] in
lemma mem_closedExterior_iff {x} (v : x ∈ openExterior f) :
    c x ∈ closedExterior j ↔ x ∈ closedExterior z := by
  simp only [closedExterior, mem_compl_iff, mem_iUnion]
  refine not_congr (exists_congr fun i => exists_congr fun w =>
    and_congr_right (fun (r : ‖w.2‖ < 1) => ?_))
  rw [← u.agrees_on_attachment r.le]; exact a.diffeoOn.injOn.eq_iff (u.sourceDisjoint.mem_openExterior (indexedAttachment z i w r.le)) v

omit [CompactSpace X] [CompactSpace Y] [Finite I] [Finite J] in
lemma mem_openExterior_iff {x} (v : x ∈ openExterior f) :
    c x ∈ openExterior j ↔ x ∈ openExterior z := by
  simp only [openExterior, mem_compl_iff, coreImages, mem_iUnion]
  refine not_congr (exists_congr fun i => exists_congr fun w => ?_)
  let p : attachingChartDomain (s i) (t i) := (w, 0)
  have m : ‖p.2‖ ≤ 1 := by simp [p]
  change j i p = _ ↔ z i p = _
  rw [← u.agrees_on_attachment m]; exact a.diffeoOn.injOn.eq_iff (u.sourceDisjoint.mem_openExterior (indexedAttachment z i p m)) v

omit [CompactSpace X] [CompactSpace Y] [Finite I] [Finite J] in
lemma bij :
    BijOn c (openExterior f ∩ openExterior z) (openExterior g ∩ openExterior j) := by
  refine ⟨fun _ h => ⟨a.maps h.1, (u.mem_openExterior_iff h.1).mpr h.2⟩, a.diffeoOn.injOn.mono inter_subset_left,?_⟩
  rintro y ⟨m, n⟩
  obtain ⟨x, v, rfl⟩ := a.bij.surjOn m
  exact ⟨x, ⟨v, (u.mem_openExterior_iff v).mp n⟩, rfl⟩

omit [CompactSpace X] [CompactSpace Y] [Finite I] [Finite J] in
lemma swap {d : Y → X} (b : FramedSurgery g f d) (v : LeftInvOn d c (openExterior f)) :
    AttachmentTransfer b j z :=
  ⟨u.targetAdmissible, u.sourceAdmissible, u.targetDisjoint, u.sourceDisjoint, fun x => by rw [← u.agrees, v (u.sourceDisjoint.mem_openExterior _)]⟩

omit [CompactSpace X] [CompactSpace Y] [Finite I] [Finite J] in
lemma left : AdmissibleAttachingMaps (sumAttachingMaps f z) :=
    u.sourceDisjoint.sum_admissible a.sourceAdmissible u.sourceAdmissible
omit [CompactSpace X] [CompactSpace Y] [Finite I] [Finite J] in
lemma right : AdmissibleAttachingMaps (sumAttachingMaps g j) :=
    u.targetDisjoint.sum_admissible a.targetAdmissible u.targetAdmissible

end AttachmentTransfer

omit [Finite J] [CompactSpace X] [CompactSpace Y] in
lemma FramedSurgery.exists_transfer [Nonempty X] (a : FramedSurgery f g c)
    (b : AdmissibleAttachingMaps j) (d : DisjointAttachments g j) :
    ∃ z : AttachingMaps s t X, AttachmentTransfer a z j := by
  obtain ⟨v, x,-, i⟩ := a.swap
  exact ⟨_, (x.map_disjoint_attachment b d).swap a i⟩

end DifferentialTopology.Handles

end

end

end OAI
