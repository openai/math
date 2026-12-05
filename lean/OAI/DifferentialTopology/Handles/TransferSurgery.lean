module

public import OAI.DifferentialTopology.Handles.NestedCollars
public import OAI.DifferentialTopology.Handles.UpperModel

namespace OAI

@[expose] public section

/-! Transplanting a diffeomorphism across a surgery pair. If two opposing nibs fit entirely inside a matching chart of another pair of opposing nibs, the model endpoint correspondence works for both pairs — provided it's literal across the whole common exterior. -/

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {M X Y N L T : Type}
 [TopologicalSpace M] [SmoothRetract M] [CompactSpace M]
 [TopologicalSpace X] [SmoothRetract X] [CompactSpace X]
 [TopologicalSpace Y] [SmoothRetract Y] [CompactSpace Y]
 [TopologicalSpace N] [SmoothRetract N] [CompactSpace N]
 [TopologicalSpace L] [SmoothRetract L] [CompactSpace L]
 [TopologicalSpace T] [SmoothRetract T] [CompactSpace T]
variable {p q : ℕ} {I : Type} [Finite I]
 {f : UniformAttachingMaps I (q+1) p M} {g : UniformAttachingMaps I (p+1) q M}
variable {fx : UniformAttachingMaps I p (q+1) X} {gy : UniformAttachingMaps I q (p+1) Y}
 {u : M → X} {v : M → Y}

variable {a : UniformAttachingMaps I (q+1) p N} {b : UniformAttachingMaps I (p+1) q N}
variable {ax : UniformAttachingMaps I p (q+1) L} {by₁ : UniformAttachingMaps I q (p+1) T}
 {c : N → L} {d : N → T} {S : Set M} {r : M → N}

omit [CompactSpace X] [Finite I] in
lemma FramedSurgery.wide_open {k h : I → ℕ} {f : AttachingMaps k h M} {g : AttachingMaps h k X}
    (a : FramedSurgery f g u) {S : Set M}
    (m : range (attachingMap f) ⊆ S) (e : IsOpen S) :
    IsOpen (transferredRegion g f u S) := a.transferredRegion_open ((pivot_surjectiveDifferential f).trans m) e

variable {e : X ≃ₜ Y}
omit [CompactSpace N] [CompactSpace M] [CompactSpace X] [CompactSpace Y] [Finite I] in
lemma MatchesOnOverlap.image_transferredRegion
    (m : CollarComparison f a S r) (n : CollarComparison g b S r)
    (F : FramedSurgery f fx u) (G : FramedSurgery g gy v)
    (w : MatchesOnOverlap f g u v (.refl _) e) :
    e '' transferredRegion fx f u S = transferredRegion gy g v S := by
  rw [F.transferredRegion_eq ((pivot_surjectiveDifferential _).trans m.containsAttachments), G.transferredRegion_eq ((pivot_surjectiveDifferential _).trans n.containsAttachments)]
  have y z (p : z ∉ S) := w z
    ((framedCircle f _).resolve_left (mt (@m.containsAttachments z) p))
    ((framedCircle g _).resolve_left (mt (@n.containsAttachments z) p))
  rw [e.image_compl,← image_comp,
    image_congr (show EqOn (⇑e ∘ u) v Sᶜ from fun z => y z)]

omit [CompactSpace N] [CompactSpace L] [CompactSpace T] [CompactSpace Y] [CompactSpace X] in
lemma MatchesOnOverlap.glue_diffeomorphisms [Nonempty M] [Nonempty T]
    (m : CollarComparison f a S r) (n : CollarComparison g b S r) (o : IsOpen S)
    (F : FramedSurgery f fx u) (G : FramedSurgery g gy v)
    (A : FramedSurgery a ax c) (B : FramedSurgery b by₁ d)
    (h : IsDiffeomorphism ⇑e) (w : MatchesOnOverlap f g u v (.refl _) e) :
    ∃ t : L ≃ₜ T, IsDiffeomorphism ⇑t ∧ MatchesOnOverlap a b c d (.refl _) t := by
  obtain ⟨p, i, u', pat⟩ := m.image_transferredRegion F A
  obtain ⟨t, j, v', rat⟩ := n.image_transferredRegion G B
  let U := transferredRegion fx f u S
  let Tm := r '' S
  let V := (range (attachingMap a))ᶜ ∩ (range (attachingMap b))ᶜ
  have k : e '' U = transferredRegion gy g v S := w.image_transferredRegion m n F G
  have y z (n : z ∈ V) := And.intro ((framedCircle a _).resolve_left n.1) ((framedCircle b _).resolve_left n.2)
  have idc : DiffeoOn p U := i.diffeoOn
  have idd : DiffeoOn (t ∘ e) U :=
    (h.diffeoOn _).join j.diffeoOn (k ▸ mapsTo_image _ _)
  have put : (t ∘ e) '' U = transferredRegion by₁ b d Tm := by rw [image_comp, k, rat]
  have vt {z} (d : z ∉ Tm) : z ∈ V := ⟨fun j => d (m.attachmentImage_subset j), fun j => d (n.attachmentImage_subset j)⟩
  have lift {z} (top : z ∈ Tm) (j : z ∈ closedExterior a) (l : z ∈ closedExterior b) :
      ∃ x ∈ U, p x = c z ∧ (t ∘ e) x = d z := by
    obtain ⟨z, o, rfl⟩ := top
    have r1 := (m.mem_closedExterior_iff F.sourceAdmissible A.sourceAdmissible o).mp j
    have r2 := (n.mem_closedExterior_iff G.sourceAdmissible B.sourceAdmissible o).mp l
    exact ⟨u z,.inl ⟨z, ⟨o, closedExterior_subset_openExterior f r1⟩, rfl⟩, u' z ⟨o, closedExterior_subset_openExterior f r1⟩,
      (congr_arg t (w z r1 r2)).trans (v' z ⟨o, closedExterior_subset_openExterior g r2⟩)⟩
  have q x (g : x ∈ U) z (w : z ∈ V) :
      p x = c z ↔ (t ∘ e) x = d z := by
    obtain ⟨i, j⟩ := y z w
    by_cases n : z ∈ Tm
    · obtain ⟨x', u, a, b⟩ := lift n i j
      rw [← a,← b, idc.injOn.eq_iff g u, idd.injOn.eq_iff g u]
    refine iff_of_false (fun h => n ?_) (fun h => n ?_)
    · exact (A.transferredRegion_openExterior (closedExterior_subset_openExterior a i)).mp (pat ▸ ⟨x, g, h⟩)
    · exact (B.transferredRegion_openExterior (closedExterior_subset_openExterior b j)).mp (put ▸ ⟨x, g, h⟩)
  obtain ⟨s, h, r, w⟩ := panels_diffeo (F.wide_open m.containsAttachments o)
    ((A.sourceAdmissible.continuousInjection.isClosedEmbedding.isClosed_range).isOpen_compl.inter
      (B.sourceAdmissible.continuousInjection.isClosedEmbedding.isClosed_range).isOpen_compl)
    idc (A.diffeoOn.mono fun z h => closedExterior_subset_openExterior a (y z h).1)
    idd (B.diffeoOn.mono fun z h => closedExterior_subset_openExterior b (y z h).2) q
    (eq_univ_iff_forall.mpr fun x => by
      rw [pat, A.transferredRegion_eq ((pivot_surjectiveDifferential _).trans m.attachmentImage_subset)]
      by_cases z : x ∈ c '' (r '' S)ᶜ
      · exact .inr (image_mono (show (r '' S)ᶜ ⊆ V from fun _ h => vt h) z)
      exact .inl z)
    (eq_univ_iff_forall.mpr fun x => by
      rw [put, B.transferredRegion_eq ((pivot_surjectiveDifferential _).trans n.attachmentImage_subset)]
      by_cases z : x ∈ d '' Tmᶜ
      · exact .inr (image_mono (show Tmᶜ ⊆ V from fun _ h => vt h) z)
      exact .inl z)
  refine ⟨s, h, fun z j l => ?_⟩
  change s (c z) = d z
  by_cases n : z ∈ Tm
  · obtain ⟨x, j, a, b⟩ := lift n j l
    rw [← a,← b]
    exact r j
  exact w (vt n)

def CompositeIsDiffeomorphism (a : Trace L N) (b : Trace N T) :=
  ∃ e : L ≃ₜ T, IsDiffeomorphism ⇑e ∧ a •• b = (homeomorphTrace e).withCylinder

omit [CompactSpace Y] [CompactSpace X] in
lemma AlignedAttachingMaps.composite_diffeomorphism [Unique I] [Nonempty M] [Nonempty T]
    (m : CollarComparison f a S r) (n : CollarComparison g b S r) (o : IsOpen S)
    (F : FramedSurgery f fx u) (G : FramedSurgery g gy v)
    (A : FramedSurgery a ax c) (B : FramedSurgery b by₁ d)
    (h : IsDiffeomorphism ⇑e) (w : MatchesOnOverlap f g u v (.refl _) e)
    {z} (t : AlignedAttachingMaps f g z) (v : 0 < z) :
    CompositeIsDiffeomorphism A.trace.withCylinder.reverse B.trace.withCylinder := by
  have y : AlignedAttachingMaps a (mapAttachingFamily (Homeomorph.refl _) b) z := by
    intro i j x y z w
    refine .trans ?_ (t i j x y z w)
    unfold mapAttachingFamily
    rw [show attachingMap _ _ = _ from (m.agreesOnAttachments ⟨i, y, z⟩).symm]
    exact Iff.trans (show _ ↔ r (attachingMap f _) = r (attachingMap g ⟨j, x, w⟩) by
      rw [n.agreesOnAttachments]; rfl) (m.diffeoOn.injOn.eq_iff (m.containsAttachments ⟨_, rfl⟩) (n.containsAttachments ⟨_, rfl⟩))
  obtain ⟨l, p, r⟩ := w.glue_diffeomorphisms m n o F G A B h
  refine ⟨l, p,?_⟩
  have e := (y.trace v A B).2 l r
  rw [withCylinder_seam A.commutesWithCylinder.rev] at e
  simpa only [Homeomorph.refl_symm, homeomorphTrace_id, one_left, A.commutesWithCylinder.reverse_withCylinder] using e
end DifferentialTopology.Handles

end

end

end OAI
