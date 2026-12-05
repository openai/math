module

public import OAI.DifferentialTopology.Handles.HandlePresentations

namespace OAI

@[expose] public section

/-! Splitting and permuting batches of handle attachments at intermediate levels. -/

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

structure CompactLevel where
  space : Type
  [topology : TopologicalSpace space]
  [smoothRetract : @SmoothRetract space topology]
  [compact : @CompactSpace space topology]
  [nonempty : Nonempty space]

attribute [instance] CompactLevel.topology CompactLevel.smoothRetract CompactLevel.compact CompactLevel.nonempty
instance : CoeSort CompactLevel Type := ⟨CompactLevel.space⟩
abbrev compactLevel (X : Type) [TopologicalSpace X] [SmoothRetract X] [CompactSpace X]
    [Nonempty X] : CompactLevel := ⟨X⟩

variable [Nonempty X]

lemma AdmissibleAttachingMaps.exists_surgery_result {f : AttachingMaps k h X}
    (a : AdmissibleAttachingMaps f) (p : ∀ i, 0 < h i) :
    ∃ Y : CompactLevel, ∃ g : AttachingMaps h k Y, ∃ c, FramedSurgery f g c := by
  obtain ⟨W, o, _, _, _, g, c, n⟩ := a.framedSurgery (a.inhabited p)
  exact ⟨compactLevel W, g, c, n⟩

omit [Nonempty X] in
lemma HasSurgeryPresentation.permute_summands (p : HasSurgeryPresentation (k ✣ k') (h ✣ h') u) :
    HasSurgeryPresentation (k' ✣ k) (h' ✣ h) u := by
  have v := p.reindex (Equiv.sumComm J I)
  rwa [show (k ✣ k') ∘ _ = (k' ✣ k) from funext (Sum.rec (fun _ => rfl) (fun _ => rfl)),
    show (h ✣ h') ∘ _ = (h' ✣ h) from funext (Sum.rec (fun _ => rfl) (fun _ => rfl))] at v

def leftFamily (f : AttachingMaps (k ✣ k') (h ✣ h') X) : AttachingMaps k h X :=
  fun i => f (.inl i)

def rightFamily (f : AttachingMaps (k ✣ k') (h ✣ h') X) : AttachingMaps k' h' X :=
  fun i => f (.inr i)

omit [Finite I] [Finite J] [Nonempty X] [SmoothRetract X] [TopologicalSpace X] [CompactSpace X] in
lemma rewrite_sumAttachingMaps (f : AttachingMaps (k ✣ k') (h ✣ h') X) :
    f = sumAttachingMaps (leftFamily f) (rightFamily f) := funext (by rintro (_|_) <;> rfl)

lemma FramedSurgery.split_first
    {f : AttachingMaps k h X} {z : AttachingMaps k' h' X} {g : AttachingMaps h k Z}
    {l : AttachingMaps h' k' Z} {m : X → Z}
    (a : FramedSurgery (sumAttachingMaps f z) (sumAttachingMaps g l) m) (p : ∀ i, 0 < h i) :
    ∃ (Y : CompactLevel), ∃ i : AttachingMaps h k Y, ∃ c, ∃ u : FramedSurgery f i c,
     ∃ v d, ∃ w : FramedSurgery v l d, AttachmentTransfer u z v ∧ AttachmentTransfer w i g ∧ a.trace = u.trace •• w.trace := by
  obtain ⟨Y, i, c, u⟩ := ((AdmissibleAttachingMaps.sumAttachingMaps_iff.mp a.sourceAdmissible).1).exists_surgery_result p
  exact ⟨Y, i, c, u, a.split_first_given u⟩

lemma HasSurgeryPresentation.cut (a : HasSurgeryPresentation (k ✣ k') (h ✣ h') u) (p : ∀ i, 0 < h i) :
    ∃ (W : CompactLevel) (v : Trace X W) (s : Trace W Y), HasSurgeryPresentation k h v ∧ HasSurgeryPresentation k' h' s ∧ u = v •• s := by
  obtain ⟨f, g, m, b, rfl⟩ := a
  have a := rewrite_sumAttachingMaps f
  have b0 := rewrite_sumAttachingMaps g
  -- eliminate equalities by generalizing the subfamilies
  generalize leftFamily f = i, rightFamily f = j at a
  generalize leftFamily g = z, rightFamily g = q at b0
  subst f g
  obtain ⟨W, n, c, r, v, d, w,-,-, e⟩ := b.split_first p
  exact ⟨_, _, _, r.surgeryPresentation, w.surgeryPresentation, (congr_arg Trace.withCylinder e).trans (r.commutesWithCylinder.mul_withCylinder _)⟩

omit [Nonempty X] [Finite I] [Finite J] [TopologicalSpace X] [SmoothRetract X]
     [CompactSpace X] [TopologicalSpace Y] [SmoothRetract Y] [CompactSpace Y]
     [TopologicalSpace Z] [SmoothRetract Z] [CompactSpace Z] in
lemma exists_scale {p : ℝ → Prop} (a : ∀ᶠ t in 𝓝 (0:ℝ), p t) : ∃ t ∈ Ioc (0:ℝ) 1, p t :=
  Filter.Eventually.exists (inter_mem (Ioc_mem_nhdsGT zero_lt_one)
    (a.filter_mono nhdsWithin_le_nhds))

lemma HasSurgeryPresentation.combine {n} (e : HasDimension Y n) (p : ∀ i j, h i + k' j ≤ n+1)
    [Nonempty Y] (a : HasSurgeryPresentation k h u) (b : HasSurgeryPresentation k' h' v) :
    HasSurgeryPresentation (k ✣ k') (h ✣ h') (u •• v) := by
  obtain ⟨f, g, c, d, rfl⟩ := a
  obtain ⟨j, l, m, q, rfl⟩ := b
  obtain ⟨_, o,-, s, t⟩ := (q.sourceAdmissible.move_to_disjoint_cores d.targetAdmissible e (fun _ _ => by rw [add_comm]; exact p ..)).exists
  have r := q.cast s.diffeo (d :=.refl Z) (.identity _)
  obtain ⟨w, i, k⟩ := exists_scale (d.targetAdmissible.disjoint_after_resizing r.sourceAdmissible t.symm)
  obtain ⟨_, _, z,-,-, a⟩ := (d.resize i).compose_independent (r.resize i) k
  have g := z.surgeryPresentation
  rw [a, (d.resize i).commutesWithCylinder.mul_withCylinder, (d.resize_withCylinder i),
    (r.resize_withCylinder i), q.cast_trace s.diffeo (d :=.refl Z) (.identity _), q.commutesWithCylinder.w_ambientIsotopy s.symm (IsAmbientIsotopyEnd.refl univ)] at g
  exact g

lemma HasSurgeryPresentation.exchange_order {n} (e : HasDimension Y n)
    (p : ∀ i j, h i + k' j ≤ n+1) (d : ∀ j, 0 < h' j)
    [Nonempty Y] (a : HasSurgeryPresentation k h u) (b : HasSurgeryPresentation k' h' v) :
    ∃ (W : CompactLevel) (q : Trace X W) (r : Trace W Z), HasSurgeryPresentation k' h' q ∧ HasSurgeryPresentation k h r ∧
      u •• v = q •• r :=
  (a.combine e p b).permute_summands.cut d

end DifferentialTopology.Handles

end

end

end OAI
