module

public import OAI.DifferentialTopology.Handles.CoreExtension
public import OAI.DifferentialTopology.Handles.CombineBatches

namespace OAI

@[expose] public section

/-! Perform an initial batch, then the rest. -/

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
variable {m : X → Z} {a : FramedSurgery f g c} [Nonempty X]

lemma FramedSurgery.factor_surgery
    (n : FramedSurgery (sumAttachingMaps f z) (sumAttachingMaps o l) m) (u : AttachmentTransfer a z j) :
    ∃ d, ∃ b : FramedSurgery j l d, AttachmentTransfer b g o ∧
      EqOn (d ∘ c) m (openExterior (sumAttachingMaps f z)) ∧ n.trace = a.trace •• b.trace := by
  obtain ⟨e, w, v, r⟩ := a.swap
  have d := u.swap w v
  have s0 : e '' (openExterior j ∩ openExterior g) = openExterior (sumAttachingMaps f z) :=
    by rw [inter_comm, d.bij.image_eq, openExterior_sumAttachingMaps]
  have p := (w.diffeoOn.mono inter_subset_right).join n.diffeoOn
     (show MapsTo e (openExterior j ∩ openExterior g) (openExterior (sumAttachingMaps f z)) from
       mapsTo_iff_image_subset.mpr s0.subset)
  have s1 : (m ∘ e) '' (openExterior j ∩ openExterior g) = openExterior l ∩ openExterior o := by
    rw [image_comp, s0, n.exteriorImage, openExterior_sumAttachingMaps, inter_comm]
  obtain ⟨i, k, m0⟩ := AdmissibleAttachingMaps.sumAttachingMaps_iff.mp n.targetAdmissible
  have d0 (x) (t : attachingMap g x ∈ openExterior g) :
       (m ∘ e) (attachingMap g x) = attachingMap o x := by
    obtain ⟨x, y⟩ := x
    have v := (w.sourceAdmissible.mem_openExterior_iff (attachingCoordinates_closedAttachingDomain y)).mp t
    obtain ⟨z, r⟩ := FramedSurgery.exists_radialCoordinates v
    have q := And.intro (norm_pos_iff.mpr v) (attachingCoordinates_closedAttachingDomain y)
    change m (e (g x (attachingCoordinates y))) = o x (attachingCoordinates y)
    rw [r, w.switchesRadialCoordinates _ _ _ q]
    exact n.switchesRadialCoordinates (.inl x) _ _ q
  obtain ⟨b, q, s, l', k'⟩ :=
    extend_across_cores w.sourceAdmissible i (show range (attachingMap g) ⊆ openExterior j from
      range_subset_iff.mpr d.sourceDisjoint.symm.mem_openExterior) p
        (mapsTo_iff_image_subset.mpr (s1.subset.trans inter_subset_right)) d0
  have t : EqOn (b ∘ c) m (openExterior (sumAttachingMaps f z)) := by
    rw [openExterior_sumAttachingMaps]
    rintro x ⟨h,-⟩
    rw [comp_apply, s (a.maps h), comp_apply, v h]
  have nib : FramedSurgery j l b := by
    refine ⟨u.targetAdmissible, k, l',?_,?_⟩
    · rw [k', s1]
      ext x
      exact ⟨fun h => h.elim And.left (fun m => by
                obtain ⟨z, rfl⟩ := pivot_surjectiveDifferential o m
                exact m0.symm.mem_openExterior z),
        fun h => (em _).elim Or.inr (fun p => Or.inl ⟨h, p⟩)⟩
    intro i x y r f0
    rw [s (show j i (radialCoordinates x y r) ∈ _ from d.sourceDisjoint.mem_openExterior (indexedAttachment j i _ (radialCoordinates_mem x y f0))), comp_apply, d.agrees_on_attachment (radialCoordinates_mem x y f0)]
    exact n.switchesRadialCoordinates (.inr i) _ _ f0
  have v' : AttachmentTransfer nib g o := ⟨w.sourceAdmissible,i,d.sourceDisjoint.symm,m0.symm,q⟩
  exact ⟨b, nib, v', t, AttachmentTransfer.product n u v' (t.mono (closedExterior_subset_openExterior _))⟩

lemma FramedSurgery.split_first_given
    (n : FramedSurgery (sumAttachingMaps f z) (sumAttachingMaps o l) m) (a : FramedSurgery f g c) :
    ∃ j, ∃ d, ∃ b : FramedSurgery j l d,
      AttachmentTransfer a z j ∧ AttachmentTransfer b g o ∧ n.trace = a.trace •• b.trace := by
  obtain ⟨-, p, q⟩ := AdmissibleAttachingMaps.sumAttachingMaps_iff.mp n.sourceAdmissible
  have u := a.map_disjoint_attachment p q
  obtain ⟨d, b, v,-, e⟩ := factor_surgery n u
  exact ⟨_, d, b, u, v, e⟩

end DifferentialTopology.Handles

end

end

end OAI
