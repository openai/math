module

public import OAI.DifferentialTopology.Handles.AttachTrace
public import OAI.DifferentialTopology.AmbientIsotopies

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {X Y Z W : Type}
 [TopologicalSpace X] [SmoothRetract X] [CompactSpace X]
 [TopologicalSpace Y] [SmoothRetract Y] [CompactSpace Y]
 [TopologicalSpace Z] [SmoothRetract Z] [CompactSpace Z]
 [TopologicalSpace W] [SmoothRetract W] [CompactSpace W]
variable {I : Type} [Finite I] {k h : I → ℕ}
  {f : AttachingMaps k h X} {g : AttachingMaps h k Y} {c : X → Y}

lemma cylinderTrace_ambientIsotopy {e : X ≃ₜ X} {U} (a : IsAmbientIsotopyEnd e U) :
    cylinderTrace X •• homeomorphTrace e = cylinderTrace X := by
  obtain ⟨p, d, l, r,-⟩ := a
  apply cylinder_comp_of_isotopy e (h := fun z => p (z.2.val, z.1)) l r
  · have h : Continuous p := continuous_snd.comp d.cont
    fun_prop
  intro t; exact (d.of_track t).bijective

lemma CommutesWithCylinder.w_ambientIsotopy {u : Trace X Y} (a : CommutesWithCylinder u)
    {e : X ≃ₜ X} {U} (q : IsAmbientIsotopyEnd e U)
    {d : Y ≃ₜ Y} {V} (r : IsAmbientIsotopyEnd d V) :
    (homeomorphTrace e •• u •• homeomorphTrace d).withCylinder = u.withCylinder := by
  unfold Trace.withCylinder
  rw [← trace_assoc, cylinderTrace_ambientIsotopy q,← trace_assoc]
  unfold CommutesWithCylinder at a
  rw [a, trace_assoc, cylinderTrace_ambientIsotopy r]

/--
Agreement of the attaching regions and the exterior identification suffices to compare the
traces.
-/
lemma FramedSurgery.relabel {D : Type} [Finite D] {k' h' : D → ℕ}
    {m : AttachingMaps k' h' Z} {n : AttachingMaps h' k' W} {d : Z → W}
    (a : FramedSurgery f g c) (b : FramedSurgery m n d)
    (x : X ≃ₜ Z) (y : Y ≃ₜ W)
    (p : handleBlocks k h ≃ₜ handleBlocks k' h')
    (i : attachingRegions k h ≃ₜ attachingRegions k' h')
    (j : attachingRegions h k ≃ₜ attachingRegions h' k')
    (u : ∀ r, x (attachingMap f r) = attachingMap m (i r)) (v : ∀ r, y (attachingMap g r) = attachingMap n (j r))
    (u' : ∀ r, p (attachingFaces k h r) = attachingFaces k' h' (i r)) (v' : ∀ r, p (beltFaces k h r) = beltFaces k' h' (j r))
    (e : ∀ z, z ∈ closedExterior f ↔ x z ∈ closedExterior m)
    (q : ∀ z ∈ closedExterior f, y (c z) = d (x z)) :
    b.trace = homeomorphTrace x.symm •• a.trace •• homeomorphTrace y := by
  have eq : a.trace = homeomorphTrace x •• b.trace •• homeomorphTrace y.symm := by
    apply a.trace_eq_of_presentation
    refine b.isSurgeryTrace.iso x y p i j u v u' v' fun z w => ?_
    simp only [gluedOnExterior, ← e]
    exact and_congr_right (fun h => by rw [← q z h, y.injective.eq_iff])
  rw [eq, trace_assoc, trace_assoc, homeomorphTrace_pair', one_right,← trace_assoc, homeomorphTrace_pair', one_left]

omit [CompactSpace X] [CompactSpace Z] [Finite I] in
lemma mem_closedExterior_iff {D : Type} [Finite D] {k' h' : D → ℕ} {m : AttachingMaps k' h' Z}
    (a : AdmissibleAttachingMaps f) (b : AdmissibleAttachingMaps m)
    (e : X ≃ₜ Z)
    (i : attachingRegions k h ≃ₜ attachingRegions k' h')
    (u : ∀ z, e (attachingMap f z) = attachingMap m (i z))
    (v : ∀ z, z ∈ range (attachingEdges k h) ↔ i z ∈ range (attachingEdges k' h')) (x : X) :
    x ∈ closedExterior f ↔ e x ∈ closedExterior m := by
  by_cases t : x ∈ range (attachingMap f)
  · obtain ⟨z, rfl⟩ := t
    rw [u, a.attachingMap_mem_iff, b.attachingMap_mem_iff, v]
  refine iff_of_true ((framedCircle f x).resolve_left t)
    ((framedCircle m _).resolve_left ?_)
  rintro ⟨z, d⟩
  obtain ⟨w, rfl⟩ := i.surjective z
  exact t ⟨w, e.injective ((u _).trans d)⟩

omit [CompactSpace X] [Finite I] [TopologicalSpace X] [SmoothRetract X] in
lemma mem_coreImages_iff (f : AttachingMaps k h X) (x : X) :
    x ∈ coreImages f ↔ ∃ z : attachingRegions k h, attachingMap f z = x ∧ z.2.2 = 0 := by
  constructor
  · intro d; obtain ⟨i, w, rfl⟩ := mem_iUnion.mp d; exact ⟨⟨_, w, 0⟩, rfl, rfl⟩
  rintro ⟨⟨i, u, v⟩, rfl, p⟩
  obtain rfl : v = 0 := p; exact mem_coreImages f i u

omit [CompactSpace X] [CompactSpace Z] [Finite I] [SmoothRetract X] [SmoothRetract Z] in
lemma mem_openExterior_iff {D : Type} [Finite D] {k' h' : D → ℕ} {m : AttachingMaps k' h' Z}
    (e : X ≃ₜ Z)
    (i : attachingRegions k h ≃ₜ attachingRegions k' h')
    (u : ∀ z, e (attachingMap f z) = attachingMap m (i z))
    (v : ∀ z, z.2.2 = 0 ↔ (i z).2.2 = 0) (x : X) :
    x ∈ openExterior f ↔ e x ∈ openExterior m := by
  unfold openExterior
  rw [mem_compl_iff, mem_compl_iff, mem_coreImages_iff, mem_coreImages_iff,
      i.surjective.exists]
  apply not_congr
  apply exists_congr
  intro r
  rw [← v,← u, e.injective.eq_iff]

def mapAttachingFamily (e : X → Z) (f : AttachingMaps k h X) : AttachingMaps k h Z :=
  fun r => e ∘ f r

variable {e : X ≃ₜ Z} {d : Y ≃ₜ W}

omit [CompactSpace X] [CompactSpace Z] [Finite I] in
lemma AdmissibleAttachingMaps.cast (a : AdmissibleAttachingMaps f) (m : IsDiffeomorphism ⇑e) :
    AdmissibleAttachingMaps (mapAttachingFamily (⇑e) f) :=
  ⟨fun _ _ w => (a.localDiffeoAt _ _ w).join (m.localDiffeoAt _), e.injective.comp a.injective⟩

omit [CompactSpace X] [CompactSpace Z] [SmoothRetract X] [SmoothRetract Z] in
lemma openExterior_cast (e : X ≃ₜ Z) (f : AttachingMaps k h X) :
    e '' openExterior f = openExterior (mapAttachingFamily (⇑e) f) := by
  ext x; obtain ⟨y, rfl⟩ := e.surjective x
  rw [e.injective.mem_set_image]
  exact mem_openExterior_iff e (.refl _) (fun _ => rfl) (fun _ => Iff.rfl) y

namespace FramedSurgery
variable (a : FramedSurgery f g c)
include a

omit [CompactSpace X] [CompactSpace Y] [CompactSpace Z] [CompactSpace W] in
lemma cast (m : IsDiffeomorphism ⇑e) (n : IsDiffeomorphism ⇑d) :
    FramedSurgery (mapAttachingFamily (⇑e) f) (mapAttachingFamily (⇑d) g) (d ∘ c ∘ e.symm) := by
  refine ⟨a.sourceAdmissible.cast m, a.targetAdmissible.cast n, ?_,?_,?_⟩
  · rw [← openExterior_cast]
    have p : MapsTo ⇑e.symm (e '' openExterior f) (openExterior f) :=
      by rintro _ ⟨u, w, rfl⟩; simpa using w
    exact ((m.symm.diffeoOn _).join a.diffeoOn p).join (n.diffeoOn univ) (mapsTo_univ ..)
  · rw [← openExterior_cast, image_comp, image_comp,← openExterior_cast]
    have h' : e.symm '' (e '' openExterior f) = openExterior f := by
      rw [← image_comp, show ⇑e.symm ∘ ⇑e = id from e.left_inv.comp_eq_id, image_id]
    rw [h', a.exteriorImage]
  intro i x y r w
  simp [mapAttachingFamily, a.switchesRadialCoordinates i x y w]

lemma cast_trace (m : IsDiffeomorphism ⇑e) (n : IsDiffeomorphism ⇑d) :
    (a.cast m n).trace = homeomorphTrace e.symm •• a.trace •• homeomorphTrace d :=
  a.relabel _ _ _ (.refl _) (.refl _) (.refl _)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (Handles.mem_closedExterior_iff a.sourceAdmissible (a.sourceAdmissible.cast m) e (.refl _) (fun _ => rfl) (by simp)) (by simp)

end FramedSurgery
end DifferentialTopology.Handles

end

end

end OAI
