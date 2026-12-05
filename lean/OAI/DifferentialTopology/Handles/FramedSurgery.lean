module

public import OAI.DifferentialTopology.Handles.AttachingMaps

/-! A framed surgery identifies the complements of two families of core spheres. The identification interchanges radial coordinates near each attaching region. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {X Y : Type}
 [TopologicalSpace X]
 [TopologicalSpace Y]

variable [SmoothRetract X] [SmoothRetract Y]
variable {I : Type} {n m : ℕ} {k h : I → ℕ}

abbrev radialCoordinates (x : unitEuclideanSphere n) (y : unitEuclideanSphere m) (r : ℝ) :
    attachingChartDomain n m := (x, r • y.val)

lemma norm_snd_radialCoordinates (x : unitEuclideanSphere n) (y : unitEuclideanSphere m) {r : ℝ}
    (p : 0 ≤ r) :
    ‖(radialCoordinates x y r).2‖ = r := norm_fromPolar (q := (y, r)) p

lemma radialCoordinates_mem (x : unitEuclideanSphere n) (y : unitEuclideanSphere m) {r}
    (d : r ∈ Ioc (0 : ℝ) 1) :
    ‖(radialCoordinates x y r).2‖ ≤ 1 :=
  (norm_snd_radialCoordinates x y d.1.le).le.trans d.2

structure FramedSurgery (f : AttachingMaps k h X) (g : AttachingMaps h k Y) (c : X → Y) : Prop where
  sourceAdmissible : AdmissibleAttachingMaps f
  targetAdmissible : AdmissibleAttachingMaps g
  diffeoOn : DiffeoOn c (openExterior f)
  exteriorImage : c '' openExterior f = openExterior g
  switchesRadialCoordinates : ∀ (i : I) (x : unitEuclideanSphere (k i)) (y : unitEuclideanSphere (h i)) {r}, r ∈ Ioc (0 : ℝ) 1 →
    c (f i (radialCoordinates x y r)) = g i (radialCoordinates y x r)

variable {f : AttachingMaps k h X} {g : AttachingMaps h k Y} {c : X → Y}

lemma AdmissibleAttachingMaps.mem_openExterior_of_radius_pos (a : AdmissibleAttachingMaps f)
    (i : I) (x : unitEuclideanSphere (k i)) (y : unitEuclideanSphere (h i)) {r} (d : r ∈ Ioc (0 : ℝ) 1) :
    f i (radialCoordinates x y r) ∈ openExterior f :=
  (a.mem_openExterior_iff (radialCoordinates_mem x y d)).mpr (fromPolar_ne (q := (y, r)) d.1)

namespace FramedSurgery
variable (a : FramedSurgery f g c)
include a

lemma maps : MapsTo c (openExterior f) (openExterior g) := a.exteriorImage ▸ mapsTo_image _ _
lemma bij : BijOn c (openExterior f) (openExterior g) :=
  ⟨a.maps, a.diffeoOn.injOn, a.exteriorImage.symm.subset⟩

lemma seam (p : commonBoundaries k h) :
    c (attachingMap f (attachingEdges k h p)) = attachingMap g (beltEdges k h p) := by
  simpa [radialCoordinates, attachingMap, attachingEdges, beltEdges, sigmaMap, Sigma.map, attachingCoordinates, beltEdge, attachingEdge] using
    a.switchesRadialCoordinates _ p.2.1 p.2.2 (right_mem_Ioc.mpr zero_lt_one)

omit a [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y] in
lemma exists_radialCoordinates {z : attachingChartDomain n m} (w : z.2 ≠ 0) :
    ∃ y, z = radialCoordinates z.1 y ‖z.2‖ :=
  ⟨normalize w, Prod.ext rfl (show z.2 = ‖z.2‖ • (normalize w).val from by simp [normalize, w])⟩

lemma mem_closedExterior_iff {x : X} (w : x ∈ openExterior f) :
    c x ∈ closedExterior g ↔ x ∈ closedExterior f := by
  constructor
  · intro d j
    obtain ⟨i, z, r, rfl⟩ := mem_iUnion.mp j
    change ‖z.2‖ < 1 at r
    obtain ⟨y, e⟩ := exists_radialCoordinates ((a.sourceAdmissible.mem_openExterior_iff r.le).mp w)
    rw [e, a.switchesRadialCoordinates] at d
    · exact d (mem_iUnion.mpr ⟨i, _, by
        rw [mem_ofPred, norm_snd_radialCoordinates]
        · exact r
        exact norm_nonneg _, rfl⟩)
    exact ⟨norm_pos_iff.mpr ((a.sourceAdmissible.mem_openExterior_iff r.le).mp w), r.le⟩
  intro d j
  obtain ⟨i, z, r, q⟩ := mem_iUnion.mp j
  change ‖z.2‖ < 1 at r
  have v := (a.targetAdmissible.mem_openExterior_iff r.le).mp (q ▸ a.maps w)
  obtain ⟨y, e⟩ := exists_radialCoordinates v
  have s := And.intro (norm_pos_iff.mpr v) r.le
  rw [e, ← a.switchesRadialCoordinates _ y _ s] at q
  have k := a.diffeoOn.injOn (a.sourceAdmissible.mem_openExterior_of_radius_pos _ _ _ s) w q
  exact d (mem_iUnion.mpr ⟨i, radialCoordinates y z.1 ‖z.2‖, by rw [mem_ofPred, norm_snd_radialCoordinates _ _ (norm_nonneg _)]; exact r, k⟩)

lemma bij_closedExterior : BijOn c (closedExterior f) (closedExterior g) := by
  refine ⟨fun _ w => (a.mem_closedExterior_iff (closedExterior_subset_openExterior f w)).mpr w, a.diffeoOn.injOn.mono (closedExterior_subset_openExterior f),?_⟩
  rintro y w
  obtain ⟨x, p, rfl⟩ := a.bij.surjOn (closedExterior_subset_openExterior g w)
  exact ⟨x, (a.mem_closedExterior_iff p).mp w, rfl⟩

lemma exists_exterior_homeomorph [CompactSpace X] : ∃ q : closedExterior f ≃ₜ closedExterior g,
    (∀ x, (q x).val = c x) := by
  have : CompactSpace (closedExterior f) := isCompact_iff_compactSpace.mp a.sourceAdmissible.closed.isCompact
  have pc : Continuous (fun x : closedExterior f => (⟨c x.val, a.bij_closedExterior.mapsTo x.prop⟩ : closedExterior g)) :=
    (a.diffeoOn.cont.comp_continuous continuous_subtype_val
      (fun x : closedExterior f => closedExterior_subset_openExterior f x.prop)).subtype_mk _
  obtain ⟨q, q0⟩ := (show ContinuousInjection _ from ⟨pc, fun _ _ h =>
    Subtype.ext (a.bij_closedExterior.injOn (Subtype.prop _) (Subtype.prop _) (congr_arg Subtype.val h))⟩).exists_homeomorph (by
    rintro ⟨y, r⟩
    obtain ⟨x, w, rfl⟩ := a.bij_closedExterior.surjOn r
    exact ⟨⟨x, w⟩, rfl⟩)
  refine ⟨q, fun x => ?_⟩
  change (⇑q x).val = _
  rw [q0]

lemma exterior_pushout [CompactSpace X] :
    CompactPushout (beltEdges k h) a.sourceAdmissible.edgeInExterior (attachingMap g) (fun z : closedExterior f => c z.val) := by
  obtain ⟨e, q⟩ := a.exists_exterior_homeomorph
  rw [show (fun z : closedExterior f => c z.val) = Subtype.val ∘ e from funext fun z => (q z).symm]
  refine a.targetAdmissible.attachment_pushout.iso (.refl _) e (swapBoundaries k h)
    (fun _ => rfl) (fun z => Subtype.ext ((q _).trans (a.seam z)))

lemma reverse_of_inverse {d : Y → X} (d0 : DiffeoOn d (openExterior g))
    (inv : LeftInvOn d c (openExterior f)) :
    FramedSurgery g f d := by
  refine ⟨a.targetAdmissible, a.sourceAdmissible, d0,?_,?_⟩
  · rw [← a.exteriorImage, ← image_comp, image_congr (show EqOn (d ∘ c) id _ from inv), image_id]
  · intro i x y r p
    rw [← a.switchesRadialCoordinates _ _ _ p]
    exact inv (a.sourceAdmissible.mem_openExterior_of_radius_pos _ _ _ p)

lemma partial_home [Nonempty X] [Finite I] :
    ∃ e : OpenPartialHomeomorph X Y, ⇑e = c ∧ e.source = openExterior f ∧
      e.target = openExterior g ∧ FramedSurgery g f (⇑e.symm) := by
  obtain ⟨e, s, rfl⟩ := a.diffeoOn.exists_partialHomeomorph a.sourceAdmissible.isOpen_openExterior
  have t : e.target = openExterior g := by rw [← e.image_source_eq_target, s, a.exteriorImage]
  refine ⟨e, rfl, s, t, a.reverse_of_inverse ?_ ?_⟩
  · rw [← t]; exact DiffeoOn.symm (s.symm ▸ a.diffeoOn)
  rw [← s]; exact e.leftInvOn

lemma swap [Nonempty X] [Finite I] :
    ∃ d, FramedSurgery g f d ∧ LeftInvOn d c (openExterior f) ∧ LeftInvOn c d (openExterior g) := by
  obtain ⟨e, rfl, s, t, b⟩ := a.partial_home
  exact ⟨_, b, s ▸ e.leftInvOn, t ▸ e.symm.leftInvOn⟩

end FramedSurgery
end DifferentialTopology.Handles

end

end

end OAI
