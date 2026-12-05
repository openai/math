module

public import OAI.DifferentialTopology.Handles.SurgeryResult
public import OAI.DifferentialTopology.Handles.ResizeTrace
public import OAI.DifferentialTopology.Handles.GlueSlices

/-! Identifying the change of sublevel at a critical point with a framed surgery. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {X Y : Type}
 [TopologicalSpace X] [SmoothRetract X] [CompactSpace X]
 [TopologicalSpace Y] [SmoothRetract Y] [CompactSpace Y]
variable {I : Type} [Finite I] {k h : I → ℕ}
  {f : AttachingMaps k h X} {g : AttachingMaps h k Y} {c : X → Y}

omit [TopologicalSpace X] [SmoothRetract X] [CompactSpace X] [TopologicalSpace Y] [SmoothRetract Y]
    [CompactSpace Y] in
lemma glue_extensions {A : Type} {p : A → X} {q : A → Y} {S : Set X} {T : Set Y}
   (i : Injective p) (j : Injective q) (n : BijOn c S T)
   (h : Disjoint (range p) S)
   (w : Disjoint (range q) T) :
 ∃ d, BijOn d (range p ∪ S) (range q ∪ T) ∧ EqOn d c S ∧ ∀ x, d (p x) = q x := by
 classical
 let d x := if t : x ∈ range p then q t.choose else c x
 have a : EqOn d c S := fun _ m => dite_eq_right (disjoint_right.mp h m)
 have b (x) : d (p x) = q x :=
  have t := mem_range_self (f := p) x
  (dite_eq_left t).trans (congr_arg _ (i t.choose_spec))
 have t : BijOn d (range p) (range q) := by
   refine ⟨?_,?_,?_⟩
   · rintro _ ⟨x, rfl⟩; exact ⟨_, (b _).symm⟩
   · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ e
     rw [b, b] at e; rw [j e]
   · rintro _ ⟨x, rfl⟩; exact ⟨_, mem_range_self x, b _⟩
 have z := n.congr a.symm
 refine ⟨d, t.union z ?_, a, b⟩
 rintro x (m|m) y (l|l) e
 · exact t.injOn m l e
 · exact False.elim ((disjoint_left.mp w (t.mapsTo m)) (e ▸ z.mapsTo l))
 · exact False.elim ((disjoint_left.mp w (t.mapsTo l)) (e ▸ z.mapsTo m))
 · exact z.injOn m l e

abbrev openBoundaryCollars (k h : I → ℕ) :=
    Σ i, (commonBoundary (euclidean (k i)) (euclidean (h i)) × ↥(Ioo (0 : ℝ) 1))
abbrev radialCollarMap (f : AttachingMaps k h X) (z : openBoundaryCollars k h) : X :=
 f z.1 (radialCoordinates z.2.1.1 z.2.1.2 z.2.2.val)

def swapCollars (k h : I → ℕ) : openBoundaryCollars k h ≃ openBoundaryCollars h k where
 toFun z := ⟨z.1, z.2.1.swap, z.2.2⟩
 invFun z := ⟨z.1, z.2.1.swap, z.2.2⟩

omit [CompactSpace X] [Finite I] in
lemma AdmissibleAttachingMaps.radialCollarMap_injective (p : AdmissibleAttachingMaps f) :
    Injective (radialCollarMap f) := by
 rintro ⟨i, ⟨x, y⟩, r, m, l⟩ ⟨j, ⟨u, z⟩, s, b, w⟩ e
 have n := radialCoordinates_mem x y ⟨m, l.le⟩
 have n' := radialCoordinates_mem u z ⟨b, w.le⟩
 obtain rfl := p.index_eq n n' e
 obtain ⟨rfl, t⟩ := Prod.mk.inj (p.parameters_eq n n' e)
 obtain ⟨rfl, rfl⟩ := Prod.mk.inj (fromPolar_inj (q := (y, r)) (c := (z, s)) m b t)
 rfl

omit [CompactSpace X] [Finite I] in
lemma AdmissibleAttachingMaps.inset_openExterior (p : AdmissibleAttachingMaps f) :
   range (radialCollarMap f) ∪ closedExterior f = openExterior f := by
 ext x
 constructor
 · rintro (⟨⟨i, ⟨u, z⟩, s, b, w⟩, rfl⟩|m)
   · exact p.mem_openExterior_of_radius_pos i _ _ ⟨b, w.le⟩
   exact closedExterior_subset_openExterior f m
 intro m
 by_cases n : x ∈ closedExterior f
 · exact Or.inr n
 unfold closedExterior at n
 obtain ⟨i, z, w, rfl⟩ := mem_iUnion.mp (not_not.mp n)
 change ‖z.2‖ < 1 at w
 have a := (p.mem_openExterior_iff w.le).mp m
 obtain ⟨y, e⟩ := FramedSurgery.exists_radialCoordinates a
 exact Or.inl ⟨⟨i, (z.1, y),‖z.2‖, norm_pos_iff.mpr a, w⟩, congr_arg _ e.symm⟩

omit [TopologicalSpace X] [SmoothRetract X] [CompactSpace X] [Finite I] in
lemma radialCollarMap_disjoint_exterior (f : AttachingMaps k h X) : Disjoint
    (range (radialCollarMap f)) (closedExterior f) := by
 rw [disjoint_left]
 rintro _ ⟨⟨i, ⟨x, y⟩, r, m, l⟩, rfl⟩ w
 exact w (mem_iUnion.mpr
   ⟨i, radialCoordinates x y r, mem_ofPred.mpr ((norm_snd_radialCoordinates x y m.le).trans_lt l), rfl⟩)

omit [CompactSpace X] [Finite I] in
lemma ExtendedAttachingMaps.mem_closedExterior {R : ℝ} (p : ExtendedAttachingMaps f R)
    (i : I) {z : attachingChartDomain (k i) (h i)} (l : ‖z.2‖ ∈ Icc 1 R) : f i z ∈ closedExterior f := by
 intro e
 obtain ⟨j, t, m, q⟩ := mem_iUnion.mp e
 have v := (show ‖t.2‖ < 1 from m).le.trans (l.1.trans l.2)
 obtain rfl := p.disjointImages v l.2 q
 obtain rfl := (p.diffeoOn j).injOn v l.2 q
 exact l.1.not_gt m

-- Glue the radial data on both sides of the seam.
omit [CompactSpace X] [CompactSpace Y] in
theorem assemble_framed_surgery
   (p : AdmissibleAttachingMaps f) (q : AdmissibleAttachingMaps g)
   (s : DiffeoOn c (closedExterior f))
   (o : BijOn c (closedExterior f) (closedExterior g))
   (m : ∀ᶠ r : ℝ in 𝓝 1, 1 ≤ r → ∀ i x y,
              c (f i (radialCoordinates x y r)) = g i (radialCoordinates y x r)) :
 ∃ d, FramedSurgery f g d ∧ EqOn d c (closedExterior f) := by
 obtain ⟨d, b, e, w⟩ := glue_extensions p.radialCollarMap_injective
      (q.radialCollarMap_injective.comp (swapCollars k h).injective) o (radialCollarMap_disjoint_exterior f)
      (by rw [(swapCollars k h).surjective.range_comp]; exact radialCollarMap_disjoint_exterior g)
 rw [(swapCollars k h).surjective.range_comp, p.inset_openExterior, q.inset_openExterior] at b
 obtain ⟨R, hR, P⟩ := p.exists_extension

 have eq : ∀ᶠ r in 𝓝 (1:ℝ), ∀ i x y, d (f i (radialCoordinates x y r)) = g i (radialCoordinates y x r) := by
    filter_upwards [m, Ioo_mem_nhds zero_lt_one hR] with r h t
    intro i x y
    rcases lt_or_ge r 1 with a|a
    · exact w ⟨i, (x, y), r, t.1, a⟩
    exact (e (P.mem_closedExterior _ (by rw [norm_snd_radialCoordinates _ _ t.1.le]; exact ⟨a, t.2.le⟩))).trans (h a i x y)
 have near (t : ℝ) (n : t ≤ 1) : ∀ᶠ r in 𝓝 t, 0 < r → ∀ i x y,
     d (f i (radialCoordinates x y r)) = g i (radialCoordinates y x r) := by
    rcases n.eq_or_lt with rfl|n
    · exact eq.mono fun _ a _ => a
    filter_upwards [gt_mem_nhds n] with r h s i x y using w ⟨i, (x, y), r, s, h⟩

 refine ⟨d, ⟨p, q, ⟨?_, b.injOn⟩, b.image_eq,
    fun i x y t n => (near t n.2).self_of_nhds n.1 i x y⟩, e⟩
 intro u r
 by_cases a : u ∈ range (attachingMap f)
 · obtain ⟨⟨i, z⟩, rfl⟩ := a
   let t := attachingCoordinates z
   have N : t.2 ≠ 0 := (p.mem_openExterior_iff (attachingCoordinates_closedAttachingDomain _)).mp r
   have : Nonempty (unitEuclideanSphere (h i)) := ⟨normalize N⟩
   refine LocalDiffeoAt.descend_localDiffeoAt (p := f i) (x := t)
      (((pivot_localDiffeoAt N).join (q.localDiffeoAt i _ (by rw [norm_swapRadialCoordinates]; exact attachingCoordinates_closedAttachingDomain z))).congrNear ?_)
      (p.localDiffeoAt _ _ (attachingCoordinates_closedAttachingDomain z))
   filter_upwards [continuousAt_snd.norm.eventually (near ‖t.2‖ (attachingCoordinates_closedAttachingDomain _)),
      continuousAt_snd.eventually_ne N] with z h nz
   have g := norm_pos_iff.mpr nz
   obtain ⟨y, k⟩ := FramedSurgery.exists_radialCoordinates nz
   simp only [comp_apply]
   rw [k, h g, pivot_radialCoordinates _ _ g]

 have j : ∀ᶠ z in 𝓝 u, z ∈ closedExterior f :=
    (p.continuousInjection.isClosedEmbedding.isClosed_range.isOpen_compl.eventually_mem a).mono fun _ h d => by
      obtain ⟨i, z, l, rfl⟩ := mem_iUnion.mp d
      exact h (mem_attachingImage f _ _ (show ‖z.2‖ < 1 from l).le)
 exact (s.localDiffeoAt u j.self_of_nhds).congrNear (j.mono fun _ h => e h)

end DifferentialTopology.Handles
end
end
end OAI

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {X : Type}
 [TopologicalSpace X] [SmoothRetract X]
open scoped Levels
variable {f : X → ℝ} {a b : ℝ} [MorseData f]
   [RegularLevel f a] [RegularLevel f b] [Nonempty (levelSet f a)] [Nonempty (levelSet f b)]
   {E : Set X} {u : ℝ × X → X} {I : Set ℝ}
   {p q : ℕ} {L : SingleAttachingMap p q (levelSet f a)} {R : SingleAttachingMap q p (levelSet f b)}
   {V : Type} [TopologicalSpace V] [CompactSpace V] [T2Space V] {d : V → X}

theorem critical_trace_is_surgery (N : p + q = 5) (l : a < b)
   (t : LevelTrivialization f E u a I) (ia : a ∈ I) (ib : b ∈ I)
   (h : AdmissibleAttachingMaps (singletonAttachment L)) (r : AdmissibleAttachingMaps (singletonAttachment R))
   (lot0 : closedExterior (singletonAttachment L) = levelRestriction E f a)
   (lot1 : closedExterior (singletonAttachment R) = levelRestriction E f b)
   (m : ∀ᶠ r : ℝ in 𝓝 1, 1 ≤ r → ∀ x y,
             u (b, (L (radialCoordinates x y r)).val) = (R (radialCoordinates y x r)).val)
   (P : ContinuousInjection d) (goes : ∀ v, d v ∈ levelBand f a b)
   (cover : ∀ x ∈ levelBand f a b, x ∈ E ∨ x ∈ range d)
   (left : ∀ x : levelSet f a, x.val ∈ range d ↔ x ∈ range (singleAttachingMap L))
   (right : ∀ y : levelSet f b, y.val ∈ range d ↔ y ∈ range (singleAttachingMap R))
   (stitch : range (movingBoundary u a b f L) = E ∩ range d)
   (brick : CompactRadialBody (endpointOrExterior f a b E d)) :
   SortedTrace (levelTrace f l.le) := by
 have w := t.end_diffeoOn ib
 have z := t.end_bij ib
 rw [← lot0] at w z
 rw [← lot1] at z
 obtain ⟨c, n, e⟩ := assemble_framed_surgery h r w z (by
    filter_upwards [m] with r eq s i x y
    exact (congr_arg (toSubtypeOrDefault (levelSet f b)) (eq s x y)).trans (toSubtypeOrDefault_at _))

 have tr (x) (m : x ∈ closedExterior (singletonAttachment L)) :=
     (congr_arg Subtype.val (e m)).trans (t.end_eq ib (lot0.subset m))
 rw [glue_critical_slices l t ia ib n lot0 tr P goes cover left right stitch brick]
 have D : IndexedSurgeryBatch Unit p n.trace.withCylinder := by
    change HasSurgeryPresentation (constantIndex Unit p) (constantIndex Unit (complementaryIndex p)) _
    rw [show complementaryIndex p = q by unfold complementaryIndex; omega]
    exact n.surgeryPresentation
 exact (SurgeryBatch.mk D).sorted (by omega) levelSet_height

end DifferentialTopology.Handles

end

end

end OAI
