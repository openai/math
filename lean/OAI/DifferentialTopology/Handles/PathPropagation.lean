module

public import OAI.DifferentialTopology.Handles.TerminalModels

/-! Propagating a local condition across regular sheets and their junctions. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

structure PropagatesOnSheets (W P : Set complexTwoSpace) : Prop where
  regular : P ⊆ regularLocus W
  locallyConstant:∀x∈regularLocus W,∀ᶠy in 𝓝 x, y∈regularLocus W→(x∈P ↔ y∈P)
  crossesJunction:∀{χ},HasJunctionModel W χ→(∀ᶠy in 𝓝 0,y∈offAxisSheet→χ y∈P)→∃ᶠz in 𝓝 0,z∈transverseHalfPlane ∧ χ z∈P

/-- Frequent on H near A. -/
def AccessibleFrom(A H P:Set complexTwoSpace):Prop:=∃x∈A, ∃ᶠy in 𝓝 x, y∈H ∧ y∈P

def AgreeNear (E M W : Set complexTwoSpace) : Prop :=
   ∀x∈E, ∀ᶠy in 𝓝 x, y∈W ↔ y∈M

/-- A compact sheet with the local propagation property at its boundary circle. -/
structure PropagationPiece (g : FramedCircle) (M B : Set complexTwoSpace) : Prop where
  compact : IsCompact M
  containsBoundary : g.support ⊆ M
  propagation : M = g.support ∨ (BoundaryModel g M closedUnitDisk ∧
      ∀ W P,
       AgreeNear (M\(g.support ∪ B)) M W →
       PropagatesOnSheets W P → AccessibleFrom g.support (M\g.support) P → CountablyParametrized 1 (M\P))

variable {g : FramedCircle} {A B K H M N W P S : Set complexTwoSpace}
lemma FramedCircle.parametrizedDimension (g : FramedCircle) : CountablyParametrized 1 g.support := by
 rw [g.image_eq_range_circle,←image_univ]
 exact countablyParametrized_source g.circle (fun _ _ => g.smoothAt _) (by intro _ _; rw[size_unitCircle])

lemma FramedCircle.propagationPiece (g : FramedCircle) : PropagationPiece g g.support B :=
    ⟨g.isCompact_image, Subset.rfl, Or.inl rfl⟩

lemma PropagationPiece.congrNear {h : FramedCircle} (s : PropagationPiece g M B)
    (t : SameBoundaryGerm h.chart g.chart) : PropagationPiece h M B := by
 refine ⟨s.compact, t.framedCircle_image_eq.symm ▸ s.containsBoundary,?_⟩
 rw[t.framedCircle_image_eq]
 rcases s.propagation with v|v
 · exact Or.inl v
 right; exact ⟨v.1.congrNear t, v.2⟩

lemma PropagatesOnSheets.full (u : PropagatesOnSheets W P) (h : CountablyParametrized 1 (W\P)) :
    P = regularLocus W := by
 refine Subset.antisymm u.regular ?_
 intro x i
 obtain ⟨z, ⟨m, b⟩, t⟩ := ((RegularSheetPoint.frequently_regular_outside i h).and_eventually (u.locallyConstant _ i)).exists
 exact (t m).mpr <| not_not.mp fun v => b ⟨regularLocus_sub m, v⟩

lemma PropagatesOnSheets.propagate_connected (u : PropagatesOnSheets W P)
   (c : IsPreconnected H) (d : H ⊆ regularLocus W)
   (l : (P ∩ H).Nonempty) : H ⊆ P := by
 obtain ⟨x, p, i⟩ := l
 intro y j
 refine (c.induction₂' (fun x y => x ∈ P ↔ y ∈ P) ?_
    (fun _ _ _ _ _ _ => Iff.trans) i j).mp p
 intro y n
 filter_upwards[self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
     (u.locallyConstant y (d n))] with _ m h
 exact ⟨h (d m), (h (d m)).symm⟩

lemma AccessibleFrom.nonempty_inter_of_local_inclusion (a : AccessibleFrom A H P)
    (b:∀x∈A,∀ᶠy in 𝓝 x, y∈H→y∈K):
   (P ∩ K).Nonempty := by
 obtain ⟨x, i, d⟩ := a
 obtain ⟨y, ⟨j, k⟩, u⟩ := (d.and_eventually (b _ i)).exists
 exact ⟨y, k, u j⟩

/-- Conditions on the sheets attached to the outgoing circles. -/
structure PropagationStage (t : FramedSurface) (C : t.Outlet → Set complexTwoSpace)
    (B : Set complexTwoSpace) : Prop where
  disjoint : Disjoint t.image B
  propagationPieces :∀ i, PropagationPiece (t.outgoingBoundary i) (C i) B
  overlaps :∀ i, t.image ∩ C i = (t.outgoingBoundary i).support
  pairwiseOverlap : Pairwise (fun i j => C i ∩ C j ⊆ t.image ∪ B)
def supportWithOutlets (t : FramedSurface) (C : t.Outlet → Set complexTwoSpace) := t.image ∪ ⋃i, C i

namespace FramedSurface
variable (t : FramedSurface)
lemma exit_node (i : t.Outlet) : t.markedPoint i ∈ t.interiorImage :=
    t.outgoingBoundary_subset_interior _ (t.markedPoint_edge i)
lemma regularImage_eq : t.regularImage = t.interiorImage \ ⋃i, (t.outgoingBoundary i).support := by
 have h : t.sites.axisCircles =⋃i : t.Outlet, range (t.sites.generatingCircle i.1 i.2) := by
    ext
    constructor
    · intro m
      obtain ⟨p, i, r, u⟩ := (t.sites.axisCircles_iff).mp m; exact mem_iUnion.mpr ⟨(⟨_, i⟩, r), u⟩
    intro m
    obtain ⟨i, x, rfl⟩ := mem_iUnion.mp m; exact t.sites.generatingCircle_axisCircles i.1.prop _ x
 rw[t.interiorImage_eq_image, regularImage, HandleSites.regularInterior, (t.embeddingOn_parametrization.injOn.mono (show t.sites.interior ⊆ t.sites.surface from sdiff_subset)).image_sdiff_subset
     (show t.sites.axisCircles ⊆ t.sites.interior from t.sites.axisCircles_subset_interior), h, image_iUnion]
 simp_rw[←range_comp t.parametrization]
 congr; ext i
 simp[FramedCircle.image_eq_range_circle, t.circle_outgoingBoundary]

lemma regularImage_pre : IsPreconnected t.regularImage := t.sites.preconnected_regularInterior.image _
    (t.continuousOn_parametrization.mono (sdiff_subset.trans sdiff_subset))
lemma regularImage_parametrizedDimension : CountablyParametrized 1 (t.image\t.regularImage) := by
 rw[regularImage_eq]
 apply (t.attachingBoundary.parametrizedDimension.union (countablyParametrized_iUnion (fun i => (t.outgoingBoundary i).parametrizedDimension))).subset
 unfold interiorImage; grind
end FramedSurface

namespace PropagationStage
variable {t : FramedSurface} {C : t.Outlet → Set complexTwoSpace} (h : PropagationStage t C B)
include h

lemma covers (i : t.Outlet) : C i ⊆ supportWithOutlets t C \ t.attachingBoundary.support := by
 refine fun x m => ⟨Or.inr (mem_iUnion.mpr ⟨_, m⟩), fun v =>?_⟩
 exact (t.outgoingBoundary_subset_interior i (h.overlaps i ▸ mem_inter (t.attachingBoundary_subset_image v) m)).2 v
lemma contains (i : t.Outlet) : Disjoint t.regularImage (C i) := by
 rw[t.regularImage_eq]
 exact disjoint_left.mpr fun _ x y =>
    x.2 (mem_iUnion.mpr ⟨_, h.overlaps i ▸ mem_inter x.1.1 y⟩)
lemma markedPoint_free (i : t.Outlet) {j : t.Outlet} (n : i ≠ j) : t.markedPoint i ∉ C j :=
   fun y => t.markedPoint_only i n (h.overlaps j ▸ mem_inter (t.exit_node i).1 y)

lemma regularImage_attachingRegion:∀x∈t.attachingBoundary.support,∀ᶠw in 𝓝 x,w∈supportWithOutlets t C \ t.attachingBoundary.support→w∈t.regularImage:=by
 intro x m
 filter_upwards [eventually_all.mpr (fun i =>
   (h.propagationPieces i).compact.isClosed.isOpen_compl.mem_nhds (fun u => (h.covers i u).2 m))]
   with w d v
 rw[t.regularImage_eq]
 have e : w ∉⋃i, C i := fun y => by obtain ⟨i, q⟩ := mem_iUnion.mp y; exact d i q

 exact ⟨⟨v.1.resolve_right e, v.2⟩, fun y => e (iUnion_mono (fun i => (h.propagationPieces i).containsBoundary) y)⟩

lemma regularImage_rest :
    AgreeNear t.regularImage t.image (supportWithOutlets t C) := by
 intro x m
 filter_upwards [eventually_all.mpr (fun i =>
   (h.propagationPieces i).compact.isClosed.isOpen_compl.mem_nhds (disjoint_left.mp (h.contains i) m))]
     with w d
 exact or_iff_left (fun y => by obtain ⟨_, q⟩ := mem_iUnion.mp y; exact d _ q)

lemma regularSheet_subset
   (u : PropagatesOnSheets W P)
   (a : AgreeNear (supportWithOutlets t C \ (t.attachingBoundary.support ∪ B)) (supportWithOutlets t C) W)
   (r : AccessibleFrom t.attachingBoundary.support (supportWithOutlets t C\t.attachingBoundary.support) P) :
   t.regularImage ⊆ P := by
 refine u.propagate_connected (t.regularImage_pre) (fun x i => ?_)
    (r.nonempty_inter_of_local_inclusion h.regularImage_attachingRegion)
 have j := t.regularImage_eq ▸ i
 exact (show RegularSheetPoint t.image x from t.regularLocus j.1).congrNear
   ((h.regularImage_rest _ i).mp ((a _ ⟨Or.inl j.1.1, not_or.mpr ⟨j.1.2, disjoint_left.mp h.disjoint j.1.1⟩⟩).mono fun _ h e => h.trans e))

lemma attached_subset (i : t.Outlet) : C i ⊆ supportWithOutlets t C :=
   (h.covers i).trans sdiff_subset

lemma local_union_eq (i : t.Outlet)
   (a : AgreeNear (supportWithOutlets t C \ (t.attachingBoundary.support ∪ B)) (supportWithOutlets t C) W) :
   ∀ᶠx in 𝓝 (t.markedPoint i),x∈W ↔ x∈t.image∪C i:=by
 filter_upwards[a _ ⟨Or.inl (t.exit_node i).1,
    not_or.mpr ⟨(t.exit_node i).2, disjoint_left.mp h.disjoint (t.exit_node i).1⟩⟩,
    eventually_all.mpr (fun j => eventually_all.mpr fun n : i ≠ j =>
     (show ∀ᶠx in 𝓝 (t.markedPoint i),x∉C j from (h.propagationPieces j).compact.isClosed.isOpen_compl.mem_nhds (h.markedPoint_free _ n)))]
    with x u d
 rw[u]
 refine ⟨?_, fun y => union_subset (show t.image ⊆ supportWithOutlets t C from subset_union_left)
      (h.attached_subset i) y⟩
 rintro (q|q)
 ·exact Or.inl q
 obtain ⟨j, y⟩ := mem_iUnion.mp q
 exact Or.inr ((not_not.mp (fun v => d j v y)) ▸ y)

lemma accessible_outlet (i : t.Outlet)
   (u : PropagatesOnSheets W P)
   (a : AgreeNear (supportWithOutlets t C \ (t.attachingBoundary.support ∪ B)) (supportWithOutlets t C) W)
   (z : t.regularImage ⊆ P)
   (d : BoundaryModel (t.outgoingBoundary i) (C i) closedUnitDisk) :
   AccessibleFrom (t.outgoingBoundary i).support (C i\(t.outgoingBoundary i).support) P := by
 refine ⟨_, t.markedPoint_edge i,?_⟩
 let n := t.junctionChart_app i
 rw [←t.at_markedPoint i]
 apply n.smoothAt.continuousAt.frequently
 have l := u.crossesJunction (t.hasJunctionModel _ d (h.local_union_eq _ a)) ((t.firstSheet_model i).mono fun _ w m => z (w.2 m))
 refine (l.and_eventually ((t.firstSheet_model i).and (t.secondSheet_model i d))).mono ?_
 rintro y ⟨⟨⟨m, k, f⟩, p⟩, ⟨x,-⟩, j⟩
 refine ⟨⟨j.mpr ⟨m, k, f.le⟩, fun v => f.ne' ?_⟩, p⟩
 exact congr_arg Complex.re (x.mp (t.outgoingBoundary_subset_interior _ v).1)

lemma restrict
   (a : AgreeNear (supportWithOutlets t C \ (t.attachingBoundary.support ∪ B)) (supportWithOutlets t C) W) (i : t.Outlet) :
   AgreeNear (C i\((t.outgoingBoundary i).support ∪ B)) (C i) W := by
 intro x m
 have b := not_or.mp m.2
 have n : x ∉ t.image := fun j => b.1 (h.overlaps i ▸ mem_inter j m.1)
 have d := not_or.mpr ⟨n, b.2⟩
 filter_upwards[a _ ⟨h.attached_subset _ m.1, not_or.mpr ⟨(h.covers _ m.1).2, b.2⟩⟩,
   t.isCompact_image.isClosed.isOpen_compl.mem_nhds n,
    eventually_all.mpr (fun j => eventually_all.mpr (fun v : i ≠ j =>
      (show ∀ᶠw in 𝓝 x,w∉C j from (h.propagationPieces j).compact.isClosed.isOpen_compl.mem_nhds
        (fun t => d (h.pairwiseOverlap v ⟨m.1, t⟩)))))]
    with y l r g
 rw[l]
 refine ⟨?_, fun v => h.attached_subset i v⟩
 rintro (d|v)
 · exact (r d).elim
 obtain ⟨j, q⟩ := mem_iUnion.mp v
 exact (not_not.mp fun v => g j v q) ▸ q

lemma propagationPiece : PropagationPiece t.attachingBoundary (supportWithOutlets t C) B := by
 have w : IsCompact (⋃i, C i) := isCompact_iUnion fun i => (h.propagationPieces i).compact
 refine ⟨t.isCompact_image.union w, t.attachingBoundary_subset_image.trans subset_union_left,
      Or.inr ⟨t.boundaryModel.add w.isClosed ?_,?_⟩⟩
 · exact disjoint_iUnion_right.mpr fun i => (subset_sdiff.mp (h.covers i)).2.symm

 intro W P a u r
 have e := h.regularSheet_subset u a r
 rw[supportWithOutlets, union_sdiff_distrib, iUnion_sdiff]
 refine CountablyParametrized.union (t.regularImage_parametrizedDimension.subset (sdiff_subset_sdiff_right e)) (countablyParametrized_iUnion fun i =>?_)
 rcases (h.propagationPieces i).propagation with z|z
 · rw[z]; exact (FramedCircle.parametrizedDimension _).subset sdiff_subset
 exact z.2 _ _ (h.restrict a i) u <| h.accessible_outlet i u a e z.1

end PropagationStage
lemma FramedSurface.propagationPiece (t : FramedSurface)
    (b : Disjoint t.image B) : PropagationPiece t.attachingBoundary t.image B := by
  let C (i : t.Outlet) := (t.outgoingBoundary i).support
  have f :∀ i, C i ⊆ t.image := fun i => (t.outgoingBoundary_subset_interior i).trans sdiff_subset
  have h : PropagationStage t C B :=
     ⟨b, fun _ => FramedCircle.propagationPiece _, fun i => inter_eq_self_of_subset_right (f _),
        fun _ _ _ => ((inter_subset_left).trans (f _)).trans subset_union_left⟩
  have w := h.propagationPiece
  rwa [supportWithOutlets, union_eq_self_of_subset_right (iUnion_subset f)] at w

end DifferentialTopology.Handles

end

end

end OAI
