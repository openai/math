module

public import OAI.DifferentialTopology.Handles.WhitneyDisk.TriangularDerivative

/-! Extending coordinates to the interior of the bigon. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles.WhitneyDisk

namespace BoundaryCollar

variable {U : Set complexTwoSpace} {r δ : ℝ}
variable (a : BoundaryCollar U δ)
include a

lemma nullFrameLoop_after_rotation {G : ambientSelfMap}
    (b : DiffeoOn G (lowerNeighborhood U))
    (s : δ<1/4)
    (h : lowerPole ∈ lowerArc r δ)
    (p : 0<r)
    (g :∀ x, straightenedBoundary r x ∈ rotationChartDomain δ)
    (w :∀ x, straightenedBoundary r x ∈ lowerNeighborhood U) :
    ∃ f : ℝ → unitCircle, SupportedRotation δ f ∧ HasNullFrameLoop (G ∘ localizedRotation δ f ∘ straightenParabola ∘ scaledDiskChart r) := by

  let E := straightenParabola ∘ scaledDiskChart r
  let B:unitCircle→complexTwoSpace→L[ℝ]complexTwoSpace:=differential G ∘ straightenedBoundary r
  let C:unitCircle→complexTwoSpace→L[ℝ]complexTwoSpace:=differential E ∘ circleInPlane
  have EG (x) : LocalDiffeoAt E x := ((diffeoOn_scaledDiskChart p univ).localDiffeoAt _ trivial).join
    ((inverseGerms_straightenParabola _).localDiffeoAt)
  have d : ContinuousOn (differential G) (lowerNeighborhood U) := fun _ t => (b.smoothAt _ t).differential_smooth.continuousAt.continuousWithinAt
  have d1 : Continuous B := d.comp_continuous (continuous_straightenedBoundary _) w
  have d2 : Continuous C := (continuous_iff_continuousAt.mpr fun _ => (EG _).smoothAt.differential_smooth.continuousAt).comp continuous_circleInPlane
  have gC (x) : (C x).IsInvertible := (EG _).iso
  obtain ⟨V, o, v, i⟩ := extend_rotation_from_lowerArc p a.radius_pos s h
  obtain ⟨F, l, j, m⟩ := nullhomotopic_conjugated_rotation o v d1 d2
     (fun _ => (b.localDiffeoAt _ (w _)).iso) gC

  obtain ⟨f, h, k, n⟩ := i F l j.self_of_nhdsSet
  have r' := homotopicTo_normalRotation g (continuous_iff_continuousAt.mpr fun _ => (l _).continuousAt) h k n
  have q := a.rotation_homotopic_on_lowerNeighborhood h (continuous_straightenedBoundary _) g w
  have y := q.join (S := isomorphismLocus complexTwoSpace complexTwoSpace) d (fun _ t => (b.localDiffeoAt _ t).iso)

  have M := y.composeLinearMap (r'.composeLinearMap (HomotopicOn.refl d2.continuousOn (U := isomorphismLocus complexTwoSpace complexTwoSpace) fun x _ => gC x))
  refine ⟨f, h, (M.congrNear ?_ (fun _ _ => rfl)).null m⟩
  intro x _
  have t := (diffeoOn_localizedRotation h).smoothAt _ (g x)
  have : differential (G ∘ localizedRotation δ f ∘ E) (circleInPlane x) = _ := differential_comp
    ((EG (circleInPlane x)).smoothAt.thenComp t)
    (b.smoothAt _ (q.maps (mem_univ x)))
  rw [differential_comp (EG (circleInPlane x)).smoothAt t] at this
  exact this

end BoundaryCollar
variable {M N : Type} [TopologicalSpace M][SmoothRetract M][Finite N]
variable {A B D : Set M} {J : N → complexTwoSpace → M} {q : M → complexTwoSpace}
variable {U : Set complexTwoSpace}
open BoundaryCollar

omit [Finite N] in lemma exists_framedNeighborhood {δ}
   (v : SheetPair A B D q)
   (j : SheetNeighborhood A B D J U) (m :∀ i, DiffeoOn (J i) U)
   (a : BoundaryCollar U δ) (s : δ<1/4) :
     ∃ H : N → complexTwoSpace → M,∃ r, FramedNeighborhood A B D q H r (rotationDomain U δ) := by
  have z (i) : DiffeoOn (q ∘ J i ∘ restoreParabola) (lowerNeighborhood U) :=
     ((diffeoOn_restoreParabola (lowerNeighborhood U)).join (m i) (fun _ x => x.1)).join v.diffeoOn <|
     fun _ x => fun t => x.2 (((j.agreesNear i).self_of_nhdsSet _ x.1).1.mp t)
  obtain ⟨r, k, t, (w : 0<r)⟩ :=
    ((lowerPole_in a.radius_pos).and ((truncatedBigon_thin (a.isOpen_rotationDomain.mem_nhdsSet.mpr a.subset_rotationDomain)).and
       (eventually_gt_atTop _))).exists
  have h (x) := t (scaledDiskChart_side w <|circleInPlane_attachingCircle x)

  have g (x) : straightenedBoundary r x ∈ rotationChartDomain δ := (h x).2
  have y (x) : straightenedBoundary r x ∈ lowerNeighborhood U := by
    change restoreParabola (straightenedBoundary r x) ∈ (U \ _ : Set complexTwoSpace)
    rw [straightenedBoundary, restoreParabola_straightenParabola]
    exact ⟨(h x).1, (openBigon_avoids_sheets (scaledDiskChart_fst_mem _)).1⟩
  choose F b c using fun i => a.nullFrameLoop_after_rotation (z i) s k w g y

  exact ⟨_, r, v, w, t, a.isOpen_rotationDomain, (a.sheetNeighborhood_changeFraming j m F b).1, (a.sheetNeighborhood_changeFraming j m F b).2, c⟩

theorem WhitneyNeighborhood.exists_framed_neighborhood (v : SheetPair A B D q)
   (u : WhitneyNeighborhood A B D J) :∃ H : N → complexTwoSpace → M,∃ r U, FramedNeighborhood A B D q H r U := by
  obtain ⟨U, o, i, j, p⟩ := u.exists_open_sheetNeighborhood
  obtain ⟨δ, d, w, s⟩ := exists_neighborhood_avoiding_upperArc o i
  let a : BoundaryCollar U (δ/2) := ⟨half_pos d, by linarith, o, i, fun _ h => s _
     (closedBall_subset_closedBall (show δ/2 ≤ δ by linarith) h)⟩
  obtain ⟨_, _, b⟩ := exists_framedNeighborhood v j p a (by linarith)
  exact ⟨_, _, _, b⟩

end DifferentialTopology.Handles.WhitneyDisk

end

end

end OAI
