import OAI.Geometry.ExoticSphere.InsetTube
import OAI.Geometry.Skein.AngularSectors

/-!
Lifting the tube charts to angular coordinates identifies the marked frames. Their determinant signs
fix the orientations used for including fillings.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section
open scoped ContDiff _root_.Manifold _root_.Topology Function RealInnerProductSpace
open Set Filter Function _root_.Topology TopologicalSpace _root_.Manifold
  Manifold.PartialDiffeomorph
open Skein Skein.SeparatingCut Skein.Isotopy
open ParallelCore Skein.Sector
open Skein.AnnularTrace
open ExoticSphere Manifold.Gluing Manifold.TorusGluing _root_.OAI.Geometry.ExoticSphere.Lattice Lattice.AttachingRegions
  Manifold.Surface
  CapGluing ExoticSphere
open Cap

open Skein.Isotopy.ParallelTori
open SlotChart.Framing
namespace InsetTube
open PolarTransition SlotChart

abbrev slotChart := chart 8

def toSlotCoordinates :
    Manifold.SmoothPartialEquiv NormalPlane NormalPlane NormalPlane NormalPlane :=
  (affineDiffeomorph (radialMidpoint upperDepth) scaleSpin).toPartialDiffeomorph.trans
    PolarTransition.transition.symm

lemma domain (v : NormalPlane) (h : v ∈ closedDisk 2) : v ∈ toSlotCoordinates.source :=
  ⟨trivial, upperDepth_in_transition (((1, 1) : Torus), v) ⟨trivial, h⟩⟩

lemma markRegion (v : NormalPlane) (h : v ∈ toSlotCoordinates.source) :
    InOverlap (toSlotCoordinates v) :=
  (within (toSlotCoordinates v) (PolarTransition.transition.mem_source (show rescaleNormal v ∈
          PolarTransition.transition.target from h.2))).2

lemma arcExtent (z : Torus) (v : NormalPlane) (h : v ∈ toSlotCoordinates.source) :
    markedTube.chart (z, v) = slotChart (enter.act z, toSlotCoordinates v) := by
  have i : rescaleNormal v ∈ PolarTransition.transition.target := h.2
  have l := within _ (PolarTransition.transition.mem_source i)
  change CapChart.chart (z, rescaleNormal v) = _
  exact (congrArg (fun w : NormalPlane => CapChart.chart (z, w))
      ((PolarTransition.transition.apply_symm_apply i).symm.trans l.1)).trans (l.2.2.2 z).2.symm

lemma aperture_in (v : NormalPlane) (h : v ∈ toSlotCoordinates.source) (z : Torus) :
    (enter.act z, toSlotCoordinates v) ∈ slotChart.source :=
  ⟨trivial, closedRect_subset_grid (openRect_subset (markRegion v h).1)⟩

lemma detWide (v : NormalPlane) (h : v ∈ toSlotCoordinates.source) :
    (toSlotCoordinates.tangent v).det < 0 := by
  have i : rescaleNormal v ∈ PolarTransition.transition.target := h.2
  have a := PolarTransition.transition.mem_source i; let q : NormalPlane := toSlotCoordinates v
  have m (x) (h : x ∈ PolarTransition.transition.source) :
      PolarTransition.transition.tangent x = fderiv ℝ PolarTransition.normalMap x := by
    rw [tangent, mfderiv_eq_fderiv]; apply EventuallyEq.fderiv_eq; filter_upwards [PolarTransition.transition.open_source.mem_nhds h] with y h using (within _ h).1
  rw [toSlotCoordinates, Manifold.tangent_det_trans _ _ h]
  change (PolarTransition.transition.symm.tangent (rescaleNormal v)).det *
    (mfderiv _ _ rescaleNormal v).det < 0
  have l : PolarTransition.transition q = rescaleNormal v :=
    PolarTransition.transition.apply_symm_apply i
  rw [mfderiv_eq_fderiv (f := rescaleNormal), normal_rescale, ← l, Manifold.tangent_det_symm _ (show q ∈ PolarTransition.transition.source from a), m q a]; exact mul_neg_of_neg_of_pos (inv_lt_zero.mpr (det_transition_neg _)) det_scaleSpin_pos

end InsetTube
namespace SlotChart

abbrev atTrack (k : Index) (b : End) := track (legTube k b)

lemma closedRect_subset_source (k : Index) : univ ×ˢ closedRect ⊆ (chart k).source :=
  prod_mono subset_rfl closedRect_subset_grid

variable {H : BallOperations} (o : Manifold.ChartOrientation AmbientSpace CappedManifold)
  (d : Reparametrization.PreservesIdentity H)

def closedRegion (k : Index) : Set CappedManifold := chart k '' (univ ×ˢ closedRect)

def openRegion (k : Index) : Set CappedManifold := chart k '' (univ ×ˢ openRect)

theorem compact (k : Index) : IsCompact (closedRegion k) :=
  (isCompact_univ.prod isCompact_rect).image_of_continuousOn
       ((chart k).continuousOn.mono (closedRect_subset_source k))

def emptyPiece (k : Index) : Region (WesternCollar.cut o d) :=
  Region.withEmptyBoundary (S := WesternCollar.cut o d) (closedRegion k) (openRegion k)
    (compact k).isClosed
  ((chart k).isOpen_image (isOpen_univ.prod isOpen_rect) (fun _ h => closedRect_subset_source k
        ⟨h.1, openRect_subset h.2⟩))
  (Set.image_mono (prod_mono subset_rfl openRect_subset))

lemma emptyPiece_nil (k : Index) : (emptyPiece o d k).TrivialBoundary := Region.TrivialBoundary.idle

lemma free_subset_gap (k : Index) :
    (emptyPiece o d k).freeRegion ⊆ (WesternCollar.cut o d).gap InsetTube.band.lo
      InsetTube.band.hi := by
  rintro _ ⟨p, ⟨_, v⟩, rfl⟩; change WesternCollar.height _ ∈ Ioo 0 _; erw [height_chart k p (closedRect_subset_source k ⟨trivial, openRect_subset v⟩)]; exact v.1

lemma carrier_subset_slab (k : Index) :
    (emptyPiece o d k).carrier ⊆ (WesternCollar.cut o d).slab InsetTube.band.lo
      InsetTube.band.hi := by
  rintro _ ⟨p, ⟨_, v⟩, rfl⟩; change WesternCollar.height _ ∈ Icc 0 _; erw [height_chart k p (closedRect_subset_source k ⟨trivial, v⟩)]; exact v.1

lemma legRegion (k : Index) (w : End) :
    Tube.region (W := WesternCollar.cut o d) (legTube k w) ⊆ (emptyPiece o d k).freeRegion := by
  rintro _ ⟨p, ⟨_, t⟩, rfl⟩; refine ⟨leg k w p, ⟨trivial, ?_⟩, rfl⟩
  exact nearLeg_mem_openRect w p.2 (le_trans (mem_closedBall_zero_iff.mp t) Tube.radius_lt_one.le)

lemma knotRegion :
    Tube.region (W := WesternCollar.cut o d) InsetTube.markedTube ⊆
      (emptyPiece o d 8).freeRegion := by
  rintro _ ⟨⟨p, k⟩, ⟨-, t⟩, rfl⟩; let h := InsetTube.domain k ((Metric.closedBall_subset_closedBall (le_of_lt Tube.radius_lt_one)) t)
  exact ⟨(_, InsetTube.toSlotCoordinates k), ⟨trivial, (InsetTube.markRegion _ h).1⟩,
      (InsetTube.arcExtent p _ h).symm⟩

end SlotChart
open SlotChart

open Skein.Sector.Region

private lemma WesternCollar.openRect_subset_source (k : Index) :
    univ×ˢopenRect ⊆ (chart k).source :=
  (prod_mono subset_rfl openRect_subset).trans (closedRect_subset_source k)

lemma WesternCollar.legFrame_mem_openRect (b : End) (i) : nearLeg b (parallelPoint i) ∈ openRect :=
  nearLeg_mem_openRect _ _ (le_of_lt (mem_ball_zero_iff.mp (parallelPoint i).prop))

def WesternCollar.legFrame (k : Index) (b : End) (i : Bool) : FramedSlice (chart k) where
  center := nearLeg b (parallelPoint i)
  frame := (atTrack k b i).frame.trans (shrink b)
  mem_source := fun _ => WesternCollar.openRect_subset_source k ⟨trivial, WesternCollar.legFrame_mem_openRect b i⟩

lemma WesternCollar.sheet_legFrame (k w i) :
    (WesternCollar.legFrame k w i).sheet = (track (legTube k w) i).sheet := by
  symm
  refine sameSheet (torusDiffeomorph (endAction k w))
    ((torusDiffeomorph (endAction k w)).toEquiv.surjective) (nearLeg w) rfl
    ((near_smooth w).contDiffAt) ?_ (fun _ => rfl) ?_
  · intro z; filter_upwards [(legTube k w).chart.open_source.mem_nhds ((atTrack k w i).mem_source z)] with p q using (chart k).symm_apply_apply q.2
  have v : fderiv ℝ (nearLeg w) (track (legTube k w) i).center = (shrink w).toContinuousLinearMap :=
    ((shrink w).hasFDerivAt.const_add _).fderiv
  rw [v]; rfl

lemma WesternCollar.det_legFrame (k w i) :
    (WesternCollar.legFrame k w i).frame.toContinuousLinearMap.det =
      ε w/64*(atTrack k w i).frame.toContinuousLinearMap.det :=
  Eq.trans (LinearMap.det_comp (shrink w).toLinearEquiv.toLinearMap
      ((atTrack k w i).frame.toLinearEquiv.toLinearMap)) (congrArg (fun t : ℝ => t*_)
      (det_shrink w))

open OAI.Geometry.ExoticSphere.InsetTube (slotChart markedTube toSlotCoordinates aperture_in)

private lemma WesternCollar.mark_mem_source (i : Bool) :
    (parallelPoint i).val ∈ toSlotCoordinates.source :=
  InsetTube.domain _ (Metric.ball_subset_closedBall (parallelPoint i).prop)

lemma WesternCollar.markedFrame_mem_openRect (i) :
    InsetTube.toSlotCoordinates (parallelPoint i).val ∈ openRect :=
  (InsetTube.markRegion _ (WesternCollar.mark_mem_source i)).1

def WesternCollar.markedFrame (i : Bool) : FramedSlice slotChart :=
  ⟨_, (track InsetTube.markedTube i).frame.trans (toSlotCoordinates.tangentIso
        (WesternCollar.mark_mem_source i)), fun _ => WesternCollar.openRect_subset_source 8
      ⟨trivial, WesternCollar.markedFrame_mem_openRect i⟩⟩

lemma WesternCollar.sheet_markedFrame (i : Bool) :
    (WesternCollar.markedFrame i).sheet = (track InsetTube.markedTube i).sheet := by
  symm
  refine sameSheet InsetTube.PolarTransition.enter.act
    InsetTube.PolarTransition.enter.diffeomorph.surjective (u := toSlotCoordinates) rfl
    (contMDiffAt_iff_contDiffAt.mp (toSlotCoordinates.contMDiffAt (WesternCollar.mark_mem_source i)))
    ?_ (fun z => InsetTube.arcExtent _ _ (WesternCollar.mark_mem_source i)) ?_
  · intro z
    filter_upwards [ (continuousAt_snd (p := (z, (parallelPoint i).val))).eventually
        (toSlotCoordinates.open_source.mem_nhds (WesternCollar.mark_mem_source i))] with p h
    rcases p with ⟨v, x⟩; rw [InsetTube.arcExtent v x h, slotChart.symm_apply_apply (aperture_in _ h _)]
  rw [← mfderiv_eq_fderiv]; rfl

lemma WesternCollar.det_markedFrame (i) :
    (WesternCollar.markedFrame i).frame.toContinuousLinearMap.det =
      (toSlotCoordinates.tangent (parallelPoint i)).det *
      (track InsetTube.markedTube i).frame.toContinuousLinearMap.det :=
  LinearMap.det_comp ..

abbrev WesternCollar.includeFilling {W : Ambient} {A B : Region W} (h : A.TrivialBoundary)
    (u : B.TrivialBoundary) (p : A.carrier ⊆ B.freeRegion) :
    Filling.SkeinModule A →ₗ[ℂ] Filling.SkeinModule B :=
      (Region.gluing_with_complement h u p).sewUnphased.flip (TrivialBoundary.empty
        (P := B.complement A) .idle).underlying.cls

variable {H : BallOperations} (o : Manifold.ChartOrientation AmbientSpace CappedManifold)
  (d : Reparametrization.PreservesIdentity H)

lemma WesternCollar.legFrame_det_pos (i : Bool) :
    0 < (WesternCollar.legFrame 8 .target i).frame.toContinuousLinearMap.det *
      (WesternCollar.markedFrame i).frame.toContinuousLinearMap.det := by
  rw [WesternCollar.det_legFrame, show ε .target = -1 from rfl, WesternCollar.det_markedFrame]; unfold atTrack
  have m := InsetTube.detWide _ (WesternCollar.mark_mem_source i)
  cases i
  · exact mul_pos (mul_pos_of_neg_of_neg (by norm_num) (detTrack_neg _))
      (mul_pos_of_neg_of_neg m (detTrack_neg _))
  rw [detTrack_pos, detTrack_pos, mul_one, mul_one]; exact mul_pos_of_neg_of_neg (by norm_num) m

end

end OAI.Geometry.ExoticSphere
