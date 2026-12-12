import OAI.Geometry.Skein.FramedTube.CoreReflection
import OAI.Geometry.Skein.FramedTube.FiberIsotopy

/-!
A supported isotopy identifies the marked tube chart with the target chart after reversal of the
core circle.
-/

namespace OAI.Geometry.ExoticSphere

open scoped ContDiff _root_.Manifold _root_.Topology Function Cap
open Set Function Filter _root_.Topology _root_.Manifold Manifold.PartialDiffeomorph
open Skein Skein.SeparatingCut OAI.Algebra.BigradedComplex
open Skein.AnnularTrace
open ParallelCore Skein.Sector Skein.Sector.Region Skein.Retiming
open WesternCollar SlotChart SlotChart.End
noncomputable section

namespace ApertureAlgebra.MarkedTube
open Manifold.SolidTorus Skein.Sector.Meridian Skein.Sector.Meridian.Arc
open scoped Skein.Sector.Meridian Skein.Sector.Meridian.Arc
open Skein.ProductCharts (prod)

variable {H : BallOperations} (u : Reparametrization.PreservesIdentity H)

local notation "F" => SlotFraming.Shear.tube 8 target
local notation "σ" => SlotChart.chart 8

local notation "so" => SlotFraming.PieceInclusion.cut u
local notation "W0" => emptyPiece Orientation.induced u 8
local notation "wide" => InsetTube.toSlotCoordinates
private abbrev targetDiskChart :
    Manifold.SmoothPartialEquiv (Euclidean 2) (Euclidean 2) (Euclidean 2) (Euclidean 2) :=
  (affineDiffeomorph (endCenter target) (shrink target)).toPartialDiffeomorph

lemma det_mul_pos (v : Euclidean 2) (e : v ∈ InsetTube.toSlotCoordinates.source) :
    0 < (InsetTube.toSlotCoordinates.tangent v).det * (targetDiskChart.tangent v).det := by
  have d : targetDiskChart.tangent v = (shrink target).toContinuousLinearMap :=
    (mfderiv_eq_fderiv ..).trans (((shrink target).hasFDerivAt.const_add (endCenter target)).fderiv)
  rw [d, det_shrink]; exact mul_pos_of_neg_of_neg (InsetTube.detWide v e) (by change (-1 : ℝ)/64 < 0; norm_num)

private lemma exists_coreReversal :
    ∃ m : PositiveDiffeomorph (SlotFraming.PieceInclusion.cut u), m.IsotopicIn (W0).freeRegion ∧
      FramedTube.ReflectsNearCore InsetTube.markedTube F m := by
  have s : FramedTube.FiberContraction.cylinder openRect ⊆ (σ).source :=
    fun z a => closedRect_subset_source 8 ⟨trivial, openRect_subset a.2⟩
  have h (x : Euclidean 2) (e : x ∈ disk 2) := InsetTube.domain _ (Metric.ball_subset_closedBall e)
  obtain ⟨m, p, w⟩ :=
    FramedTube.FiberIsotopy.exists_on_closedDisk (S := so) (σ) isOpen_rect convex_openRect s
      (wide) targetDiskChart (u := by exact zero_lt_one)
    (h := det_mul_pos 0 (h _ (by simp [disk])))
    (fun _ x => h _ x) (fun _ x => (InsetTube.markRegion _ (h _ x)).1)
    (fun _ _ => trivial) (fun _ x => nearLeg_mem_openRect target _ (mem_ball_zero_iff.mp x).le) Tube.radius Tube.radius_lt_one
  refine ⟨m, p, ?_⟩; intro z e
  let f (z : torusProduct) : TorusTube :=
    (InsetTube.PolarTransition.enter.act (tubeAssoc z).1, z.2.2)
  have c : ContinuousAt f z := by
    apply Continuous.continuousAt; apply Continuous.prodMk ((InsetTube.PolarTransition.enter.diffeomorph.continuous).comp (show Continuous (fun x : torusProduct => (x.1, x.2.1)) by fun_prop)); fun_prop
  have y : z.2.2 ∈ Metric.ball (0 : Euclidean 2) 1 :=
    Metric.closedBall_subset_ball Tube.radius_lt_one e
  filter_upwards [c.eventually (w (f z) ⟨trivial, e⟩),
    (show Continuous (fun x : torusProduct => x.2.2) by fun_prop).continuousAt.eventually (Metric.isOpen_ball.mem_nhds y)] with z i j
  rcases z with ⟨t, x, d⟩
  change m.f (InsetTube.markedTube.chart ((t, x), d)) = (SlotFraming.Shear.tube 8 target).chart
    ((t, x⁻¹), d)
  rw [InsetTube.arcExtent _ d (h _ j), legTube_chart, SlotFraming.Shear.markedCorridor_target
      (t, x)]
  exact i

def coreReversal : PositiveDiffeomorph (SlotFraming.PieceInclusion.cut u) :=
  (exists_coreReversal u).choose

end ApertureAlgebra.MarkedTube

end

end OAI.Geometry.ExoticSphere
