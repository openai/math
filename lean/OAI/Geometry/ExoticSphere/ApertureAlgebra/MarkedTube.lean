import OAI.Geometry.Skein.ParallelCorePair
import OAI.Geometry.Skein.TorusPairIsotopy

/-!
A supported isotopy identifies the parallel cores in the target tube with those in the marked tube,
giving equal unphased skein classes.
-/

namespace OAI.Geometry.ExoticSphere

open scoped ContDiff _root_.Manifold _root_.Topology Function Cap
open Set Filter Function
open Skein Skein.SeparatingCut
open Skein.Isotopy.ParallelTori
open WesternCollar
open SlotChart
open SlotChart.End
open Skein.AnnularTrace
open Skein.Sector Skein.Sector.Region

noncomputable section

namespace ApertureAlgebra.MarkedTube

open Skein.ParallelCorePair

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private lemma filling_cls_eq_of_isotopy {W : Ambient} {A : Region W}
    {c : Manifold.SmoothPartialEquiv TubeModel AmbientSpace TorusTube W.X}
    (e : A.TrivialBoundary) (p q : FramedPair c) (hp : p.sheet.support ⊆ A.freeRegion)
      (hq : q.sheet.support ⊆ A.freeRegion)
    (h : ChartIsotopy.TorusPair.IsotopicIn A.freeRegion p.sheet q.sheet) :
    (filling p e hp).cls = (filling q e hq).cls := by
  obtain ⟨motion, stays, arrives⟩ := h
  let before := filling p e hp
  let after := filling q e hq
  have compared : before.push motion stays.within = after := Filling.ext rfl arrives
  exact (Filling.respects.move before motion stays).trans
    (congrArg (fun D : Region.Filling A => D.cls) compared)

private def targetPair : FramedPair InsetTube.slotChart where
  slice := legFrame 8 target
  centers_ne h := by
    apply parallelPoint_ne Bool.false_ne_true
    apply Subtype.ext
    change endCenter target + shrink target (parallelPoint false).val = endCenter target +
      shrink target (parallelPoint true).val at h
    exact (shrink target).injective (add_left_cancel h)

private def markedPair : FramedPair InsetTube.slotChart where
  slice := markedFrame
  centers_ne h := by
    apply parallelPoint_ne Bool.false_ne_true
    apply Subtype.ext
    change InsetTube.toSlotCoordinates (parallelPoint false).val = InsetTube.toSlotCoordinates
      (parallelPoint true).val at h
    exact InsetTube.toSlotCoordinates.injOn_source
      (InsetTube.domain _ (Metric.ball_subset_closedBall (parallelPoint false).prop))
      (InsetTube.domain _ (Metric.ball_subset_closedBall (parallelPoint true).prop)) h

private lemma targetPair_sheet (i : Bool) :
    (targetPair.slice i).sheet = (Framing.track (SlotFraming.Shear.tube 8 target) i).sheet :=
  (sheet_legFrame 8 target i).trans (SlotFraming.Shear.reparametrize_sheet (legTube 8 target)
      (SlotFraming.Shear.correction 8 target) i).symm

private lemma markedPair_sheet (i : Bool) :
    (markedPair.slice i).sheet = (Framing.track InsetTube.markedTube i).sheet :=
  sheet_markedFrame i

variable {H : BallOperations} (o : Manifold.ChartOrientation AmbientSpace CappedManifold)
variable (u : Reparametrization.PreservesIdentity H)

theorem target_isotopic_marked :
    ChartIsotopy.TorusPair.IsotopicIn (emptyPiece o u 8).freeRegion targetPair.sheet
      markedPair.sheet :=
  ChartIsotopy.TorusPair.isotopicIn_of_det_sign
    (S := WesternCollar.cut o u) (c := InsetTube.slotChart) convex_openRect isOpen_rect
    ((prod_mono subset_rfl openRect_subset).trans (closedRect_subset_source 8))
    subset_rfl (emptyPiece o u 8).freeRegion_open
    targetPair markedPair (fun i => legFrame_mem_openRect target i) markedFrame_mem_openRect
      legFrame_det_pos

theorem target_cls_eq_marked :
    WesternCollar.includeFilling (W := WesternCollar.cut o u) TrivialBoundary.idle
      (emptyPiece_nil o u 8) (SlotFraming.Shear.region_subset_slot o u 8 target)
      (Tube.cylinder (W := WesternCollar.cut o u) (SlotFraming.Shear.tube 8 target)
          Tube.marked).cls =
    WesternCollar.includeFilling (W := WesternCollar.cut o u) TrivialBoundary.idle
      (emptyPiece_nil o u 8) (knotRegion o u)
      (Tube.cylinder (W := WesternCollar.cut o u) InsetTube.markedTube Tube.marked).cls := by
  have left := include_marked_eq (W := WesternCollar.cut o u) (A := emptyPiece o u 8)
    (emptyPiece_nil o u 8) (SlotFraming.Shear.tube 8 target) (SlotFraming.Shear.region_subset_slot o u 8 target) targetPair targetPair_sheet
  have right := include_marked_eq (W := WesternCollar.cut o u) (A := emptyPiece o u 8)
    (emptyPiece_nil o u 8) InsetTube.markedTube (knotRegion o u) markedPair markedPair_sheet
  have stable := filling_cls_eq_of_isotopy (W := WesternCollar.cut o u) (A := emptyPiece o u 8)
    (emptyPiece_nil o u 8) targetPair markedPair (fun x hx => SlotFraming.Shear.region_subset_slot o u 8 target
      ((Tube.zone (W := WesternCollar.cut o u) (SlotFraming.Shear.tube 8 target)).freeRegion_subset
        (combined_support_subset (W := WesternCollar.cut o u) (SlotFraming.Shear.tube 8 target) targetPair targetPair_sheet hx)))
    (fun x hx => knotRegion o u
      ((Tube.zone (W := WesternCollar.cut o u) InsetTube.markedTube).freeRegion_subset
        (combined_support_subset (W := WesternCollar.cut o u) InsetTube.markedTube markedPair markedPair_sheet hx)))
    (target_isotopic_marked o u)
  exact left.trans (stable.trans right.symm)

end ApertureAlgebra.MarkedTube

end

end OAI.Geometry.ExoticSphere
