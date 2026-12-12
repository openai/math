import OAI.Geometry.ExoticSphere.BallOperations.Placements
import OAI.Geometry.Skein.TorusPairClass

/-!
A radial disk compression identifies the parallel tori of the cap tube with the marked skein class.
The two closed cylinder classes are the vacuum and the marked class.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
open scoped ContDiff _root_.Manifold _root_.Topology Cap
open Skein Skein.SeparatingCut Skein.Filling Skein.Sector Cap
open WesternCollar
open Set MarkedPair

namespace MarkedCylinder

abbrev ambient := MarkedPair.cut Khovanov.SignedOperations.operations

end MarkedCylinder

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
open scoped ContDiff _root_.Manifold _root_.Topology Function Cap
open Set Function Filter _root_.Topology Manifold.PartialDiffeomorph Skein Skein.SeparatingCut
open Cap ParallelCore Skein.Sector Skein.Isotopy Skein.Isotopy.ParallelTori Skein.TorusPairClass
open MarkedCylinder MarkedPair

namespace MarkedCylinder

/-- Smooth radial compression into the canonical disk of the polygon chart. -/
def diskCompression :
    Manifold.SmoothPartialEquiv (Euclidean 2) (Euclidean 2) (Euclidean 2) (Euclidean 2) :=
  let u : Manifold.SmoothPartialEquiv ℂ ℂ ℂ ℂ := {
    __ := OpenPartialHomeomorph.univUnitBall
    contMDiffOn_toFun := OpenPartialHomeomorph.contDiff_univUnitBall.contMDiff.contMDiffOn
    contMDiffOn_invFun := OpenPartialHomeomorph.contDiffOn_univUnitBall_symm.contMDiffOn }
  (ofLinearEquiv toPlane).trans (u.trans (ofLinearEquiv toPlane.symm))

theorem diskCompression_mem_disk (x : Euclidean 2) : diskCompression x ∈ CapChart.normalDisc := by
  change toPlane (toPlane.symm (OpenPartialHomeomorph.univUnitBall _)) ∈
    Manifold.Surface.closedUnitDisk
  rw [toPlane.apply_symm_apply]
  exact Metric.ball_subset_closedBall (OpenPartialHomeomorph.univUnitBall.map_source (mem_univ _))

theorem chartChange_diskCompression :
    ChartChange Cap.tube.chart CapChart.chart diskCompression univ where
  subset_source := fun _ _ => ⟨trivial, trivial, trivial⟩
  source_defined := tube_total ▸ subset_univ _
  target_defined _ _ _ := CapChart.disc_subset_source ⟨trivial, diskCompression_mem_disk _⟩
  germ _ _ _ := Filter.Eventually.of_forall fun _ => (CapChart.chart_eq_tube ..).symm

private def constantTubePath {S : Ambient} (T : FramedTube S.X) : ParallelTori.TubePath T T where
  path _ := T
  eq₁ := rfl
  eq₂ := rfl
  sm t x h := (T.chart.contMDiffAt (T.source_contains ⟨trivial, h⟩)).comp (t, x) contMDiffAt_snd

theorem capClass_eq_marked :
    LasagnaModule.mk (Tube.Filling.closedPair (S := ambient) Cap.tube) = ClosedSkein.marked := by
  let T : FramedTube ambient.X := Cap.tube
  have same := ParallelTori.move_eq (b := Tube.Filling.closedPair_framed (S := ambient) T)
    (q := parallelTori_filling (S := ambient) T) (constantTubePath (S := ambient) T)
  have pair :=
    class_eq_of_chartChange WesternCollar.Orientation.induced
      (ballData Khovanov.SignedOperations.operations) (standardPair T)
    (oppositeSigns_standardPair _) chartChange_diskCompression (fun _ => mem_univ _) isPreconnected_univ pair
    (mul_neg_of_neg_of_pos literal_pair.minus literal_pair.plus)
    ((convex_closedBall 0 1).linear_preimage toPlane.toLinearMap)
    ((toPlane.continuous.tendsto 0) ((toPlane.map_zero).symm ▸ Metric.closedBall_mem_nhds (0 : ℂ) zero_lt_one))
    CapChart.disc_subset_source literal_pair.in_disk (fun _ => diskCompression_mem_disk _)
  exact same.trans ((class_standardPair WesternCollar.Orientation.induced
        (ballData Khovanov.SignedOperations.operations) T).symm.trans
    (pair.trans (cap_class_eq_tube Khovanov.SignedOperations.operations)))

end MarkedCylinder

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1650000
open OAI.Algebra.BigradedComplex Skein Skein.SeparatingCut OAI.CategoryTheory.BigradedDG
  Skein.RelativeFilling.Presentation
open scoped Cap
open WesternCollar

namespace MarkedCylinder

abbrev orientation := WesternCollar.Orientation.induced

abbrev ballData := MarkedPair.ballData Khovanov.SignedOperations.operations

abbrev preservesIdentity :=
  MarkedPair.linkTheory.preservesIdentity Khovanov.SignedOperations.operations

abbrev eulerShift : EulerShift.HasEulerShift ballData :=
  MarkedPair.linkTheory.euler Khovanov.SignedOperations.operations

abbrev grading := MarkedClass.grading MarkedCylinder.orientation preservesIdentity eulerShift

abbrev markedBand := MarkedTube.band

abbrev cylinder := MarkedClass.markedCylinder MarkedCylinder.orientation preservesIdentity

theorem closedClasses_eq_vacuum_marked :
    MarkedClass.emptyClass MarkedCylinder.orientation ballData = ClosedSkein.vacuum ∧
      MarkedClass.markedClass MarkedCylinder.orientation ballData = ClosedSkein.marked :=
  ⟨rfl, (CapTube.class_eq_markedClass MarkedCylinder.orientation preservesIdentity).symm.trans
      MarkedCylinder.capClass_eq_marked⟩

end MarkedCylinder

end

end OAI.Geometry.ExoticSphere
