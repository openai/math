import OAI.Geometry.ExoticSphere.ClosedSkein
import OAI.Geometry.Skein.SectorLift

/-!
The turnback filling on the complementary sector lifts and closes to twice the vacuum.
-/

/-! ## One less geometric hypothesis in the mixed test -/

namespace OAI.Geometry.ExoticSphere

open Function Set Filter
open scoped ContDiff _root_.Topology Function _root_.Manifold Cap DirectSum
noncomputable section
namespace SectorPhase
open Skein Skein.SeparatingCut ParallelCore Skein.Sector Skein.Sector.Region
  Skein.Sector.Region.Filling
open Skein.Sector.Meridian Skein.Sector.Meridian.Arc Skein.Sector.Meridian.Transport
open Cap CapEvaluation CapEvaluation.DegreeZero
open SectorClosure (emptyProfile pairedProfile semicircle)
open ApertureAlgebra Skein.AnnularTrace WesternCollar
open ClosedSkein ClosedSkein.Sectors

set_option maxHeartbeats 1600000
private theorem radius_pos : 0 < Tube.tubeRadius := by norm_num [Tube.tubeRadius]

theorem exists_lift (U : Arc) (D : PhasedBoundaryLink Tube.tubeRadius)
    (d : Region.Filling (U.phasedSector (S := region) InsetTube.markedTube Tube.tubeRadius_lt_one D
          D)) :
    ∃ f : SectorDrawing (S := region) InsetTube.markedTube D U, f.underlying = d :=
  SectorLift.exists_profileLift U _ SectorPhase.radius_pos Tube.tubeRadius_lt_one D d

def turnbackLift :
    SectorDrawing (S := region) InsetTube.markedTube pairedProfile semicircle.complement :=
  (exists_lift _ _ complementaryArc).choose

@[simp] theorem turnbackLift_filling : turnbackLift.underlying = complementaryArc :=
  (exists_lift _ _ complementaryArc).choose_spec

theorem turnback_closure_eval :
    let v :=
      composeSectors (S := region) InsetTube.markedTube pairedProfile turnbackLift.cls
        markedLift.cls
    totalDegree (S := region) (P := pairedProfile) InsetTube.markedTube turnbackLift markedLift =
      0 ∧
    v = (2 : ℂ) • emptyClass (S := region) InsetTube.markedTube ∧ capCoordinates v = (2, 0) ∧
    closeCap v = (2 : ℂ) • ClosedSkein.vacuum :=
  glue_lifted_coupon turnbackLift markedLift turnbackLift_filling markedLift_draw

end SectorPhase

end

end OAI.Geometry.ExoticSphere
