import OAI.Geometry.ExoticSphere.ApertureAlgebra.MarkedTube
import OAI.Geometry.ExoticSphere.SlotComparison
import OAI.Geometry.ExoticSphere.WesternInset
import OAI.Geometry.ExoticSphere.WesternMarkedTube
import OAI.Geometry.Skein.EvaluationRelations

/-!
Extension to the surrounding slab identifies the empty and paired fillings of the marked aperture
with the corresponding cylinder classes.
-/

namespace OAI.Geometry.ExoticSphere

open scoped ContDiff _root_.Manifold _root_.Topology Function Cap
open Skein Skein.SeparatingCut OAI.CategoryTheory.BigradedDG OAI.Algebra.BigradedComplex

noncomputable section
namespace ApertureAlgebra

open Skein.AnnularTrace

abbrev DiagramOperations := Khovanov.DiagramChoice.BallOperations Khovanov.Diagram.chooseDiagram

abbrev ballOperations (G : DiagramOperations) :=
  Khovanov.DiagramChoice.labels Khovanov.Diagram.chooseDiagram G

abbrev preservesIdentity (G : DiagramOperations) :=
  Khovanov.DiagramChoice.preservesIdentity Khovanov.Diagram.chooseDiagram G

abbrev ambient (G : DiagramOperations) := WesternCollar.Skein.cut Khovanov.Diagram.chooseDiagram G

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192

open WesternCollar
open SlotChart (End)

abbrev vacuum (G : DiagramOperations) := Diagram.vacuum (ambient G).orientation (ambient G).ballData

end ApertureAlgebra

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped ContDiff _root_.Manifold _root_.Topology Function Cap
open Skein Skein.SeparatingCut OAI.CategoryTheory.BigradedDG OAI.Algebra.BigradedComplex
open Skein.AnnularTrace
open WesternCollar
open SlotChart
open SlotChart.End
open Skein.Sector
open Skein.Sector.Meridian

noncomputable section

namespace ApertureAlgebra.MarkedTube

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192

variable {H : BallOperations} {u : Reparametrization.PreservesIdentity H}

abbrev region := Tube.zone (W := SlotFraming.PieceInclusion.cut u) InsetTube.markedTube

abbrev pairClass : Region.PhasedModule (region (u := u)) :=
  ((PhasedBoundaryLink.cores Tube.outerRadius_lt_radius).closure
      (S := SlotFraming.PieceInclusion.cut u) InsetTube.markedTube Tube.radius_lt_one).cls

abbrev inclusion (u : Reparametrization.PreservesIdentity H) :
    SlotFraming.PieceInclusion.Inclusion (region (u := u)) (emptyPiece Orientation.induced u 8) :=
  .of_interior Region.TrivialBoundary.idle (emptyPiece_nil Orientation.induced u 8)
    (knotRegion Orientation.induced u)

end ApertureAlgebra.MarkedTube

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped ContDiff _root_.Manifold _root_.Topology Function Cap
open OAI.Algebra.BigradedComplex Skein OAI.CategoryTheory.BigradedDG Skein.SeparatingCut
open Skein.AnnularTrace
open WesternCollar
open SlotChart (End)
open SlotChart.End
open ParallelCore Skein.Sector
open Skein.EulerShift
open Skein.Retiming
open Function Set
noncomputable section
namespace ApertureAlgebra

variable (G : DiagramOperations)

local notation "u" => preservesIdentity G
local notation "J" => InsetTube.band
open WesternCollar.Orientation (induced)

abbrev markedRegion := SlotChart.emptyPiece Orientation.induced (preservesIdentity G) 8

abbrev MarkedFilling := Region.PhasedFilling (markedRegion G)

abbrev MarkedModule := Region.PhasedModule (markedRegion G)

namespace MarkedSlab
local notation "Y₄" => SlotFraming.PieceInclusion.cut (preservesIdentity G)
local notation "X" => markedRegion G
local notation "B" => SlotFraming.PieceInclusion.outerBand (preservesIdentity G)
local notation "win" => SlotFraming.PieceInclusion.slotInclusion (preservesIdentity G) 8
abbrev gradingRule : GradingRule Y₄ :=
  eulerGrading (Khovanov.DiagramChoice.euler Khovanov.Diagram.chooseDiagram G)

def empty : MarkedFilling G := Region.TrivialBoundary.empty ((win).source_empty)

def paired : MarkedFilling G :=
    (MarkedTube.inclusion (u)).extendFilling
      ((Meridian.PhasedBoundaryLink.cores Tube.outerRadius_lt_radius).closure
        (S := Y₄) InsetTube.markedTube Tube.radius_lt_one)

variable {G}

abbrev SlabFilling (G : DiagramOperations) :=
  PhasedFilling ((J).α (SlotFraming.PieceInclusion.cut (preservesIdentity G)))
    ((J).β (SlotFraming.PieceInclusion.cut (preservesIdentity G)))

def extend (F : MarkedFilling G) : SlabFilling G := (B).phasedRepresentative ((win).extendFilling F)

open Skein.Sector.Meridian.Transport
open Skein.Sector.Meridian.Transport.Bidegree

open Skein.Sector.Region

lemma extend_cls (F : MarkedFilling G) :
    SlotFraming.PieceInclusion.intoBand (X) (win) F.cls = (extend F).cls :=
  Extension.toSlab_cls (T := B) (win).gluing TrivialBoundary.idle F

variable (G)

lemma include_empty_cls :
    ((win).extendFilling (empty G)).cls = (Region.TrivialBoundary.empty (win).target_empty).cls :=
 Extension.glue_empty_cls (win).gluing .idle (win).source_empty (win).target_empty

lemma extend_empty_cls : (extend (empty G)).cls = ((J).betweenVacuum Y₄).cls := by
  rw [← extend_cls, SlotFraming.PieceInclusion.intoBand, LinearMap.comp_apply, SlotFraming.PieceInclusion.Inclusion.includePhased_class, include_empty_cls, Slab.enter_cls]; rfl

lemma paired_cls : (paired G).cls = (MarkedTube.inclusion u).includePhased MarkedTube.pairClass :=
  (SlotFraming.PieceInclusion.Inclusion.includePhased_class _ _).symm

lemma extend_paired_cls :
    (extend (paired G)).cls = (SlotFraming.MarkedTube.markedCylinder u).cls := by
  rw [← extend_cls, paired_cls, SlotFraming.PieceInclusion.intoBand, LinearMap.comp_apply,
      SlotFraming.PieceInclusion.Inclusion.includePhased_comp]
  exact Meridian.PhasedBoundaryLink.insert_corePair (S := Y₄) InsetTube.markedTube
    Tube.radius_lt_one Tube.outerRadius_lt_radius (SlotFraming.MarkedTube.torusMark u)
    InsetTube.band (SlotFraming.MarkedTube.region_subset_band (u))
    (InsetTube.betweenCuts_marked Orientation.induced u)

/- On the height side no cohomological choice. -/

end MarkedSlab
end ApertureAlgebra

end

end OAI.Geometry.ExoticSphere
