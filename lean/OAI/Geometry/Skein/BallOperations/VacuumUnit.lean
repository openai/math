import OAI.Geometry.Skein.BallOperations.BinaryDrawings
import OAI.Geometry.Skein.Khovanov.TwoCircles

/-!
The empty drawing represents the calibrated unit in the empty-link label space.
-/

namespace OAI.Geometry.Skein.BallOperations

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein DiskReading
open EulerShift

noncomputable section

open Axioms
open _root_.OAI.Geometry.Skein.FramedLink (empty)
open BinaryDrawing (inputLabels)
open Khovanov

abbrev gradedSpaces (F : DiagramChoice) : GradedSpaces :=
  fun L i => ModuleCat.of ℂ (F.labelGroup L i)

abbrev unitLabel (F : DiagramChoice) : (gradedSpaces F).Total empty :=
  (gradedSpaces F).includeComponent empty 0 (EmptyLink.unitClass _)

end

end OAI.Geometry.Skein.BallOperations
