import OAI.Geometry.ExoticSphere.BallOperations.Placements
import OAI.Geometry.Skein.BallEvaluation

/-!
Evaluation identifies the space of decorated surfaces in the ball with the graded states of its
boundary link.
-/

namespace OAI.Geometry.Skein.TangleCategory

noncomputable section

open Manifold.Gluing Manifold.Cutting Set Filter Function
open scoped _root_.Manifold _root_.Topology
open Skein

theorem evalInput : DiskReading.EvaluationLaws Khovanov.SignedOperations.ballOperations :=
  ExoticSphere.BallOperations.Inputs.disjoint_placements

end

end OAI.Geometry.Skein.TangleCategory

namespace OAI.Geometry.Skein.SignedDisk

noncomputable section

def ballEvaluation : TangleCategory.BallEvaluation Khovanov.SignedOperations.ballOperations :=
  BallEvaluation.evaluation TangleCategory.evalInput

end

end OAI.Geometry.Skein.SignedDisk
