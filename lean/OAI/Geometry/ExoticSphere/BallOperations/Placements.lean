import OAI.Geometry.ExoticSphere.ClosedSkein

/-!
The placements of the inputs of a ball operation are injective on their supports and have pairwise
disjoint images.
-/

namespace OAI.Geometry.ExoticSphere

open Skein Skein.Khovanov
open ApertureAlgebra

open scoped Cap

namespace BallOperations.Inputs

theorem disjoint_placements :
    DiskReading.EvaluationLaws (DiagramChoice.labels Diagram.chooseDiagram
        SignedOperations.operations) := by
  rw [SignedOperations.operations_eq_model]
  exact BallOperations.Transport.evaluationLaws SignedMovie.standardLabels

end BallOperations.Inputs

end OAI.Geometry.ExoticSphere
