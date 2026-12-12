import OAI.Geometry.ExoticSphere.BallOperations.Placements
import OAI.Geometry.Skein.TangleMovie.BallEvaluation
import OAI.Geometry.Skein.TangleMovie.LocalEvaluation

/-!
A change of basis identifies the movie and signed evaluations of a ball diagram with any finite
number of inputs.
-/

namespace OAI.Geometry.ExoticSphere

open Skein Skein.Khovanov ApertureAlgebra
open Skein.BallOperations
open Skein.TangleMovie.NormalizedEvaluation
open scoped Cap

namespace BallOperations.BasisChange
noncomputable section

theorem input_eq_inverse (K : FramedLink) (j : Bidegree) :
    (transfer SignedMovie.standardLabels).pieceEquiv K j =
      (Transport.gradedEquiv SignedMovie.standardLabels K j).symm := by
  ext x
  change (normalizePiece _ (SignedMovie.standardLabels.presentation K).realization.word j).symm
    (SignedMovie.standardLabels.pieceEquiv K j x) = _
  rw [Transport.gradedEquiv_symm_apply]
  rfl

theorem ballOperation_eq {n : ℕ} {l : Fin n → FramedLink} {K : FramedLink}
    (d : BallDiagram l K) (j : Fin n → Bidegree) (x : ∀ i, MarkedPair.linkTheory.labelGroup (l i)
        (j i)) :
    (ballData SignedMovie.standardLabels).enclose d j x =
      (Transport.operations SignedMovie.standardLabels).enclose d j x := by
  apply ((transfer SignedMovie.standardLabels).pieceEquiv K _).injective
  refine (TangleMovie.LabelTransfer.pieceEquiv_enclose (transfer SignedMovie.standardLabels) d j
      x).trans ?_
  simp only [input_eq_inverse, Transport.enclose_apply]
  exact ((Transport.gradedEquiv SignedMovie.standardLabels K
        (Khovanov.DiagramChoice.ordinaryGrade d j)).symm_apply_apply _).symm

end
end BallOperations.BasisChange

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open Skein Skein.Khovanov
open ApertureAlgebra
open Skein.BallOperations
open scoped Cap

namespace BallOperations.Comparison
noncomputable section

theorem ballOperation_eq {n : ℕ} {l : Fin n → FramedLink} {K : FramedLink} (d : BallDiagram l K)
    (j : Fin n → Bidegree) (x : ∀ i, MarkedPair.linkTheory.labelGroup (l i) (j i)) :
    (DiagramOperations.reconstruct TangleMovie.ballInputs).enclose d j x =
      (DiagramOperations.reconstruct SignedOperations.movieData).enclose d j x := by
  change TangleMovie.ballData.enclose d j x = SignedOperations.operations.enclose d j x
  erw [TangleMovie.enclose_eq, SignedOperations.operations_eq_model]
  exact BasisChange.ballOperation_eq d j x

end
end BallOperations.Comparison

end OAI.Geometry.ExoticSphere
