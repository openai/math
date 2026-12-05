module

public import OAI.GeometricTopology.CubicalShelling.Attachment
public import OAI.GeometricTopology.CubeModels

namespace OAI

@[expose] public section

/-! Small ordinary cubical shelling certificates for the slabs.
Left grouping (u,v),t; A-side at the bottom. -/

open Set Function Filter Topology TopologicalSpace Metric Module
set_option autoImplicit false
noncomputable section
namespace GeometricTopology.ModelTori

open CubicalShelling

abbrev planePair := Plane×Plane
abbrev planeTriple := planePair×Plane

def segmentEnds := negativeEnd ∪ positiveEnd
def openSegment := unitSegment \ segmentEnds
def square := unitSegment ×ⁿ unitSegment
def leftEdge := negativeEnd ×ⁿ unitSegment
def rightEdge := positiveEnd ×ⁿ unitSegment
def bottomEdge := unitSegment ×ⁿ negativeEnd
def topEdge := unitSegment ×ⁿ positiveEnd
def leftVertices := negativeEnd ×ⁿ segmentEnds
def rightVertices := positiveEnd ×ⁿ segmentEnds
def bottomVertices := segmentEnds ×ⁿ negativeEnd
def topVertices := segmentEnds ×ⁿ positiveEnd
def squareBoundary := leftEdge ∪ rightEdge ∪ bottomEdge ∪ topEdge

def seam := rightEdge ×ⁿ rightEdge \ ((rightEdge\rightVertices) ×ⁿ (rightEdge\rightVertices))

def puncturedTorus := squareBoundary ×ⁿ squareBoundary \ ((rightEdge\rightVertices) ×ⁿ (rightEdge\rightVertices))

def firstEndFace := puncturedTorus \ (squareBoundary ×ⁿ (leftEdge\leftVertices)) ∪ square ×ⁿ leftVertices
def secondEndFace := puncturedTorus \ ((leftEdge\leftVertices) ×ⁿ squareBoundary) ∪ leftVertices ×ⁿ square

def verticalEdge (east : Bool) := if east then rightEdge else leftEdge
def lowerVertex (east : Bool) := (if east then positiveEnd else negativeEnd) ×ⁿ negativeEnd
def upperVertex (east : Bool) := (if east then positiveEnd else negativeEnd) ×ⁿ positiveEnd
def edgeSlab (east : Bool) :=
    puncturedTorus ×ⁿ verticalEdge east ∪ square ×ⁿ leftEdge ×ⁿ lowerVertex east ∪ leftEdge ×ⁿ square ×ⁿ upperVertex east

def slabEnds (east : Bool) :=
    firstEndFace ×ⁿ lowerVertex east ∪ secondEndFace ×ⁿ upperVertex east ∪ seam ×ⁿ verticalEdge east

theorem eastSlabPair : BallPair 3 (edgeSlab true).s (slabEnds true).s := by
 let a := positiveEndpoint ⊠ᵒ segmentBall ⊠ᵒ (negativeEndpoint ⊠ᵒ segmentBall) ⊠ᵒ (positiveEndpoint ⊠ᵒ segmentBall)
 let a := a.add (positiveEndpoint ⊠ᵒ segmentBall ◁ᵒ (negativeFace ▷ᵒ positiveEndpoint) ▷ᵒ (positiveEndpoint ⊠ᵒ segmentBall)) (by decide +kernel) (by decide +kernel)
 let a := a.add (positiveEndpoint ⊠ᵒ segmentBall ◁ᵒ (negativeFace ▷ᵒ negativeEndpoint) ▷ᵒ (positiveEndpoint ⊠ᵒ segmentBall)) (by decide +kernel) (by decide +kernel)
 let a := a.add (positiveFace ▷ᵒ positiveEndpoint ▷ᵒ (negativeEndpoint ⊠ᵒ segmentBall) ▷ᵒ (positiveEndpoint ⊠ᵒ segmentBall)) (by decide +kernel) (by decide +kernel)
 let a := a.add (negativeEndpoint ◁ᵒ positiveFace ▷ᵒ (negativeEndpoint ⊠ᵒ segmentBall) ▷ᵒ (positiveEndpoint ⊠ᵒ segmentBall)) (by decide +kernel) (by decide +kernel)
 let a := a.add (negativeEndpoint ⊠ᵒ segmentBall ◁ᵒ (negativeFace ▷ᵒ positiveEndpoint) ▷ᵒ (positiveEndpoint ⊠ᵒ segmentBall)) (by decide +kernel) (by decide +kernel)
 let a := a.add (negativeEndpoint ⊠ᵒ segmentBall ◁ᵒ (positiveEndpoint ◁ᵒ positiveFace) ▷ᵒ (positiveEndpoint ⊠ᵒ segmentBall)) (by decide +kernel) (by decide +kernel)
 let a := a.add (negativeEndpoint ⊠ᵒ segmentBall ◁ᵒ ((segmentBall ◁ᵒ negativeFace).inv) ▷ᵒ (positiveEndpoint ⊠ᵒ positiveEndpoint)) (by decide +kernel) (by decide +kernel)
 let a := a.add (tripleProductFace (negativeEndpoint ⊠ᵒ segmentBall) (segmentBall ⊠ᵒ negativeEndpoint) (positiveEndpoint ◁ᵒ positiveFace)) (by decide +kernel) (by decide +kernel)
 let a := a.add ((segmentBall ⊠ᵒ positiveEndpoint ◁ᵒ ((negativeFace ▷ᵒ positiveEndpoint).inv)).inv ▷ᵒ (positiveEndpoint ⊠ᵒ segmentBall)) (by decide +kernel) (by decide +kernel)
 let a := a.add ((segmentBall ⊠ᵒ positiveEndpoint ◁ᵒ ((negativeFace ▷ᵒ negativeEndpoint).inv)).inv ▷ᵒ (positiveEndpoint ⊠ᵒ segmentBall)) (by decide +kernel) (by decide +kernel)
 let a := a.add (((negativeFace ▷ᵒ positiveEndpoint).inv ▷ᵒ (positiveEndpoint ⊠ᵒ segmentBall)).inv ▷ᵒ (positiveEndpoint ⊠ᵒ segmentBall)) (by decide +kernel) (by decide +kernel)
 let a := a.add ((segmentBall ◁ᵒ negativeFace).inv ▷ᵒ (negativeEndpoint ⊠ᵒ segmentBall) ▷ᵒ (positiveEndpoint ⊠ᵒ negativeEndpoint)) (by decide +kernel) (by decide +kernel)
 let a := a.add ((tripleProductFace (segmentBall ⊠ᵒ negativeEndpoint) (negativeEndpoint ⊠ᵒ segmentBall) ((positiveEndpoint ◁ᵒ negativeFace).inv)).inv) (by decide +kernel) (by decide +kernel)
 let a := a.add ((segmentBall ⊠ᵒ negativeEndpoint ◁ᵒ ((negativeFace ▷ᵒ positiveEndpoint).inv)).inv ▷ᵒ (positiveEndpoint ⊠ᵒ segmentBall)) (by decide +kernel) (by decide +kernel)
 let a := a.add ((segmentBall ⊠ᵒ negativeEndpoint ◁ᵒ ((negativeFace ▷ᵒ negativeEndpoint).inv)).inv ▷ᵒ (positiveEndpoint ⊠ᵒ segmentBall)) (by decide +kernel) (by decide +kernel)
 let a := a.add (((negativeFace ▷ᵒ negativeEndpoint).inv ▷ᵒ (positiveEndpoint ⊠ᵒ segmentBall)).inv ▷ᵒ (positiveEndpoint ⊠ᵒ segmentBall)) (by decide +kernel) (by decide +kernel)
 exact a.ballPair_of_eq (edgeSlab true) (slabEnds true) (by decide +kernel) (by decide +kernel)

theorem westSlabPair : BallPair 3 (edgeSlab false).s (slabEnds false).s := by
 let a := positiveEndpoint ⊠ᵒ segmentBall ⊠ᵒ (negativeEndpoint ⊠ᵒ segmentBall) ⊠ᵒ (negativeEndpoint ⊠ᵒ segmentBall)
 let a := a.add (positiveEndpoint ⊠ᵒ segmentBall ◁ᵒ (negativeFace ▷ᵒ positiveEndpoint) ▷ᵒ (negativeEndpoint ⊠ᵒ segmentBall)) (by decide +kernel) (by decide +kernel)
 let a := a.add (positiveEndpoint ⊠ᵒ segmentBall ◁ᵒ (negativeFace ▷ᵒ negativeEndpoint) ▷ᵒ (negativeEndpoint ⊠ᵒ segmentBall)) (by decide +kernel) (by decide +kernel)
 let a := a.add (positiveFace ▷ᵒ positiveEndpoint ▷ᵒ (negativeEndpoint ⊠ᵒ segmentBall) ▷ᵒ (negativeEndpoint ⊠ᵒ segmentBall)) (by decide +kernel) (by decide +kernel)
 let a := a.add (negativeEndpoint ◁ᵒ positiveFace ▷ᵒ (negativeEndpoint ⊠ᵒ segmentBall) ▷ᵒ (negativeEndpoint ⊠ᵒ segmentBall)) (by decide +kernel) (by decide +kernel)
 let a := a.add (negativeEndpoint ⊠ᵒ segmentBall ◁ᵒ (negativeFace ▷ᵒ positiveEndpoint) ▷ᵒ (negativeEndpoint ⊠ᵒ segmentBall)) (by decide +kernel) (by decide +kernel)
 let a := a.add (negativeEndpoint ⊠ᵒ segmentBall ◁ᵒ (positiveEndpoint ◁ᵒ positiveFace) ▷ᵒ (negativeEndpoint ⊠ᵒ segmentBall)) (by decide +kernel) (by decide +kernel)
 let a := a.add (negativeEndpoint ⊠ᵒ segmentBall ◁ᵒ ((segmentBall ◁ᵒ negativeFace).inv) ▷ᵒ (negativeEndpoint ⊠ᵒ positiveEndpoint)) (by decide +kernel) (by decide +kernel)
 let a := a.add (tripleProductFace (negativeEndpoint ⊠ᵒ segmentBall) (segmentBall ⊠ᵒ negativeEndpoint) (negativeEndpoint ◁ᵒ positiveFace)) (by decide +kernel) (by decide +kernel)
 let a := a.add ((segmentBall ⊠ᵒ positiveEndpoint ◁ᵒ ((negativeFace ▷ᵒ positiveEndpoint).inv)).inv ▷ᵒ (negativeEndpoint ⊠ᵒ segmentBall)) (by decide +kernel) (by decide +kernel)
 let a := a.add ((segmentBall ⊠ᵒ positiveEndpoint ◁ᵒ ((negativeFace ▷ᵒ negativeEndpoint).inv)).inv ▷ᵒ (negativeEndpoint ⊠ᵒ segmentBall)) (by decide +kernel) (by decide +kernel)
 let a := a.add (((negativeFace ▷ᵒ positiveEndpoint).inv ▷ᵒ (positiveEndpoint ⊠ᵒ segmentBall)).inv ▷ᵒ (negativeEndpoint ⊠ᵒ segmentBall)) (by decide +kernel) (by decide +kernel)
 let a := a.add ((segmentBall ◁ᵒ negativeFace).inv ▷ᵒ (negativeEndpoint ⊠ᵒ segmentBall) ▷ᵒ (negativeEndpoint ⊠ᵒ negativeEndpoint)) (by decide +kernel) (by decide +kernel)
 let a := a.add ((tripleProductFace (segmentBall ⊠ᵒ negativeEndpoint) (negativeEndpoint ⊠ᵒ segmentBall) ((negativeEndpoint ◁ᵒ negativeFace).inv)).inv) (by decide +kernel) (by decide +kernel)
 let a := a.add ((segmentBall ⊠ᵒ negativeEndpoint ◁ᵒ ((negativeFace ▷ᵒ positiveEndpoint).inv)).inv ▷ᵒ (negativeEndpoint ⊠ᵒ segmentBall)) (by decide +kernel) (by decide +kernel)
 let a := a.add ((segmentBall ⊠ᵒ negativeEndpoint ◁ᵒ ((negativeFace ▷ᵒ negativeEndpoint).inv)).inv ▷ᵒ (negativeEndpoint ⊠ᵒ segmentBall)) (by decide +kernel) (by decide +kernel)
 let a := a.add (((negativeFace ▷ᵒ negativeEndpoint).inv ▷ᵒ (positiveEndpoint ⊠ᵒ segmentBall)).inv ▷ᵒ (negativeEndpoint ⊠ᵒ segmentBall)) (by decide +kernel) (by decide +kernel)
 exact a.ballPair_of_eq (edgeSlab false) (slabEnds false) (by decide +kernel) (by decide +kernel)

theorem slabPair (east) : BallPair 3 (edgeSlab east).s
    (slabEnds east).s := by cases east; exact westSlabPair; exact eastSlabPair

theorem firstEndPair : BallPair 2 firstEndFace.s seam.s := by
 let a := positiveEndpoint ⊠ᵒ segmentBall ⊠ᵒ (segmentBall ⊠ᵒ positiveEndpoint)
 let a := a.add (positiveFace ▷ᵒ positiveEndpoint ▷ᵒ (segmentBall ⊠ᵒ positiveEndpoint)) (by decide +kernel) (by decide +kernel)
 let a := a.add (negativeEndpoint ◁ᵒ positiveFace ▷ᵒ (segmentBall ⊠ᵒ positiveEndpoint)) (by decide +kernel) (by decide +kernel)
 let a := a.add (negativeEndpoint ⊠ᵒ segmentBall ◁ᵒ (positiveEndpoint ◁ᵒ positiveFace)) (by decide +kernel) (by decide +kernel)
 let a := a.add (negativeEndpoint ⊠ᵒ segmentBall ◁ᵒ (positiveFace ▷ᵒ negativeEndpoint)) (by decide +kernel) (by decide +kernel)
 let a := a.add (negativeFace ▷ᵒ positiveEndpoint ▷ᵒ (segmentBall ⊠ᵒ negativeEndpoint)) (by decide +kernel) (by decide +kernel)
 let a := a.add (positiveEndpoint ◁ᵒ positiveFace ▷ᵒ (segmentBall ⊠ᵒ negativeEndpoint)) (by decide +kernel) (by decide +kernel)
 let a := a.add (((negativeFace ▷ᵒ positiveEndpoint).inv ▷ᵒ (positiveEndpoint ⊠ᵒ segmentBall)).inv) (by decide +kernel) (by decide +kernel)
 let a := a.add ((segmentBall ◁ᵒ negativeFace).inv ▷ᵒ (negativeEndpoint ⊠ᵒ positiveEndpoint)) (by decide +kernel) (by decide +kernel)
 let a := a.add ((segmentBall ⊠ᵒ negativeEndpoint ◁ᵒ ((negativeFace ▷ᵒ positiveEndpoint).inv)).inv) (by decide +kernel) (by decide +kernel)
 let a := a.add ((segmentBall ◁ᵒ negativeFace).inv ▷ᵒ (negativeEndpoint ⊠ᵒ negativeEndpoint)) (by decide +kernel) (by decide +kernel)
 let a := a.add ((segmentBall ⊠ᵒ negativeEndpoint ◁ᵒ ((negativeFace ▷ᵒ negativeEndpoint).inv)).inv) (by decide +kernel) (by decide +kernel)
 let a := a.add (((negativeFace ▷ᵒ negativeEndpoint).inv ▷ᵒ (positiveEndpoint ⊠ᵒ segmentBall)).inv) (by decide +kernel) (by decide +kernel)
 exact a.ballPair_of_eq firstEndFace seam (by decide +kernel) (by decide +kernel)

theorem secondEndPair : BallPair 2 secondEndFace.s seam.s := by
 let a := segmentBall ⊠ᵒ positiveEndpoint ⊠ᵒ (positiveEndpoint ⊠ᵒ segmentBall)
 let a := a.add (segmentBall ⊠ᵒ positiveEndpoint ◁ᵒ (positiveFace ▷ᵒ positiveEndpoint)) (by decide +kernel) (by decide +kernel)
 let a := a.add (segmentBall ⊠ᵒ positiveEndpoint ◁ᵒ (negativeEndpoint ◁ᵒ positiveFace)) (by decide +kernel) (by decide +kernel)
 let a := a.add (positiveEndpoint ◁ᵒ positiveFace ▷ᵒ (negativeEndpoint ⊠ᵒ segmentBall)) (by decide +kernel) (by decide +kernel)
 let a := a.add (positiveFace ▷ᵒ negativeEndpoint ▷ᵒ (negativeEndpoint ⊠ᵒ segmentBall)) (by decide +kernel) (by decide +kernel)
 let a := a.add (segmentBall ⊠ᵒ negativeEndpoint ◁ᵒ (negativeFace ▷ᵒ positiveEndpoint)) (by decide +kernel) (by decide +kernel)
 let a := a.add (segmentBall ⊠ᵒ negativeEndpoint ◁ᵒ (positiveEndpoint ◁ᵒ positiveFace)) (by decide +kernel) (by decide +kernel)
 let a := a.add ((positiveEndpoint ⊠ᵒ segmentBall ◁ᵒ ((negativeFace ▷ᵒ positiveEndpoint).inv)).inv) (by decide +kernel) (by decide +kernel)
 let a := a.add (negativeEndpoint ⊠ᵒ positiveEndpoint ◁ᵒ ((segmentBall ◁ᵒ negativeFace).inv)) (by decide +kernel) (by decide +kernel)
 let a := a.add (((negativeFace ▷ᵒ positiveEndpoint).inv ▷ᵒ (segmentBall ⊠ᵒ negativeEndpoint)).inv) (by decide +kernel) (by decide +kernel)
 let a := a.add (negativeEndpoint ⊠ᵒ negativeEndpoint ◁ᵒ ((segmentBall ◁ᵒ negativeFace).inv)) (by decide +kernel) (by decide +kernel)
 let a := a.add (((negativeFace ▷ᵒ negativeEndpoint).inv ▷ᵒ (segmentBall ⊠ᵒ negativeEndpoint)).inv) (by decide +kernel) (by decide +kernel)
 let a := a.add ((positiveEndpoint ⊠ᵒ segmentBall ◁ᵒ ((negativeFace ▷ᵒ negativeEndpoint).inv)).inv) (by decide +kernel) (by decide +kernel)
 exact a.ballPair_of_eq secondEndFace seam (by decide +kernel) (by decide +kernel)

-- meridian fillings; in (v,t), resp. (u,t)
def firstSeam := leftEdge ×ⁿ bottomEdge \ ((leftEdge\leftVertices) ×ⁿ (bottomEdge\bottomVertices))
def secondSeam := leftEdge ×ⁿ topEdge \ ((leftEdge\leftVertices) ×ⁿ (topEdge\topVertices))
def firstCutSurface := (squareBoundary ×ⁿ squareBoundary \ (squareBoundary ×ⁿ (topEdge\topVertices))) \ ((leftEdge\leftVertices) ×ⁿ (bottomEdge\bottomVertices)) ∪ square ×ⁿ topVertices
def secondCutSurface := (squareBoundary ×ⁿ squareBoundary \ (squareBoundary ×ⁿ (bottomEdge\bottomVertices))) \ ((leftEdge\leftVertices) ×ⁿ (topEdge\topVertices)) ∪ square ×ⁿ bottomVertices

theorem firstCutPair : BallPair 2 firstCutSurface.s firstSeam.s := by
 let a := negativeEndpoint ⊠ᵒ segmentBall ⊠ᵒ (positiveEndpoint ⊠ᵒ segmentBall)
 let a := a.add (negativeFace ▷ᵒ positiveEndpoint ▷ᵒ (positiveEndpoint ⊠ᵒ segmentBall)) (by decide +kernel) (by decide +kernel)
 let a := a.add (positiveEndpoint ◁ᵒ positiveFace ▷ᵒ (positiveEndpoint ⊠ᵒ segmentBall)) (by decide +kernel) (by decide +kernel)
 let a := a.add (positiveEndpoint ⊠ᵒ segmentBall ◁ᵒ (positiveFace ▷ᵒ negativeEndpoint)) (by decide +kernel) (by decide +kernel)
 let a := a.add (positiveEndpoint ⊠ᵒ segmentBall ◁ᵒ (negativeEndpoint ◁ᵒ negativeFace)) (by decide +kernel) (by decide +kernel)
 let a := a.add (positiveFace ▷ᵒ positiveEndpoint ▷ᵒ (negativeEndpoint ⊠ᵒ segmentBall)) (by decide +kernel) (by decide +kernel)
 let a := a.add (negativeEndpoint ◁ᵒ positiveFace ▷ᵒ (negativeEndpoint ⊠ᵒ segmentBall)) (by decide +kernel) (by decide +kernel)
 let a := a.add (((positiveFace ▷ᵒ positiveEndpoint).inv ▷ᵒ (segmentBall ⊠ᵒ negativeEndpoint)).inv) (by decide +kernel) (by decide +kernel)
 let a := a.add ((segmentBall ◁ᵒ negativeFace).inv ▷ᵒ (positiveEndpoint ⊠ᵒ positiveEndpoint)) (by decide +kernel) (by decide +kernel)
 let a := a.add ((segmentBall ⊠ᵒ negativeEndpoint ◁ᵒ ((positiveEndpoint ◁ᵒ positiveFace).inv)).inv) (by decide +kernel) (by decide +kernel)
 let a := a.add ((segmentBall ◁ᵒ negativeFace).inv ▷ᵒ (negativeEndpoint ⊠ᵒ positiveEndpoint)) (by decide +kernel) (by decide +kernel)
 let a := a.add ((segmentBall ⊠ᵒ negativeEndpoint ◁ᵒ ((negativeEndpoint ◁ᵒ positiveFace).inv)).inv) (by decide +kernel) (by decide +kernel)
 let a := a.add (((positiveFace ▷ᵒ negativeEndpoint).inv ▷ᵒ (segmentBall ⊠ᵒ negativeEndpoint)).inv) (by decide +kernel) (by decide +kernel)
 exact a.ballPair_of_eq firstCutSurface firstSeam (by decide +kernel) (by decide +kernel)

theorem secondCutPair : BallPair 2 secondCutSurface.s secondSeam.s := by
 let a := negativeEndpoint ⊠ᵒ segmentBall ⊠ᵒ (positiveEndpoint ⊠ᵒ segmentBall)
 let a := a.add (negativeFace ▷ᵒ positiveEndpoint ▷ᵒ (positiveEndpoint ⊠ᵒ segmentBall)) (by decide +kernel) (by decide +kernel)
 let a := a.add (positiveEndpoint ◁ᵒ positiveFace ▷ᵒ (positiveEndpoint ⊠ᵒ segmentBall)) (by decide +kernel) (by decide +kernel)
 let a := a.add (positiveEndpoint ⊠ᵒ segmentBall ◁ᵒ (positiveFace ▷ᵒ positiveEndpoint)) (by decide +kernel) (by decide +kernel)
 let a := a.add (positiveEndpoint ⊠ᵒ segmentBall ◁ᵒ (negativeEndpoint ◁ᵒ positiveFace)) (by decide +kernel) (by decide +kernel)
 let a := a.add (positiveFace ▷ᵒ positiveEndpoint ▷ᵒ (negativeEndpoint ⊠ᵒ segmentBall)) (by decide +kernel) (by decide +kernel)
 let a := a.add (negativeEndpoint ◁ᵒ positiveFace ▷ᵒ (negativeEndpoint ⊠ᵒ segmentBall)) (by decide +kernel) (by decide +kernel)
 let a := a.add (((positiveFace ▷ᵒ positiveEndpoint).inv ▷ᵒ (segmentBall ⊠ᵒ positiveEndpoint)).inv) (by decide +kernel) (by decide +kernel)
 let a := a.add ((segmentBall ◁ᵒ negativeFace).inv ▷ᵒ (positiveEndpoint ⊠ᵒ negativeEndpoint)) (by decide +kernel) (by decide +kernel)
 let a := a.add ((segmentBall ⊠ᵒ negativeEndpoint ◁ᵒ ((positiveEndpoint ◁ᵒ negativeFace).inv)).inv) (by decide +kernel) (by decide +kernel)
 let a := a.add ((segmentBall ◁ᵒ negativeFace).inv ▷ᵒ (negativeEndpoint ⊠ᵒ negativeEndpoint)) (by decide +kernel) (by decide +kernel)
 let a := a.add ((segmentBall ⊠ᵒ negativeEndpoint ◁ᵒ ((negativeEndpoint ◁ᵒ negativeFace).inv)).inv) (by decide +kernel) (by decide +kernel)
 let a := a.add (((positiveFace ▷ᵒ negativeEndpoint).inv ▷ᵒ (segmentBall ⊠ᵒ positiveEndpoint)).inv) (by decide +kernel) (by decide +kernel)
 exact a.ballPair_of_eq secondCutSurface secondSeam (by decide +kernel) (by decide +kernel)

end GeometricTopology.ModelTori

end

end

end OAI
