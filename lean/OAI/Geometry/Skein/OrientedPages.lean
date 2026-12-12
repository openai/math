import OAI.Geometry.Manifold.Collars.SeparatingBicollars
import OAI.Geometry.Skein.EnhancedSewing.Excision
import OAI.Geometry.Skein.SeamAction.BoundaryPieces

/-!
Boundary orientation selects the two pages of an oriented cut and specifies how to reverse the cut.
-/

/-! ## Canonical pages for cuts -/

namespace OAI.Geometry

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Skein.SeamAction Skein.EnhancedSewing

variable {Y : Manifold.Collars.OrientedManifold 2} {b : OpenManifold 2}
  {N U V : Manifold.Collars.OrientedManifold 3}
  {L M R : Manifold.Collars.OrientedBody b}

namespace Manifold.Collars

def OrientedBody.frame (M : OrientedBody b) : OrientedManifold 2 :=
  (CollaredPiece.orientedBoundary ⟨_, M⟩).neg

/-- Positive page of cell `M`, with literal negative on the west. -/
def OrientedBody.side (M : OrientedBody b) : BoundaryPiece M.frame :=
  .ofEast M (AtlasOrientation.neg_neg _).symm

namespace OrientedCut

/-- The west page keeping `L` literally as its negative. -/
def leftPage (s : OrientedCut N L M) : BoundaryPiece M.frame :=
  .ofWest L <| by
    change _ = (Orientation.boundary M.toRegionOver M.orientation).neg
    rw [s.rims, AtlasOrientation.neg_neg]

def span (s : OrientedCut N L M) : Skein.SeamAction.Cutting (leftPage s) M.side :=
  ⟨N, s⟩

def capSpan (s : OrientedCut N M.neg M) : Skein.SeamAction.Cutting M.side M.side :=
  ⟨N, s⟩

end OrientedCut

namespace InteriorCuts.SeparatingCut

variable (s : SeparatingCut Y N U V)

def head : BoundaryPiece Y :=
  .ofWest s.openCollarW.cell s.outward_split

def tail : BoundaryPiece Y :=
  .ofEast s.openCollarE.cell (by rw [s.split.rims, s.outward_split])

def span : Skein.SeamAction.Cutting s.head s.tail :=
  ⟨N, s.split⟩

end InteriorCuts.SeparatingCut
end Manifold.Collars

namespace Skein.EnhancedSewing.CutTriple

variable (w : CutTriple U V N L M R)

def leftPage : BoundaryPiece M.frame :=
  w.left.leftPage

def rightPage : BoundaryPiece M.frame :=
  .ofEast R (by
    rw [w.right.rims]
    exact congrArg AtlasOrientation.neg M.side.west_boundaryOrientation)

def pairL : Cutting w.leftPage M.side :=
  w.left.span

def pairR : Cutting M.side w.rightPage :=
  ⟨V, w.right⟩

def pair : Cutting w.leftPage w.rightPage :=
  ⟨N, w.outside⟩

end Skein.EnhancedSewing.CutTriple

namespace Skein.SeamAction.BoundaryPiece

@[elab_as_elim]
def casesFrame {motive : (Y : Manifold.Collars.OrientedManifold 2) → BoundaryPiece Y → Sort*}
    {Y : Manifold.Collars.OrientedManifold 2} (P : BoundaryPiece Y)
    (side : ∀ {b : OpenManifold 2} (M : Manifold.Collars.OrientedBody b), motive M.frame M.side) :
    motive Y P := by
  cases Y with
  | mk B k =>
    cases P using casesEast with
    | ofEast M h =>
      change Manifold.Collars.OrientedBody B at M
      have e : (Orientation.boundary M.toRegionOver M.orientation).neg = k := by
        exact (congrArg AtlasOrientation.neg h).trans (AtlasOrientation.neg_neg _)
      subst k
      exact side M

theorem eq_ofWest (P : BoundaryPiece Y) : P = ofWest P.neg P.west_boundaryOrientation :=
  ext_west rfl

@[elab_as_elim]
def casesWest {motive : BoundaryPiece Y → Sort*} (P : BoundaryPiece Y)
    (ofWest : ∀ L h, motive (ofWest L h)) :
    motive P := by
  rw [P.eq_ofWest]
  exact ofWest P.neg P.west_boundaryOrientation

end Skein.SeamAction.BoundaryPiece

namespace Skein.SeamAction.Cutting

/-- Reduce a span to the canonical span of a split. -/
@[elab_as_elim]
def casesFrame {motive : (Y : Manifold.Collars.OrientedManifold 2) → (P Q : BoundaryPiece Y) →
      Cutting P Q → Sort*}
    {P Q : BoundaryPiece Y} (S : Cutting P Q)
    (split : ∀ {b : OpenManifold 2} {N : Manifold.Collars.OrientedManifold 3}
        {L M : Manifold.Collars.OrientedBody b} (s : Manifold.Collars.OrientedCut N L M),
      motive M.frame s.leftPage M.side s.span) :
    motive Y P Q S := by
  cases Q using BoundaryPiece.casesFrame
  cases P using BoundaryPiece.casesWest
  exact split S.split

end Skein.SeamAction.Cutting

end

end OAI.Geometry

namespace OAI.Geometry.Skein.SeamAction.BoundaryPiece

noncomputable section

open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open EnhancedSewing

variable {Y : Manifold.Collars.OrientedManifold 2} (P : BoundaryPiece Y) {h : PhaseMode}

/-- Wire of either orientation. -/
def shiftEast {p : SurfacePoints h Y} :
    PhasedTangle (endAt P.neg p) → PhasedTangle (endAt P.cell p) :=
  PhasedTangle.orient (s := endAt P.neg p) P.cell.orientation

def shiftWest {p : SurfacePoints h Y} :
    PhasedTangle (endAt P.cell p) → PhasedTangle (endAt P.neg p) :=
  PhasedTangle.orient (s := endAt P.cell p) P.westDir

def reversePiece (R : PhasedCategories) (p : SurfacePoints h Y) :
    CategoryTheory.BigradedDG.Morita.QuasiFunctor (R.C (endAt P.neg p))
      (R.C (endAt P.cell p)).op P.shiftEast :=
  let s := endAt P.neg p
  let F :=
    fun d => CategoryTheory.BigradedDG.Morita.QuasiFunctor (R.C s) (R.C (s.orient d)).op
      (PhasedTangle.orient d)
  have e : P.westDir.neg = P.cell.orientation := by rw [P.westEq,AtlasOrientation.neg_neg]
  Eq.mp (congrArg F e) (R.rev s)

end

end OAI.Geometry.Skein.SeamAction.BoundaryPiece
