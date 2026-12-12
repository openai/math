import OAI.Geometry.ExoticSphere.CuffActions.CuffCategory
import OAI.Geometry.ExoticSphere.PageEstimates.EdgeBlocks
import OAI.Geometry.Skein.Collar.HullComparison
import OAI.Geometry.Skein.CutFamilies

/-!
The action at the cuff gives the eastern estimate on the page module.
-/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

namespace CuffActions
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open Skein.EnhancedSewing AnnularWords Pages.PlanarCurves PageResolution Annulus.BandDuality
  Annulus.SimpleObjects

open Manifold.Collars.InteriorCuts Skein.SeamAction OAI.CategoryTheory.DG
  OAI.CategoryTheory.BigradedDG.OperadicCorrespondence

variable {H : Morita.PerfectHulls} {R : PhasedCategories} {F : Skein.TangleOperad.PerfectAction H R}
  {P : F.action.OperadLaws}
  {D : ∀ h, SplitDiagram (TermContext (Skein.Collar.BoundaryColor h)) DGCat}
  {n : ℕ}

variable (T : ThreeEnds n)

abbrev pageInclusion (h : PhaseMode) :=
  P.inducedFunctorOne (R.emptyBoundaryOps.one h T.eastPage.chamber (Pages.PlanarCurves.slab n)
      (.refl _))

variable (e : Skein.Collar.HullComparison D F P)
  (Z : LiftedAction (D .lifted))
  {U : BoundaryPiece threeAnnuli}
  (S : Cutting U T.eastPage)

abbrev phasedSewing := Z.contextAction.leftAction (S.cutAction .lifted).rename ()

def emptyCuffLabel : SurfacePoints .lifted threeAnnuli := 0

abbrev phasedPageMap : (phasedSewing T Z S).module emptyCuffLabel ⥤ₕ pageCategory H R n :=
  (pageInclusion (P := P) T .lifted).after
    (e.inEast Z (S.cutAction .lifted).rename () emptyCuffLabel)

def FitsPageGenerators : Prop :=
  ∀ g : MulticurveLabel n → (phasedSewing T Z S).module emptyCuffLabel,
    (∀ i, (pageCategory H R n).Isomorphic ((phasedPageMap T e Z S).obj (g i)) (generator H R i)) →
      PageEstimates.HasEastBlocks (phasedSewing T Z S) g 0

end CuffActions

end

end OAI.Geometry.ExoticSphere
