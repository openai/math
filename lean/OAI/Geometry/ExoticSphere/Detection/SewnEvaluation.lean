import OAI.CategoryTheory.BigradedDG.Morita.OppositeAdjunction
import OAI.Geometry.Skein.EnhancedSewing.PageCharts

/-!
Sewing the eastern and western pieces gives pointed modules over the common boundary category.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open Skein.EnhancedSewing Decomposition

variable {K : Skein.BallOperations} {R : PhasedCategories} {Q : FilmEvaluation K R}

set_option genInjectivity false

structure Detection.SewnEvaluation (Q : FilmEvaluation K R) where
  sewing : Sewing R
  piece : PrismLaw Q sewing
  gluing : SewingLaw Q sewing

abbrev Decomposition.HeightSplitting.positiveBoundary (r : HeightSplitting) :=
  closedSite PhaseMode.lifted r.Y

abbrev Decomposition.HeightSplitting.negativeBoundary (r : HeightSplitting) :=
  boundarySite PhaseMode.lifted r.eastPiece

def Decomposition.HeightSplitting.reorient (r : HeightSplitting) :
    PhasedTangle r.positiveBoundary → PhasedTangle r.negativeBoundary :=
  PhasedTangle.orient (s := r.positiveBoundary) r.east.outward

namespace Detection.SewnEvaluation

variable (s : SewnEvaluation Q)

def reverseBoundary (r : HeightSplitting) :
    Morita.OppositeAdjunction (R.C r.positiveBoundary) (R.C r.negativeBoundary) r.reorient :=
  s.sewing.orientationReversal r.positiveBoundary _ r.opposite

variable {r : HeightSplitting} {p : SeamDecomposition r} {b : BarDecomposition p}
  {c : CapDecomposition b}
    {o : WestComplement p} {a : WestPages o} {t : CompressedPages a}
variable (e : EastCharts c) (w : WestCharts t)

def bars := s.piece e.barCharts.prismParametrization .lifted

def cap := s.piece e.capCharts.prismParametrization .lifted

def westernLeft := s.piece w.leftChart .lifted

def westernRight := s.piece w.rightChart .lifted

def east :=
  s.gluing.paste (s := r.polygon) (s.bars e).toFillingEvaluation (s.cap e).toFillingEvaluation

def west :=
  s.gluing.paste (s := a.cut) (s.westernLeft w).toFillingEvaluation
    (s.westernRight w).toFillingEvaluation

def eastLeftModule : Morita.PointedLeftModule (R.C r.negativeBoundary) emptyTangle :=
  (s.east e).pointedModule

def eastModule : Morita.PointedRightModule (R.C r.positiveBoundary) emptyTangle :=
  (s.reverseBoundary r).pullPointedRight (s.eastLeftModule e)

def westModule : Morita.PointedLeftModule (R.C r.positiveBoundary) emptyTangle :=
  (s.west w).pointedModule

end Detection.SewnEvaluation

end

end OAI.Geometry.ExoticSphere
