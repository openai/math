import OAI.Geometry.Skein.SignedDisk.Closure
import OAI.Geometry.Skein.SignedDisk.LeastDegree

/-!
Adding the boundary degrees identifies the functor for disjoint juxtaposition in each sector.
-/

namespace OAI.Geometry.Skein.SignedDisk.ResolutionCube

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open SignedDisk TangleCategory WebSector

variable {p q r s i j : BoundaryList} {T : TangleOperations}

private def sideFunctorAt (F : Sector) (l : i = p ++ r) (h : j = q ++ s) :
    (F.cell p q).tensorProduct (F.cell r s) ⥤₀ F.cell i j := by
  rw [l, h]
  exact F.beside ..

private lemma sum_row (l : i = p ++ r) :
    boundaryDegree i = boundaryDegree p + boundaryDegree r := by subst i; apply boundaryDegree_add

private lemma y_sideFunctorAt (t : Base) (l : i = p ++ r) (h : j = q ++ s) :
    sideFunctorAt (operations.sector t) l h = sideFunctor (sum_row l) (sum_row h) t := by
  subst i j
  rfl

lemma sum_keys (J : SignedDisk.Juxtaposition T) (e : OrderedPair) (a b : OrderedConfig) :
    boundaryDegree (J.cat e a b).boundaryList = boundaryDegree a.boundaryList +
      boundaryDegree b.boundaryList :=
  sum_row (J.merge e a b)

lemma juxtaposition_eq_sideFunctor (t : Base) (J : SignedDisk.Juxtaposition T) (e : OrderedPair)
    (a b c d : OrderedConfig) :
    (Composition.beside (J := J) e a b c d).functor (operations.sector t) =
      sideFunctor (sum_keys J e a c) (sum_keys J e b d) t :=
  y_sideFunctorAt t (J.merge ..) (J.merge ..)

lemma reduced_juxtaposition_eq_sideFunctor (J : SignedDisk.Juxtaposition T) (e : OrderedPair)
    (a b c d : OrderedConfig) :
    (Composition.beside (J := J) e a b c d).functor webSectors.zero.toSector =
      sideFunctor (sum_keys J e a c) (sum_keys J e b d) .special :=
  juxtaposition_eq_sideFunctor .special J e a b c d

end

end OAI.Geometry.Skein.SignedDisk.ResolutionCube
