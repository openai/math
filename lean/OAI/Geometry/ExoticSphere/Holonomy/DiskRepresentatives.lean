import OAI.CategoryTheory.GroupoidCoefficients.MatrixEvaluation
import OAI.Geometry.ExoticSphere.Holonomy.DiskModelMaps

/-!
The matrix value of a derived disk map can be computed on a representative with the prescribed
labeling.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Holonomy

open _root_.CategoryTheory Category
open OAI.CategoryTheory.DG OAI.RepresentationTheory.Graded
  OAI.CategoryTheory.DG.Truncation.ZeroCohomologyDiagram
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 60000
set_option genInjectivity false
attribute [local instance] DGCat.relativeDK

open Skein.EnhancedSewing OAI.CategoryTheory.GroupoidCoefficients OAI.CategoryTheory.BigradedDG
  OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Graded.EntryTest

variable {h : PhaseMode}

open OAI.CategoryTheory.GroupoidCoefficients.MatrixEvaluation
attribute [local irreducible] Cochain.coh
namespace DiskModelComparison

lemma view_eq_of_representative {J : Type} [SmallCategory J] [HasProjections J]
    {E D : PresentationDiagram J} {T : DilationCharacter J} (n : NowhereZero T)
    (m : E.Hom D) {a : J}
    {x y : LabelledWord h (E.presentedGroupoid a).V} {i j : LabelledWord h
        (D.presentedGroupoid a).V}
    (u : Homology h x y) (v : ((wordDiagram h D.toSlotSystem).obj a).homComplex i j)
    (z) (e : x.push (m.away a).obj = i) (f : y.push (m.away a).obj = j)
    (w : Truncation.ZeroCohomology.arrow _ (mapH ((changeGroupoid h n m a).map x y) u) =
      Truncation.ZeroCohomology.arrow _ (mapH ((MatrixEvaluation.includeWord h D n a).map i j)
        ((((wordDiagram h D.toSlotSystem).obj a).homComplex i j).cl v z))) :
    HEq (evalClass h (Holonomy.null _) u) (MatrixEvaluation.wordMap h D v) := by
  subst i j
  apply heq_of_eq
  let b := mapH ((changeGroupoid h n m a).map x y) u
  refine (evalClass_mapDiagram h n m (Holonomy.null _) u b
    (Truncation.ZeroCohomology.strict_arrow ..)).symm.trans (evalClass_toFrameDiagram h D n _ v z b ?_)
  exact (Truncation.ZeroCohomology.strict_arrow ..).trans w.symm

variable {x : AtlasContexts diskAtlas} (p q : ActivePresentation (diskWordContext h) x)

abbrev pathMark : LabelledWord h ((pathGroupoids diskAtlas_decomposable).presentedGroupoid x).V :=
  p.imageObject (markedDiskPaths h)

variable {X : MarkedDiagram (diskWordContext h)} (S : DiskModelComparison X)

lemma view_labeling (u : Morita.Cohomology (p.cyl q (markedDiskPaths h))) :
    HEq (evalClass h (x := pathMark p) (y := pathMark q) (Holonomy.null _) u)
      (S.labeling.read (p.markedMap q S.comparisonMap u)) :=
  (view_eq_of_representative (NowhereZero.none _) (forgetPaths diskAtlas_decomposable)
    (x := pathMark p) (y := pathMark q) u
    (S.matrixOfClass p q (p.markedMap q S.comparisonMap u))
    (((diskPalette h).concentrated x).differential_eq_zero _)
    (S.map_label_eq_key p) (S.map_label_eq_key q) (S.class_eq_of_lift p q u)).trans
    (heq_of_eq (S.labeling.zeroComparison_projection ..))

end DiskModelComparison

end Holonomy

end

end OAI.Geometry.ExoticSphere
