import OAI.CategoryTheory.DG.FilteredPointing
import OAI.CategoryTheory.GroupoidCoefficients.SystemsWithExcision
import OAI.CategoryTheory.GroupoidCoefficients.WeightComparison

/-!
Compatibility of a map of base data with the induced comparison of systems satisfying excision.
-/

namespace OAI.CategoryTheory.GroupoidCoefficients

noncomputable section

set_option genInjectivity false

open scoped Classical
open Function

open DG FilteredDG _root_.CategoryTheory OAI.Geometry.ExoticSphere.Holonomy
  OAI.Geometry.Skein.EnhancedSewing OAI.RepresentationTheory.Graded
open DiagramGenerators
set_option backward.isDefEq.respectTransparency false

section

universe a b c d
variable {I : Type a} [Category.{b} I] [HasProjections I]
variable {J : Type c} [Category.{d} J] [HasProjections J]
variable {P N : Type} [Group P] [Group N]
variable {S : DilationGroup P} {R : DilationGroup N} {h : PhaseMode}

/-- The value of a binding at the vacuum. -/
structure CompatibleBaseMap {X : SplitDiagram I DG.DGCat}
    {Y : SplitDiagram I (FilteredCat .bigraded)} [HasInitialNullary I]
    (s : Pointing X) (t : Pointing Y) (f : X ⟶ Y.postObj (FilteredCat.weightZero _))
    (i : I) (g : s.endAlgebra.obj i ⟶ PointedCat.weightZero.obj (t.pointedFiltered.obj i)) :
      Prop where
  w : sift s (t.post (FilteredCat.weightZero _)) f i = g

namespace CoefficientSystem

variable (O : GroupoidCoefficients.CoefficientSystem S) (B : GroupSplitting h S R)
variable (E : PresentationDiagram J) (k : O.groupoidSystem.Monoidal)

def weightAction : Pointing (O.filteredDiagram B E k) where
  point _ := FilteredCat.point LabelledWord.empty
  natural {_ _ f} _ := FilteredCat.unitObj_ext (LabelledWord.tag_empty h E.toSlotSystem f)
  unit _ := FilteredCat.unitObj_ext rfl
  split {_ _ _ p q} _ := FilteredCat.unitObj_ext (Prod.ext
    (LabelledWord.tag_empty h E.toSlotSystem p)
    (LabelledWord.tag_empty h E.toSlotSystem q))

lemma weightAction_map {x y : J} {f : x ⟶ y} (hf : Active f) :
    (O.weightAction B E k).pointedFiltered.map hf = O.mapBased B (E.forwardMap hf) :=
  IndexedFiltered.ext (O.filteredDiagram_map B E k hf)

lemma compatibleWeights (X : PresentedGroupoid) :
    IndexedFiltered.VerticallyAcyclic (O.basedCategory B X) := by
  intro i j n
  refine Chains.acyclic_of_zero ((Limits.IsZero.iff_id_eq_zero _).mpr ?_)
  exact DFunLike.ext _ _ (fun x => Subtype.ext
    ((O.weight_tip B X (Nat.succ_ne_zero n) .empty .empty).le x.property))

variable {F : I ⥤ J} (p : PreservesCuts F)

lemma weightAction_pull_map {x y : I} {f : x ⟶ y} (hf : Active f) :
    ((O.weightAction B E k).pull p).pointedFiltered.map hf =
      O.mapBased B (E.forwardMap (p.active hf)) :=
  O.weightAction_map B E k (p.active hf)

variable [HasInitialNullary I]

lemma sift_baseInclusionUp (i : I) :
    CompatibleBaseMap ((functionGenerators B E (.none J)).pull p)
      ((O.weightAction B E k).pull p)
      (O.baseInclusionUp p B E k) i (O.toUnderlying B (E.presentedGroupoid (F.obj i))) :=
  .mk <| congrArg IndexedDG.endAlgebra.map (show mapPointed
      ((functionGenerators B E (.none J)).pull p)
      (((O.weightAction B E k).pull p).post (FilteredCat.weightZero _))
      (O.baseInclusionUp p B E k) i =
      O.baseMapMarkedCategory B (E.presentedGroupoid (F.obj i))
    from IndexedDG.ext (O.baseInclusionUp_app p B E k i))

end CoefficientSystem
end

variable {A : Atlas}

abbrev frameDiagramRoots (s : A.Decomposable) : Pointing (jetPaths s) :=
  (functionGenerators jetGroupSplitting SurfaceContexts.pathGroupoids (.none SurfaceContexts)).pull
    (atlasInclusion s)

namespace CoefficientModule.SystemWithExcision

variable {D : CoefficientModule GL2Jet.dilationGroup} (e : D.SystemWithExcision)
  (s : A.Decomposable)

abbrev generators : Pointing (e.pulledDiagram s) :=
  (e.o.weightAction jetGroupSplitting SurfaceContexts.pathGroupoids e.t.monoidal).pull
    (atlasInclusion s)

lemma sift_pullBase (x : AtlasContexts A) :
    CompatibleBaseMap (frameDiagramRoots s) (e.generators s)
      (e.pullBase s) x (e.o.toUnderlying jetGroupSplitting
          ((pathGroupoids s).presentedGroupoid x)) :=
  e.o.sift_baseInclusionUp jetGroupSplitting SurfaceContexts.pathGroupoids e.t.monoidal
    (atlasInclusion s) x

lemma pulledDiagram_map {x y : AtlasContexts A} {f : x ⟶ y} (hf : Active f) :
    (e.generators s).pointedFiltered.map hf = e.o.mapBased jetGroupSplitting
      ((pathGroupoids s).forwardMap hf) :=
  e.o.weightAction_pull_map jetGroupSplitting SurfaceContexts.pathGroupoids e.t.monoidal
    (atlasInclusion s) hf

end CoefficientModule.SystemWithExcision

end

end OAI.CategoryTheory.GroupoidCoefficients
