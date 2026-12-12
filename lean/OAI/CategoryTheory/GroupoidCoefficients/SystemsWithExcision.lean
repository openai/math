import OAI.CategoryTheory.GroupoidCoefficients.CoefficientDiagrams
import OAI.CategoryTheory.GroupoidCoefficients.EssentialSurjectivity
import OAI.Geometry.ExoticSphere.Holonomy.SurfacePathModels

/-!
A coefficient system satisfying excision induces a Segal diagram with compatible base change
squares.
-/

namespace OAI.CategoryTheory.GroupoidCoefficients

noncomputable section

set_option genInjectivity false

open scoped Classical
open Function

open DG FilteredDG _root_.CategoryTheory OAI.Geometry.ExoticSphere.Holonomy
open OAI.Geometry.Skein.EnhancedSewing OAI.RepresentationTheory.Graded

set_option backward.isDefEq.respectTransparency false
attribute [local instance] DGCat.relativeDK

section

universe a b c d
variable {I : Type a} [Category.{b} I] [HasProjections I]
variable {J : Type c} [Category.{d} J] [HasProjections J]
variable {P N : Type} [Group P] [Group N]
variable {S : DilationGroup P} {R : DilationGroup N} {h : PhaseMode}
variable {O : GroupoidCoefficients.CoefficientSystem S} {D : CoefficientModule S}
variable (t : O.TensorStructure D) (B : GroupSplitting h S R)
variable {F : I ⥤ J} (p : PreservesCuts F)
variable (E : PresentationDiagram J) (L : SlotSystem I)

private lemma exists_baseComparison
    (E' : PresentationDiagram I) (e : E.pull p = E')
    (r : p.pullObj (functionDiagram B E (.none J)) ⟶ functionDiagram B E' (.none I))
    (a : ∀ i, HEq (r.app i) (𝟙 ((functionSystem S).dgCategory B (E.presentedGroupoid (F.obj i)))))
    (m : E'.Hom (.discrete L))
    (wm : ∀ i, WeakEq (O.groupoidSystem.mapCategory B (m.away i)))
    (g : DerivedHom (p.pullObj (functionDiagram B E (.none J))) (coefficientDiagram B L (.none I)))
    (h : g ≫ ho (toFunctionDiagram B (.discrete L) (.none I)) =
      ho (r ≫ mapDiagram B (.none I) m)) :
    ∃ f : p.pullObj (O.filteredDiagram B E t.monoidal) ⟶ (t.weightedDiagramData L).filteredDiagram
      B, WeakEq f ∧
      ho (pullToPost p (O.baseInclusion B E t.monoidal)) ≫ ho (downBase f) =
      g ≫ ho ((t.weightedDiagramData L).includeBase B) := by
  subst E'
  exact t.comparison_app B p E L r (fun i => eq_of_heq (a i)) m wm g h

end

/-- A system of color coefficients for this `CoefficientModule`. -/
structure CoefficientModule.SystemWithExcision (D : CoefficientModule GL2Jet.dilationGroup) where
  o : GroupoidCoefficients.CoefficientSystem GL2Jet.dilationGroup
  t : o.TensorStructure D
  excision : o.groupoidSystem.HasExcision jetGroupSplitting

namespace CoefficientModule.SystemWithExcision

variable {D : CoefficientModule GL2Jet.dilationGroup}
variable (e : D.SystemWithExcision) {A : Atlas} (s : A.Decomposable)

universe u v
variable {J : Type u} [Category.{v} J] [HasProjections J]

abbrev weightedDiagramData (L : SlotSystem J) := e.t.weightedDiagramData L

abbrev coefficientDiagram :=
  e.o.filteredDiagram jetGroupSplitting SurfaceContexts.pathGroupoids e.t.monoidal

abbrev includeBase :
    SurfaceContexts.jetPaths ⟶ e.coefficientDiagram.postObj (FilteredCat.weightZero _) :=
  e.o.baseInclusion jetGroupSplitting SurfaceContexts.pathGroupoids e.t.monoidal

abbrev pulledDiagram := restrictToAtlas s e.coefficientDiagram

abbrev pullBase : jetPaths s ⟶ (e.pulledDiagram s).postObj (FilteredCat.weightZero _) :=
  pullToPost (atlasInclusion s) e.includeBase

private lemma filteredDiagram_segal {C : Type*} [Category* C] [MonoidalCategory C]
    [SymmetricCategory C]
    [Relative C] {X : SplitDiagram SurfaceContexts C} (h : X.Segal) : (restrictToAtlas s X).Segal :=
  fun _ _ _ _ _ c => h ((atlasInclusion s).cuts c)

lemma pulledDiagram_segal : (e.pulledDiagram s).Segal :=
  filteredDiagram_segal s (e.o.filteredDiagram_segal jetGroupSplitting SurfaceContexts.pathGroupoids
      e.t.monoidal)

def tail :
    (e.pulledDiagram s).postObj (FilteredCat.total _) ≅
      restrictToAtlas s (e.o.groupoidSystem.dgDiagram jetGroupSplitting
          SurfaceContexts.pathGroupoids e.t.monoidal) :=
  pullPostIso (atlasInclusion s) (e.o.forgetFiltration jetGroupSplitting
      SurfaceContexts.pathGroupoids e.t.monoidal)

abbrev discreteDiagram :=
  (e.weightedDiagramData (slotIndices (AtlasContexts diskAtlas))).filteredDiagram jetGroupSplitting

abbrev arc : jetSlots diskAtlas ⟶ e.discreteDiagram.postObj (FilteredCat.weightZero _) :=
  (e.weightedDiagramData (slotIndices (AtlasContexts diskAtlas))).includeBase jetGroupSplitting

private lemma exists_comparison :
    ∃ f : e.pulledDiagram diskAtlas_decomposable ⟶ e.discreteDiagram,
      WeakEq f ∧ ho (e.pullBase diskAtlas_decomposable) ≫ ho (downBase f) =
        (jetCospan diskAtlas_decomposable).send ≫ ho e.arc := by
  refine exists_baseComparison e.t jetGroupSplitting (atlasInclusion diskAtlas_decomposable)
    SurfaceContexts.pathGroupoids
    (slotIndices (AtlasContexts diskAtlas))
    (pathGroupoids diskAtlas_decomposable) rfl
    (restrictPaths diskAtlas_decomposable jetGroupSplitting) (fun _ => HEq.rfl)
    (forgetPaths diskAtlas_decomposable) ?_
    (jetCospan diskAtlas_decomposable).send (jetCospan diskAtlas_decomposable).ofBasePhase
  intro i
  have : ((forgetPaths diskAtlas_decomposable).away i).IsEquivalence := forgetPaths_disk i
  exact e.excision.dk ((forgetPaths diskAtlas_decomposable).away i)

def comparison : e.pulledDiagram diskAtlas_decomposable ⟶ e.discreteDiagram := e.exists_comparison.choose

lemma comparison_weakEquiv : WeakEq e.comparison := e.exists_comparison.choose_spec.1

lemma comparison_square :
    ho (e.pullBase diskAtlas_decomposable) ≫ ho (downBase e.comparison) =
      (jetCospan diskAtlas_decomposable).send ≫ ho e.arc :=
  e.exists_comparison.choose_spec.2

end CoefficientModule.SystemWithExcision

end

end OAI.CategoryTheory.GroupoidCoefficients
