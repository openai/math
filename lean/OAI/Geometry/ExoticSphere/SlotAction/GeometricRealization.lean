import OAI.CategoryTheory.BigradedDG.Morita.BasepointSplitting
import OAI.CategoryTheory.DG.DerivedBimodule.MarkedClass
import OAI.CategoryTheory.DG.HasObjectLabels
import OAI.CategoryTheory.DG.MarkedTensor
import OAI.Geometry.ExoticSphere.SlotAction.PlacementSquare
import OAI.Geometry.Skein.EnhancedSewing.ForgettingPhases

/-!
Singleton comparisons identify the endomorphisms of the vacuum with the corresponding geometric
action.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false

namespace SlotAction

open OAI.CategoryTheory.DG _root_.CategoryTheory MonoidalCategory
open Skein.EnhancedSewing

attribute [local instance] asGrammar

structure EndomorphismIso {S T : MarkedDG} (k : S ⟶ T) (x : S.Obj) where
  go (y : T.Obj) (h : k.obj x = y) : DerivedHom (S.dg.endAlgebra x) (T.dg.endAlgebra y)
  iso (y h) : IsIso (go y h)
  etch (y h) : DerivedBimodule.quasiFunctorClass (go y h) =
    (CategoryTheory.BigradedDG.Morita.Pointed.PointedFunctor.marked (CategoryTheory.BigradedDG.Morita.Pointed.atObject S.dg x) (CategoryTheory.BigradedDG.Morita.Pointed.atObject T.dg y) k h).onBasepointEnd

attribute [instance] EndomorphismIso.iso

variable {C : Type} [LinearGrammar C]

structure GeometricRealization (F : SplitDiagram (TermContext C) DGCat) (R : PhasedCategories)
    (h : PhaseMode)
    (M : C → Manifold.Collars.CollaredPiece 2) where
  k (c : C) : (R.emptyBoundaryCategory h (M c)).indexed ⟶ (F.obj ctx⟦c⟧).marked
  dk (c) : MarkedDG.DKEquivalence (k c)
  vac (c) : (k c).obj emptyTangle = F.distinguishedObj ctx⟦c⟧
  endomorphismIso (c) : EndomorphismIso (k c) emptyTangle

namespace GeometricRealization

variable {F : SplitDiagram (TermContext C) DGCat} {R : PhasedCategories} {h : PhaseMode}
  {M : C → Manifold.Collars.CollaredPiece 2}
variable (k : GeometricRealization F R h M)
open ContextPresentation

abbrev label (c) :=
  (k.endomorphismIso c).go _ (k.vac c)

def RepresentsAction (a b : C) {f : (atom a).toInputs ⟶ (atom b).toInputs}
    (hf : Inputs.Total f) (e : Manifold.Collars.OrientedEmbedding (M a).inside (M b).inside) :
      Prop :=
  ∃ t, MarkedDG.Comparison
    (k.k a ≫ MarkedDG.strict (F.totalMap (atom a) (atom b) hf))
    ((R.unaryPlacementAction h (M a) (M b) e).markedMap ≫ k.k b)
    t ∧ t emptyTangle = 1

def Pair (a b c : C) {f : ((atom a).sum (atom b)).toInputs ⟶ (atom c).toInputs}
    (hf : Inputs.Total f) (e : Skein.TangleCategory.SplitPlace (M a).inside (M b).inside
        (M c).inside) : Prop :=
  ∃ i, i ≫ MarkedDG.strict (F.split ((atom a).cuts (atom b))) =
      k.k a ⊗ₘ k.k b ∧
    i.obj (emptyTangle, emptyTangle) = F.distinguishedObj _ ∧
    ∃ t, MarkedDG.Comparison (i ≫ MarkedDG.strict (F.totalMap ((atom a).sum (atom b)) (atom c) hf))
      ((R.binaryOp (R.emptyBoundaryOps.binaryOp h _ _ _ e)).markedMap ≫ k.k c)
      t ∧ t (emptyTangle, emptyTangle) = 1

def CompatibleTransformation {G : SplitDiagram (TermContext C) DGCat}
    (i : GeometricRealization F R .lifted M)
    (j : GeometricRealization G R .bare M)
    (D : PhaseErasure R) (p : F ⟶ G) : Prop :=
  ∀ c, ∃ t, MarkedDG.Comparison
    (i.k c ≫ MarkedDG.strict (p.app ctx⟦c⟧))
    ((D.forgetPhase _).markedMap ≫ j.k c)
    t ∧ t emptyTangle = 1

variable {D : Type} [LinearGrammar D] {p : D → C}

abbrev changeOfColors (r : ChangeOfColors p) :
    GeometricRealization (r.rename.preservesSlots.toPreservesCuts.pullObj F) R h (M ∘ p) where
  k c := k.k (p c)
  dk c := k.dk (p c)
  vac c := (k.vac (p c)).trans
    (SplitDiagram.distinguishedObj_pull r.rename.preservesSlots.toPreservesCuts F ctx⟦c⟧).symm
  endomorphismIso c := k.endomorphismIso (p c)

abbrev signedColor {F : SplitDiagram (TermContext Color) DGCat}
    {M : Color → Manifold.Collars.CollaredPiece 2}
    (k : GeometricRealization F R h M) : GeometricRealization (GluingSquare.signedColor F) R h
      (M ∘ VertexColor.color) :=
  k.changeOfColors GluingSquare.changeOfColors

end GeometricRealization
end SlotAction

end

end OAI.Geometry.ExoticSphere
