import OAI.CategoryTheory.BigradedDG.Morita.BasepointAlgebra
import OAI.CategoryTheory.DG.PointedEndomorphisms
import OAI.Geometry.ExoticSphere.SlotAction.GeometricRealization

/-!
Geometric realizations of slot placements induce the specified maps on vacuum endomorphisms.
-/

/-!
## `GeometricRealization` to vacuum placements

Unary comparison laws give strict mark-preserving agreements on DGA diagrams, read through
`DerivedBimodule.quasiFunctorClass`.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace SlotAction.GeometricRealization

open _root_.CategoryTheory OAI.CategoryTheory.DG OAI.CategoryTheory.BigradedDG.Morita.Pointed
  Skein.EnhancedSewing ContextPresentation
open scoped OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass OAI.CategoryTheory.BigradedDG.Morita

attribute [local instance] asGrammar

variable {C : Type} [LinearGrammar C]
  {F : SplitDiagram (TermContext C) DGCat} {R : PhasedCategories} {h : PhaseMode}
    {M : C → Manifold.Collars.CollaredPiece 2}

variable (k : GeometricRealization F R h M) (r : Pointing F)

lemma intertwinesActions (c) : (k.k c).obj emptyTangle = (r.point ctx⟦c⟧).obj () :=
  (k.vac c).trans (r.distinguishedObj_eq _)

abbrev inducedEndIso (c) : DerivedHom (R.vacuumEnd h (M c)) (r.endAlgebra.obj ctx⟦c⟧) :=
  (k.endomorphismIso c).go _ (k.intertwinesActions r c)

instance (c) : IsIso (k.inducedEndIso r c) :=
  (k.endomorphismIso c).iso _ _

variable {k}
variable {a b : C} {f : (atom a).toInputs ⟶ (atom b).toInputs}
    {hf : Inputs.Total f} {e : Manifold.Collars.OrientedEmbedding (M a).inside (M b).inside}

private abbrev vacuumEndomorphisms (R : PhasedCategories) (h : PhaseMode)
    (M : C → Manifold.Collars.CollaredPiece 2) (c) :=
  atObject (R.emptyBoundaryCategory h (M c)) emptyTangle

private abbrev mapVacuum (k : GeometricRealization F R h M) (r : Pointing F) (c) :=
  PointedFunctor.marked (vacuumEndomorphisms R h M c) (underlyingPointed (r.pointed.obj ctx⟦c⟧))
    (k.k c) (k.intertwinesActions r c)

private abbrev inducedPlacement (R : PhasedCategories) (h : PhaseMode)
    (M : C → Manifold.Collars.CollaredPiece 2)
    (e : Manifold.Collars.OrientedEmbedding (M a).inside (M b).inside) :=
  PointedFunctor.marked (vacuumEndomorphisms R h M a) (vacuumEndomorphisms R h M b)
    (R.unaryPlacementAction h _ _ e).markedMap (R.emptyBoundaryOps.unary_empty ..)

private lemma RepresentsAction.natural_vacuumPlacement (j : k.RepresentsAction a b hf e) :
    mapVacuum k r a ≫ᵥ PointedFunctor.underlyingPointedMap (r.pointed.totalMap (atom a)
        (atom b) hf) =
      inducedPlacement R h M e ≫ᵥ mapVacuum k r b := by
  unfold PointedFunctor.underlyingPointedMap mapVacuum inducedPlacement
  rw [← PointedFunctor.marked_strict, ← PointedFunctor.marked_comp, ← PointedFunctor.marked_comp]
  obtain ⟨_, p, m⟩ := j
  exact PointedFunctor.marked_via p m

omit [LinearGrammar C] in
private theorem inducedPlacement_eval :
    (inducedPlacement R h M e).onBasepointEnd = (R.post h _ _ e).algebraClass := by
  rw [inducedPlacement, PointedFunctor.marked_arrow]
  exact PointedFunctor.onBasepointEnd_of ..

private theorem mapVacuum_eval (c) :
    (mapVacuum k r c).onBasepointEnd = DerivedBimodule.quasiFunctorClass (k.inducedEndIso r c) :=
  ((k.endomorphismIso c).etch _ _).symm

theorem RepresentsAction.inducedEndIso_commutes (j : k.RepresentsAction a b hf e) :
    DerivedBimodule.quasiFunctorClass (k.inducedEndIso r a ≫
        ho (r.endAlgebra.totalMap (atom a) (atom b) hf)) =
      (R.post h _ _ e).algebraClass ≫ₜ DerivedBimodule.quasiFunctorClass (k.inducedEndIso r b) := by
  have eq := congrArg PointedFunctor.onBasepointEnd (j.natural_vacuumPlacement r)
  rw [PointedFunctor.onBasepointEnd_compose, PointedFunctor.onBasepointEnd_compose,
      inducedPlacement_eval, mapVacuum_eval, mapVacuum_eval,
      ← PointedFunctor.algebraClass_endAlg] at eq
  rw [DerivedBimodule.quasiFunctorClass_comp]
  exact eq

theorem RepresentsAction.denote (j : k.RepresentsAction a b hf e) :
    DerivedBimodule.Represents (k.inducedEndIso r a ≫ ho (r.endAlgebra.totalMap (atom a)
          (atom b) hf) ≫ inv (k.inducedEndIso r b))
      (R.post h _ _ e) := by
  rw [DerivedBimodule.Represents, ← Category.assoc, DerivedBimodule.quasiFunctorClass_comp,
      j.inducedEndIso_commutes, OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.assoc, ← DerivedBimodule.quasiFunctorClass_comp,
      IsIso.hom_inv_id, DerivedBimodule.quasiFunctorClass_id, OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.comp_id]

end SlotAction.GeometricRealization

end

end OAI.Geometry.ExoticSphere
