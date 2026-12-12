import OAI.CategoryTheory.BigradedDG.OppositeActions
import OAI.CategoryTheory.DG.DiagramTransport
import OAI.Geometry.Skein.Collar.MarkedStacking
import OAI.Geometry.Skein.Collar.ReflectionAction
import OAI.Geometry.Skein.CupDescent.CospanOperations
import OAI.Geometry.Skein.CupDescent.RealizationTest

/-!
Lifting paired marks through the comparison span identifies their geometric and class evaluations.
-/

namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category OAI.CategoryTheory.DG OAI.Geometry.Skein.EnhancedSewing
  OAI.Geometry.Skein.PhasedTangle OAI.Geometry.Skein.Cylinder OAI.Geometry.Skein.Collar
  OAI.Geometry.Skein.SeamAction

open OAI.CategoryTheory.DG.DGCat OAI.Geometry.Skein.CupDescent
  OAI.Geometry.Skein.CupDescent.RealizationFunctors

namespace Geometry.Skein.CupDescent

variable {I : Type} {h : PhaseMode} {Y : I → Manifold.Collars.OrientedManifold 2}
  {X : UnspacedDiagram h Y}

def pullSpacingTurn (g : (unspacedReflection h Y).obj X ⟶ X) :
    (spacedReflection h Y).obj (pullSpacing.obj X) ⟶ pullSpacing.obj X :=
  SplitDiagram.castHom ((spacedLabelsRS h Y).oppositePull_comm (unspacedLabelsRS h Y)
      (forgetSpacingS h Y) (forgetSpacingR h Y) X) ≫ pullSpacing.map g

end Geometry.Skein.CupDescent
namespace Geometry.Skein.Collar.EquivariantModel

attribute [local instance] DGCat.relativeDK

variable {I : Type} {S : SpatialAlgebra.PhasePair} {R : S.Reflection}
    (M : EquivariantModel R) (h : PhaseMode) (Y : I → Manifold.Collars.OrientedManifold 2)

abbrev familyLabels : SpacedDiagram h Y :=
  (spacedFunctor_tight h Y).pullObj (M.familyDiagram h)

abbrev classLabels : UnspacedDiagram h Y :=
  (normalizedRealization_tight h Y).pullObj (M.classDiagram h)

def reflectFamilyLabels : (spacedReflection h Y).obj (M.familyLabels h Y) ≅ M.familyLabels h Y :=
  PreservesCuts.pullOppositeIso (spacedFunctor_tight h Y).toPreservesCuts (spacedLabelsRS h Y)
    (reflectionFamilyColor h).preservesCuts (spacedFunctorR h Y)
      (asIso (M.reflectFamily h).hom).symm

def reflectClassLabels : (unspacedReflection h Y).obj (M.classLabels h Y) ≅ M.classLabels h Y :=
  PreservesCuts.pullOppositeIso (normalizedRealization_tight h Y).toPreservesCuts
    (unspacedLabelsRS h Y)
    (minus_preservesCuts h) (normalizedRealizationR h Y) (M.reflectionE h)

def toClassLabels : M.familyLabels h Y ⟶ pullSpacing.obj (M.classLabels h Y) :=
  ((spacedFunctor_tight h Y).pull DGCat).map (M.toClasses h) ≫
    pullSpacing.map (((unspacedFunctor_tight h Y).toPreservesCuts.pullIsoObj
      (normalizedRealization_tight h Y).toPreservesCuts (RealizationFunctors.normalizationIso h Y) (M.classDiagram h)).hom)

def normalizationIso :=
  eqToIso (project_realization h Y)

def toSpatialDiagram : M.familyLabels h Y ⟶ realizationDiagram Y (S.globalDiagram h) :=
  ((spacedFunctor_tight h Y).pull DGCat).map (M.toSpatial h) ≫
    (((spacedFunctor_tight h Y).comp (tight_project h)).toPreservesCuts.pullIsoObj
      ((realizeSpacedS h Y).comp (MirrorComparison.contextProjection Y))
      (EquivariantModel.normalizationIso h Y) (HasObjectLabels.labelledDiagram (S.globalDiagram h))).hom

lemma we_toClassLabels : WeakEq (M.toClassLabels h Y) :=
  WeakEq.comp ((spacedFunctor_tight h Y).homotopical_pull DGCat (M.we_toClasses h)) (WeakEq.iso _)

lemma we_toSpatialDiagram : WeakEq (M.toSpatialDiagram h Y) :=
  WeakEq.comp ((spacedFunctor_tight h Y).homotopical_pull DGCat (M.we_toSpatial h)) (WeakEq.iso _)

lemma reflectFamilyLabels_comp (x) :
    (M.reflectFamilyLabels h Y).hom.app x ≫ (M.reflectFamily h).component
      ((spacedFunctor h Y).obj x) =
      opp.map ((M.familyDiagram h).map (Active.iso ((spacedFunctorR h Y).hom.app x))) :=
  PreservesCuts.transportOpposite_back (asIso (M.reflectFamily h).hom).symm
    ((spacedFunctor h Y).obj x)
    (opp.map ((M.familyDiagram h).map (Active.iso ((spacedFunctorR h Y).hom.app x))))

lemma classLabels_mirror (x) :
    (M.reflectClassLabels h Y).hom.app x ≫ (M.reflectionE h).inv.app
      ((normalizedRealization h Y).obj x) =
      opp.map ((M.classDiagram h).map (Active.iso ((normalizedRealizationR h Y).hom.app x))) :=
  PreservesCuts.transportOpposite_back (M.reflectionE h) ((normalizedRealization h Y).obj x)
    (opp.map ((M.classDiagram h).map (Active.iso ((normalizedRealizationR h Y).hom.app x))))

lemma realizedReflection_comp_mirror (x) :
    (realizedReflection Y (R.mirror h)).app x ≫ (R.mirror h).image.component
        ((IndexedBoundary.directOperationFunctor h Y).obj ((realizeSpaced h Y).obj x)) =
      opp.map ((HasObjectLabels.labelledDiagram (S.globalDiagram h)).map (Active.iso
        ((IndexedBoundary.directReversal h Y).inv.app ((realizeSpaced h Y).obj x)))) :=
  PreservesCuts.transportOpposite_back (asIso (R.mirror h).image.hom).symm _
    (opp.map ((HasObjectLabels.labelledDiagram (S.globalDiagram h)).map (Active.iso
        ((IndexedBoundary.directReversal h Y).inv.app ((realizeSpaced h Y).obj x)))))

private lemma adjust {C : Type*} [Category* C] {x y z w : C} (e : x = z) (v : y = w)
    {f : x ⟶ y} {g : z ⟶ w} (h : HEq f g) :
    f ≫ eqToHom v = eqToHom e ≫ g := by cases e; cases v; cases h; simp

lemma normalizationIso_square (x) :
    (project h).map ((spacedFunctorR h Y).hom.app x) ≫
        (SpatialAlgebra.minus h).map ((EquivariantModel.normalizationIso h Y).hom.app x) =
      (EquivariantModel.normalizationIso h Y).hom.app ((reflectSpaced h Y).obj x) ≫
        (IndexedBoundary.directReversal h Y).inv.app ((realizeSpaced h Y).obj x) := by
  unfold EquivariantModel.normalizationIso
  dsimp only [eqToIso]
  rw [eqToHom_app, eqToHom_map, eqToHom_app]
  exact adjust _ _ (normalR h Y x)

theorem toSpatialDiagram_square :
    (M.reflectFamilyLabels h Y).hom ≫ M.toSpatialDiagram h Y =
      (spacedReflection h Y).map (M.toSpatialDiagram h Y) ≫ realizedReflection Y (R.mirror h) := by
  refine SplitDiagram.Hom.ext (funext fun x => ?_)
  have hr :=
    PreservesCuts.transportOpposite_natural (r := (SpatialAlgebra.tight_minus h).toPreservesCuts)
    (R.mirror h).image.hom (Active.iso ((EquivariantModel.normalizationIso h Y).hom.app x))
    (M.toSpatial_mirror h ((spacedFunctor h Y).obj x))
  have e := PreservesCuts.transportOpposite_square (M.toSpatial h) _ _
    (Active.iso ((EquivariantModel.normalizationIso h Y).hom.app ((reflectSpaced h Y).obj x))) _
    (M.reflectFamilyLabels_comp h Y x) (realizedReflection_comp_mirror (R := R) h Y x)
    (SplitDiagram.app_iso (f := (R.mirror h).image.hom) _)
    hr (normalizationIso_square h Y x)
  exact e

private lemma dune_square (x) :
    let y := (forgetSpacing h Y).obj x
    (forgetGeometry h).map ((spacedFunctorR h Y).hom.app x) ≫
      (minus h).raw.map ((RealizationFunctors.normalizationIso h Y).hom.app y) ≫
      ((minus h).raw.obj ((normalizedRealization h Y).obj y)).toNormalized =
    (RealizationFunctors.normalizationIso h Y).hom.app ((reflectUnspaced h Y).obj y) ≫
      (normalizedRealizationR h Y).hom.app y := by
  rw [erase_reflection]
  exact (normalizationIsoR ..).symm

theorem toClassLabels_square :
    (M.reflectFamilyLabels h Y).hom ≫ M.toClassLabels h Y =
      (spacedReflection h Y).map (M.toClassLabels h Y) ≫ pullSpacingTurn
        (M.reflectClassLabels h Y).hom := by
  refine SplitDiagram.Hom.ext (funext fun x => ?_)
  let y := (forgetSpacing h Y).obj x
  have h₁ := PreservesCuts.transportOpposite_natural (r := (reflection h).preservesCuts)
    (M.reflectClasses h).hom (Active.iso ((RealizationFunctors.normalizationIso h Y).hom.app y))
    (M.toClasses_mirror h ((spacedFunctor h Y).obj x))
  have hr := PreservesCuts.transportOpposite_post _ h₁ _
    (Reflection.normalize_inv (M.reflectClasses h) ((normalizedRealization h Y).obj y))
  have e := PreservesCuts.transportOpposite_square (M.toClasses h) _ _
    (Active.iso ((RealizationFunctors.normalizationIso h Y).hom.app ((reflectUnspaced h Y).obj y))) _
    (M.reflectFamilyLabels_comp h Y x) (M.classLabels_mirror h Y y)
    (SplitDiagram.app_iso (f := (M.reflectionE h).inv) _)
    hr (dune_square h Y x)
  exact e

end Geometry.Skein.Collar.EquivariantModel

end

end OAI

namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category OAI.CategoryTheory.DG OAI.Geometry.Skein.EnhancedSewing
  OAI.Geometry.Skein.PhasedTangle OAI.Geometry.Skein.Cylinder OAI.Geometry.Skein.Collar
  OAI.Geometry.Skein.SeamAction

open OAI.CategoryTheory.DG.DGCat

namespace Geometry.Skein.Collar.EquivariantModel
open CupDescent CupDescent.RealizationFunctors CupDescent.PointedCospan ComparisonSpan
  SpatialAlgebra

variable {I : Type} {S : PhasePair} {R : S.Reflection}
    (M : EquivariantModel R) {h : PhaseMode} (Y : I → Manifold.Collars.OrientedManifold 2)
    (i : I) (s : PathColor.SingleEdge (SurfacePoints h (Y i)))

abbrev localizedFiber := (cospan Y i s).evalDiagram (M.familyLabels h Y)

def comparisonMap :
    ((M.comparisonSpan h).closedFiber (PointedCospan.middle Y i s)).toCategory ⟶
      (M.localizedFiber Y i s).tgt :=
  (M.comparisonSpan h).includeClosedFiber _ ≫ (M.familyDiagram h).transport (up_target Y i s)

lemma comparisonMap_seed :
    (M.comparisonMap Y i s).obj (MarkedObject.identityObject (M.classDiagram h)
        s.tgt).closedExpression = (M.localizedFiber Y i s).basepoint :=
  ((M.familyDiagram h).transport_nullary (up_base Y i s) (up_target Y i s)
    ((constantFamily_unit_preservesCuts h).blank _ (ComparisonSpan.isEmpty_vacuum h))
    ((spacedFunctor_tight h Y).blank _ (cospan Y i s).emptyBase) (up_unitMap Y i s)).symm

variable (x : MarkedObject (M.classDiagram h) (left Y i s))
  (y : MarkedObject (M.classDiagram h) (right Y i s))

def chosenPoint : (M.localizedFiber Y i s).src.Obj :=
  ((M.familyDiagram h).transport (up_source Y i s)).obj ((M.comparisonSpan h).doubleClosedLabel
      (x.closedExpression, y.closedExpression))

lemma comparisonMap_join :
    (M.comparisonMap Y i s).obj (x.join y .half).closedExpression =
      (M.localizedFiber Y i s).arrow.obj (M.chosenPoint Y i s x y) :=
  ((M.familyDiagram h).transport_map (up_source Y i s) (up_target Y i s)
    ((constantFamily_unit_preservesCuts h).active (stackCylinders Y i s).active)
    ((spacedFunctor_tight h Y).active (cospan Y i s).active) (up_concatMap Y i s)
    ((M.comparisonSpan h).doubleClosedLabel_act (stackCylinders Y i s) (x.closedExpression, y.closedExpression))).symm

lemma chosenPoint_peel :
    ((M.familyLabels h Y).split (cuts Y i s)).obj (M.chosenPoint Y i s x y) =
      ( ((M.familyDiagram h).transport (up_right Y i s)).obj
          ((M.comparisonSpan h).closedLabel y.closedExpression),
        ((M.familyDiagram h).transport (up_left Y i s)).obj ((M.comparisonSpan h).closedLabel x.closedExpression) ) :=
  (M.familyDiagram h).transport_splitAt (up_source Y i s) (up_left Y i s) (up_right Y i s)
    ((constantFamily_unit_preservesCuts h).cuts (splitPair _ _).cuts)
    ((spacedFunctor_tight h Y).cuts (cuts Y i s)) (up_toLeft Y i s) (up_toRight Y i s)
    ((M.comparisonSpan h).doubleClosedLabel_peel (x.closedExpression, y.closedExpression))

lemma chosenPoint_activePlacement (e : y.closedExpression =
      cylinderReverse _ _ x.closedExpression) :
    let b := ((M.familyLabels h Y).split (cuts Y i s)).obj (M.chosenPoint Y i s x y)
    ((M.reflectFamilyLabels h Y).hom.app (positiveObj Y i s)).obj b.2 = b.1 := by
  rw [M.chosenPoint_peel]
  refine (M.familyDiagram h).transport_involution (M.reflectFamily h)
    (up_left Y i s) (up_right Y i s)
    ((constantFamily_unit_preservesCuts h).active (PhaseChange.minus.pinch_active (right Y i s)))
    ((constantFamily_unit_preservesCuts h).projects (PhaseChange.minus.pinch_projects _))
    ((constantFamily_unit_preservesCuts h).active (PointedCospan.reverseCylinder Y i s).unaryExpression.active) _
    (map_reverseCylinder Y i s) (M.reflectFamilyLabels_comp h Y (positiveObj Y i s)) ?_
  refine ((M.comparisonSpan h).closedLabel_act (PointedCospan.reverseCylinder Y i s).unaryExpression
      x.closedExpression).trans
    ((congrArg (M.comparisonSpan h).closedLabel ?_).trans (M.reflectPoint_imprint (right Y i s) y.closedExpression).symm)
  rw [UnaryEmbedding.unaryExpression_act, e]
  exact (cylinderReverse_switched _ _ x.closedExpression).symm

private theorem to_classLabels {a : TotalContext (FamilyColor h)} (b : SpacedLabels h Y)
    (e : a = (spacedFunctor h Y).obj b)
    (p : (forgetGeometry h).obj a = (normalizedRealization h Y).obj ((forgetSpacing h Y).obj b)) :
    (M.familyDiagram h).transport e ≫ (M.toClassLabels h Y).app b =
      (M.toClasses h).app a ≫ (M.classDiagram h).transport p :=
  (M.familyDiagram h).transport_app (M.toClasses h) e
    (emitActive ((forgetGeometry h).obj ((spacedFunctor h Y).obj b)))
    (emitProjects _) p

lemma comparisonMap_classLabels :
    M.comparisonMap Y i s ≫ (M.toClassLabels h Y).app (cospan Y i s).tgt =
      (M.comparisonSpan h).toClasses _ := by
  rw [comparisonMap, assoc, M.to_classLabels Y _ _ rfl, toClasses_eq]
  rfl

lemma chosenPoint_classLabels :
    ((M.toClassLabels h Y).app (cospan Y i s).src).obj (M.chosenPoint Y i s x y) =
      x.both y :=
  (DGCat.obj_congr (M.to_classLabels Y _ (up_source Y i s) rfl)
    ((M.comparisonSpan h).doubleClosedLabel (x.closedExpression, y.closedExpression))).trans
    (SplitDiagram.nullaryObject_natural (M.comparisonSpan h).classComparison
        (ComparisonSpan.isEmpty_vacuum h) (geometricPair x.closedExpression y.closedExpression))

end Geometry.Skein.Collar.EquivariantModel

end

end OAI

namespace OAI.Geometry.Skein.Collar

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category OAI.CategoryTheory.DG EnhancedSewing PhasedTangle Cylinder
  Collar SeamAction

open OAI.CategoryTheory.DG.DGCat SpatialAlgebra
open MirrorComparison

namespace ComparisonSpan

variable {h : PhaseMode} (F : GlobalDiagram h)
  {E : SplitDiagram (TermContext (BoundaryColor h)) DGCat}

private lemma actual_sample {N : Manifold.Collars.CollaredPiece 2} (a : Background h N)
    (t : Topology.Prism.unit) :
    toVertexFiber F a ≫ sample F (vertex a) t = 𝟙 _ := by
  rw [← cancel_mono (toVertexFiber F a), assoc]
  erw [sample_enter]
  have e : Topology.Prism.const Topology.Prism.unit t = 𝟙 _ :=
    Topology.Prism.ext fun _ => Topology.Prism.unit_eq ..
  let H : (Topology.Prism.unit ⟶ Topology.Prism.unit) →
      ((SpatialAlgebra.fiber F (vertex a)).toCategory ⟶ (SpatialAlgebra.fiber F (vertex a)).toCategory) := fiberPull F (vertex a)
  have v : fiberPull F (vertex a) (Topology.Prism.const Topology.Prism.unit t) = 𝟙 _ :=
    (congrArg H e).trans (fiberPull_id ..)
  rw [id_comp]
  erw [v, comp_id]

abbrev liftedExpressionHead {N : Manifold.Collars.CollaredPiece 2} (a : Background h N)
    (t : Topology.Prism.unit) :=
  singletonHead F (vertex a) ≫ sample F (vertex a) t

private lemma liftedExpression_passage (s : PhasedSite h) (t : Topology.Prism.unit) :
    includeGeometricFiber F s ≫ liftedExpressionHead F (site s) t = enterPhasedFiber F s := by
  have l (c : SpatialAlgebra.Color (allSignatures h) Topology.Prism.unit) :
      enterFiber F c ≫ singletonHead F c = 𝟙 _ := by
    rw [← cancel_mono (enterFiber F c), assoc, singletonHead_enter, id_comp, comp_id]
  rw [includeGeometricFiber, assoc, assoc, liftedExpressionHead, ← assoc (enterFiber _ _), l,
      id_comp, actual_sample, comp_id]

private lemma transport_eval (a : BoundaryColor h) {b : Background h a.site.piece}
    (e : a.background = b)
    (p : (projectAtUnit h).obj (geometricContext ctx⟦a⟧) = SpatialAlgebra.singleton (vertex b))
      (t : Topology.Prism.unit) :
    (labelledDiagram F).transport p ≫ liftedExpressionHead F b t =
      (labelledDiagram F).map (representative_active a) ≫ liftedExpressionHead F a.background t ≫
        CategoryTheory.BigradedDG.MarkedRepresentation.reindex F e := by
  cases e
  erw [(labelledDiagram F).transport_proj p (representative_active a) (representative_projects a)]
  rfl

variable {F} (S : Collar.ComparisonSpan F E)

theorem toGeometric_liftedExpression (a : BoundaryColor h) {b : Background h a.site.piece}
    (e : a.background = b)
    (p : (projectAtUnit h).obj (geometricContext ctx⟦a⟧) = SpatialAlgebra.singleton (vertex b))
      (t : Topology.Prism.unit) :
    S.includeClosedFiber a ≫ (S.spatialComparison.app _ ≫ (labelledDiagram F).transport p) ≫
      liftedExpressionHead F b t =
      S.toGeometric a ≫ enterPhasedFiber F a.site ≫
        CategoryTheory.BigradedDG.MarkedRepresentation.reindex F e := by
  erw [assoc, transport_eval F a e p t, ← toGeometric_passage_assoc]
  rw [← assoc (includeGeometricFiber F _), liftedExpression_passage]

theorem transport_eval_label {n : ℕ} {c d : Fin n → SpatialAlgebra.Color
      (allSignatures h) Topology.Prism.unit}
    (e : Index.atCell (TermContext.mk n c) = Index.atCell (TermContext.mk n d))
    (a : ObjectTuple (Index.atCell (TermContext.mk n c))) (j : Fin n) (t : Topology.Prism.unit) :
    HEq ((((labelledDiagram F).transport e).obj a j).get t) ((a j).get t) := by
  have v : c = d := by
    injection e with v₁ v₂
    injection v₂
  cases v
  rfl

variable {a b : BoundaryColor h}

lemma duo_name (x : MarkedObject E a) (y : MarkedObject E b) (t : Topology.Prism.unit) :
    let n :=
      (S.spatialComparison.app _).obj (S.doubleClosedLabel (x.closedExpression, y.closedExpression))
    ((n (0 : Fin 2)).get t = decoratedTangle x.wire) ∧ ((n (1 : Fin 2)).get t =
        decoratedTangle y.wire) := by
  erw [doubleClosedLabel, SplitDiagram.nullaryObject_natural]
  constructor
  · rw [← x.wire_eq]
    exact Expression.operation_act (ι := Fin 0) x.closedExpression t _
  · rw [← y.wire_eq]
    exact Expression.operation_act (ι := Fin 0) y.closedExpression t _

end ComparisonSpan

namespace EquivariantModel
open CupDescent CupDescent.RealizationFunctors CupDescent.PointedCospan ComparisonSpan
  SpatialAlgebra

variable {I : Type} {S : PhasePair} {R : S.Reflection}
    (M : EquivariantModel R) {h : PhaseMode} (Y : I → Manifold.Collars.OrientedManifold 2)
    (i : I) (s : PathColor.SingleEdge (SurfacePoints h (Y i)))

open MirrorComparison MirrorComparison.ReversalTest

private abbrev foot (b : SpacedLabels h Y) :=
  (IndexedBoundary.directOperationFunctor h Y).obj ((realizeSpaced h Y).obj b)

private lemma seam {a : TotalContext (FamilyColor h)} {b : SpacedLabels h Y}
    (e : a = (spacedFunctor h Y).obj b) :
    (project h).obj a = foot Y b := by
  cases e
  exact CategoryTheory.Functor.congr_obj (project_realization h Y) b

private lemma is_proj (b : SpacedLabels h Y) :
    Projects ((EquivariantModel.normalizationIso h Y).hom.app b) := by
  dsimp only [EquivariantModel.normalizationIso, eqToIso]
  rw [eqToHom_app]
  exact (show ∀ {x y : Index (allSignatures h)} (e : x = y), Projects (eqToHom e)
    from fun e => by cases e; exact proj_id _) _

set_option maxHeartbeats 600000 in
private lemma transport_toSpatial {a : TotalContext (FamilyColor h)} {b : SpacedLabels h Y}
    (e : a = (spacedFunctor h Y).obj b) :
    (M.familyDiagram h).transport e ≫ (M.toSpatialDiagram h Y).app b =
      (M.toSpatial h).app a ≫ (labelledDiagram (S.globalDiagram h)).transport (seam Y e) :=
  (M.familyDiagram h).transport_app (M.toSpatial h) e (Active.iso _) (is_proj Y b) (seam Y e)

private lemma delayed {A B C D E : DGCat}
    (l : A ⟶ B) (j : B ⟶ C) (k : C ⟶ D) (m : D ⟶ E)
    {u : B ⟶ D} {v : A ⟶ E}
    (p : j ≫ k = u) (q : l ≫ u ≫ m = v) :
    (l ≫ j) ≫ k ≫ (𝟙 D ≫ m) = v := by
  rw [id_comp, assoc, ← assoc j, p, q]

lemma comparisonMap_evaluatePair (t : Topology.Prism.unit) :
    M.comparisonMap Y i s ≫ (M.toSpatialDiagram h Y).app (cospan Y i s).tgt ≫
      evaluatePair (color Y i s) (𝟙 (framedDiagram _ (S.globalDiagram h))) t =
      (M.comparisonSpan h).toGeometric _ ≫ CategoryTheory.BigradedDG.MarkedRepresentation.enter R
        s.tgt s.tgt :=
  delayed ((M.comparisonSpan h).includeClosedFiber _) _ _ _
    (M.transport_toSpatial Y (up_target Y i s))
    ((M.comparisonSpan h).toGeometric_liftedExpression (PointedCospan.middle Y i s)
        (b := (label s.tgt s.tgt).signature)
      (label_signature s.tgt s.tgt).symm (seam Y (up_target Y i s)) t)

variable (x : MarkedObject (M.classDiagram h) (left Y i s))
  (y : MarkedObject (M.classDiagram h) (right Y i s))

def spatialMark :
    ((dualityData Y i s).representableTest (framedDiagram Y (S.globalDiagram h))).src.Obj :=
  ((M.toSpatialDiagram h Y).app (cospan Y i s).src).obj (M.chosenPoint Y i s x y)

private lemma decoratedTangle_wire_heq_configuration {F : SplitDiagram (TermContext (BoundaryColor h)) DGCat}
    {D : Manifold.Collars.OrientedManifold 2} {p q : SurfacePoints h D}
      (x : MarkedObject F (intervalColor p q)) :
    HEq (decoratedTangle x.wire) x.configuration := by
  have r {a b : Background h D.cylinder} (e : a = b) (z : DecoratedTangle a) :
      HEq z (z.retag e) := by
    cases e; rfl
  exact r (label_signature p q).symm (decoratedTangle x.wire)

lemma spatialMark_endpoints (t : Topology.Prism.unit) :
    (dualityData Y i s).actualBack (𝟙 _) (M.spatialMark Y i s x y) t = x.configuration ∧
      (dualityData Y i s).actualFront (𝟙 _) (M.spatialMark Y i s x y) t = y.configuration := by
  have e := seam Y (up_source Y i s)
  let n :=
    ((M.comparisonSpan h).spatialComparison.app _).obj ((M.comparisonSpan h).doubleClosedLabel
        (x.closedExpression, y.closedExpression))
  have k : M.spatialMark Y i s x y = ((labelledDiagram (S.globalDiagram h)).transport e).obj n :=
    DGCat.obj_congr (M.transport_toSpatial Y (up_source Y i s)) _
  obtain ⟨l, r⟩ := (M.comparisonSpan h).duo_name x y t
  rw [k]
  exact ⟨eq_of_heq ((transport_eval_label (F := S.globalDiagram h) (n := 2) e n 0 t).trans
    ((heq_of_eq l).trans (decoratedTangle_wire_heq_configuration x))),
    eq_of_heq ((transport_eval_label (F := S.globalDiagram h) (n := 2) e n 1 t).trans
    ((heq_of_eq r).trans (decoratedTangle_wire_heq_configuration y)))⟩

lemma spatialMark_kindled (e : y.wire = labelOperations.bar x.wire) :
    (dualityData Y i s).MirrorPair (𝟙 _) (M.spatialMark Y i s x y) := by
  intro t
  obtain ⟨l, r⟩ := M.spatialMark_endpoints Y i s x y t
  rw [l, r, MarkedObject.configuration_bar e]

end EquivariantModel

end

end OAI.Geometry.Skein.Collar
