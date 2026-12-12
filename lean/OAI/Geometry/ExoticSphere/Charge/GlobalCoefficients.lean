import OAI.Geometry.ExoticSphere.Charge.SeamCoefficients
import OAI.Geometry.ExoticSphere.Holonomy.SurfaceDiagram
import OAI.Geometry.ExoticSphere.SlotAction.LocalizedSystem
import OAI.Geometry.Skein.Collar.VacuumEvaluation

/-!
Comparisons of chamber contexts identify the actions of shear and turn on global coefficients.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section
namespace Charge.CollarCoefficients

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open _root_.CategoryTheory Category Opposite
open Decomposition BigradedTrace CollarSlots Holonomy SlotAction OAI.CategoryTheory.DG Skein.Collar
  Skein.EnhancedSewing

variable {r : HeightSplitting} {p : SeamDecomposition r} {O : WestComplement p}
variable (W : SlotAtlas O) (P : SeamCoefficients O)

section

abbrev emptyContext : SeamContexts W := ⟨op Topology.Prism.unit, TermContext.nil⟩

lemma emptyContext_blank : IsEmpty (Slot (emptyContext W)) :=
  inferInstanceAs (IsEmpty (Fin 0))

variable {W} {x : TermContext HandleColors} {c : HandleColors} {Q : Topology.Prism}

def nullaryOp (W : SlotAtlas O) (Q : Topology.Prism) (x) (c) :
    LiftedExpression (chamberRename W) Q x c :=
  let t := LinearGrammar.vac (inputs x) c
  let s := (chamberRename W).term t
  ⟨t, ExpressionFamily.const Q s.chosenPlacement, (PlacementClass.erase_raw s).symm⟩

lemma vacuum_family [IsEmpty x.Pos] (t : LiftedExpression (chamberRename W) Q x c) (z : Q) :
    Expression.Vacuum (t.realization.expressionAt z) := by
  obtain ⟨_, e, _⟩ := raw t z
  rw [e]
  exact .placement_empty _

lemma eq_nullaryOp [IsEmpty x.Pos] (t : LiftedExpression (chamberRename W) Q x c) :
    t = nullaryOp W Q x c :=
  LiftedExpression.ext
    ((LinearGrammar.used_empty (x := inputs x) t.term).mp (Set.ext fun i => isEmptyElim i))
    (ExpressionFamily.ext fun z => (vacuum_family t z).unique (vacuum_family _ z))

def fromEmpty (y : SeamContexts W) : emptyContext W ⟶ y :=
  ⟨(Topology.Prism.const _ Topology.Prism.unit.point).op, fun _ => nullaryOp W _ _ _,
    by intro _ _ i; exact Fin.elim0 i⟩

lemma eq_fromEmpty (y : SeamContexts W) (f : emptyContext W ⟶ y) :
    f = fromEmpty y := by
  obtain ⟨k, f⟩ := f
  have e : k = (Topology.Prism.const _ Topology.Prism.unit.point).op :=
    Quiver.Hom.unop_inj (Topology.Prism.ext fun _ => Topology.Prism.unit_eq ..)
  subst k
  have e : f = (fromEmpty y).fiber := by
    apply TermContext.hom_ext
    intro i
    exact @eq_nullaryOp _ _ _ _ _ _ _ (inferInstanceAs (IsEmpty (Fin 0))) (f.term i)
  subst f
  rfl

theorem has_initial_nullary : HasInitialNullary (SeamContexts W) :=
  .of_unique_hom (emptyContext_blank W) fromEmpty eq_fromEmpty

end

attribute [local instance] has_initial_nullary

abbrev scaleInc : SubstitutionMap inc :=
  VertexColor.rename _ _

abbrev inclusion := scaleInc.functor ⋙ GluingSquare.rename.functor

abbrev phasedDiagram := inclusion ⋙ (W.rename .lifted).functor

abbrev underlyingFunctor := CollarCoefficients.forget W ⋙ phasedDiagram W

abbrev syntaxMap := (PullbackColor.realizeSubstitutionMap (chamberRename W)).totalMap

lemma syntaxMap_erase :
    syntaxMap W ⋙ forgetGeometry .lifted = underlyingFunctor W := by
  rw [syntaxMap, PullbackColor.square]
  unfold underlyingFunctor phasedDiagram inclusion CollarCoefficients.forget SubstitutionMap.functor
  simp only [TermContext.normalization_eq_id]
  rfl

abbrev ChamberContexts := TotalContext (FamilyColor .lifted)

abbrev chamberFunctorObj (x : SeamContexts W) : ChamberContexts :=
  ⟨x.base, ((underlyingFunctor W).obj x).post FamilyColor.mk⟩

lemma chamberFunctor_obj (x : SeamContexts W) :
    chamberFunctorObj W x = (syntaxMap W).obj x := by
  rw [chamberFunctorObj, ← syntaxMap_erase]
  rfl

def chamberFunctor : SeamContexts W ⥤ ChamberContexts where
  obj := chamberFunctorObj W
  map {x y} f := eqToHom (chamberFunctor_obj W x) ≫ (syntaxMap W).map f ≫ eqToHom (chamberFunctor_obj W y).symm
  map_id := by intros; simp
  map_comp := by intros; simp

lemma chamberFunctor_syntaxMap : chamberFunctor W = syntaxMap W :=
  CategoryTheory.Functor.ext (chamberFunctor_obj W) fun _ _ _ => rfl

lemma chamberFunctor_contextMap : PreservesCuts (chamberFunctor W) := by
  rw [chamberFunctor_syntaxMap]
  exact (PullbackColor.realizeSubstitutionMap (chamberRename W)).strictOnSlots.preservesSlots.toPreservesCuts

lemma chamberFunctor_erase : chamberFunctor W ⋙ forgetGeometry .lifted = underlyingFunctor W := by
  rw [chamberFunctor_syntaxMap, syntaxMap_erase]

lemma chamberFunctor_title :
    chamberFunctor W ⋙ project .lifted = atlasFunctor W P ⋙ AtlasContexts.surfaceDiagram
      P.atlas.withDisk .lifted := by
  rw [chamberFunctor_syntaxMap]
  exact projection_square W P

section
open Skein.Collar.EquivariantModel Skein.Collar.ComparisonSpan

lemma film_eq_tap {a : BoundaryColor .lifted}
    (t : Placement ctx⟦⟧.color a)
    (s : ClosedExpression a) (e : t.expression.erase = s.erase) :
    s = t.expression := by
  obtain ⟨p, rfl, _⟩ := (Expression.erase_eq.mp e).matching
  let u : Placement ctx⟦⟧.color a := ⟨t.used, p⟩
  exact (Expression.Vacuum.placement_empty (ι := Fin 0) u).unique
    (Expression.Vacuum.placement_empty (ι := Fin 0) t)

abbrev unphasedIndex (x : TermContext (BoundaryColor .lifted)) :=
  (atUnit .lifted).obj (geometricContext x)

lemma booth_eq_tap {a : BoundaryColor .lifted}
    (t : Placement ctx⟦⟧.color a)
    (f : unphasedIndex ctx⟦⟧ ⟶ unphasedIndex ctx⟦a⟧)
    (e : ((forgetGeometry .lifted).map f).term (0 : Fin 1) = t.expression.erase) :
    f = (atUnit .lifted).map (geometricArrow t.expression) := by
  refine Grothendieck.Hom.ext
    (Quiver.Hom.unop_inj (Topology.Prism.ext fun _ => Topology.Prism.unit_eq ..)) ?_
  erw [eqToHom_refl, id_comp]
  apply TermContext.hom_ext
  intro i
  obtain rfl : i = (0 : Fin 1) := Fin.eq_zero _
  apply ExpressionFamily.ext
  intro z
  exact film_eq_tap t _ (e.symm.trans (ExpressionFamily.erase_at _ _).symm)

lemma chamberFunctor_fromEmpty (c : HandleColors) :
    (chamberFunctor W).map (fromEmpty (singletonSite W c)) =
      (atUnit .lifted).map (geometricArrow (vacuumExpr W .lifted (code c))) := by
  let f : ctx⟦⟧ ⟶ ctx⟦code c⟧ :=
    (CollarCoefficients.forget W ⋙ inclusion).map (fromEmpty (singletonSite W c))
  have e : (forgetGeometry .lifted).map ((chamberFunctor W).map (fromEmpty (singletonSite W c))) =
      (W.rename .lifted).functor.map f := by
    refine (CategoryTheory.Functor.congr_hom (chamberFunctor_erase W)
        (fromEmpty (singletonSite W c))).trans ?_
    erw [eqToHom_refl, id_comp, eqToHom_refl, comp_id]
    rfl
  refine booth_eq_tap (Placement.vac _ _ rfl) _ ?_
  rw [e, LinearGrammar.eq_vacuumMap f]
  exact vacuumTuple_term W _ ctx⟦code c⟧ (0 : Fin 1) (vacuumExpr_vacuum W _ _)

end

attribute [local instance] DGCat.relativeDK

section
variable {I J K : Type*} [Category* I] [Category* J] [Category* K]
  [HasProjections I] [HasProjections J] [HasProjections K]
  {u : I ⥤ J} {v : J ⥤ K} {w : I ⥤ K}
  (s : PreservesCuts u) (t : PreservesCuts v) (p : PreservesCuts w)
  (e : u ⋙ v = w)
  {X : SplitDiagram J DGCat} {Y : SplitDiagram K DGCat}
  (f : X ⟶ t.pullObj Y)

include e in
private lemma pullbackMap_type :
    s.pullObj (t.pullObj Y) = p.pullObj Y := by subst w; rfl

def pullbackMap :
    s.pullObj X ⟶ p.pullObj Y :=
  (s.pull DGCat).map f ≫ eqToHom (pullbackMap_type s t p e)

lemma pullbackMap_we (hf : WeakEq f) : WeakEq (pullbackMap s t p e f) :=
  WeakEq.comp (s.homotopical_pull DGCat hf) (WeakEq.iso _)

lemma pullbackMap_app (x : I)
    {g : v.obj (u.obj x) ⟶ w.obj x} (hg : Active g) (k : Projects g) :
    (pullbackMap s t p e f).app x =
      f.app (u.obj x) ≫ Y.map hg := by
  subst w
  obtain ⟨_, eq⟩ := HasProjections.proj_unique k (proj_id _)
    (Set.ext fun i => iff_of_true (hg i) (Active.id _ i))
  erw [eqToHom_refl, comp_id] at eq
  subst g
  rw [Y.map_id]
  rfl

lemma markedObj_eq_nullaryObject (r : Pointing X) {x y : J}
    (b : IsEmpty (HasSlots.Slot x)) (g : x ⟶ y) :
    (r.point y).obj () = X.nullaryObject b g := by

  rw [← r.natural (Active.of_isEmpty (f := g) b), r.point_eq_unit_inv b]
  rfl

end

open Skein.Collar.EquivariantModel Skein.Collar.ComparisonSpan
variable {S : Skein.SpatialAlgebra.PhasePair} {R : S.Reflection}
  (M : EquivariantModel R)

abbrev scaleContextMap := scaleInc.preservesSlots.toPreservesCuts

abbrev forgetContextMap := (tight_forget W).toPreservesCuts

abbrev atlasFunctorContextMap := (tight_atlasFunctor W P).toPreservesCuts

lemma underlyingFunctorContextMap : PreservesCuts (underlyingFunctor W) :=
  (forgetContextMap W).comp
    ((scaleContextMap.comp GluingSquare.rename.preservesSlots.toPreservesCuts).comp
    (worldMap W .lifted))

abbrev atlasCylinder_preservesCuts :=
  (atlasInclusion P.atlas_regularAtlas.withDisk).comp
    (SurfaceContexts.cylinder_preservesCuts .lifted)

abbrev atlasDiagram (S : Skein.SpatialAlgebra.PhasePair) : SplitDiagram P.atlasCategory DGCat :=
  restrictToAtlas P.atlas_regularAtlas.withDisk (cylinderDiagram S .lifted)

abbrev markedDiagram := GluingSquare.signedColor (M.restrictedDiagram W .lifted)

abbrev chamberDiagram := scaleContextMap.pullObj (markedDiagram W M)

abbrev sp := M.comparisonSpan .lifted

abbrev chamberRestriction := (chamberFunctor_contextMap W).pullObj (sp M).familyDiagram

lemma chamberRestriction_markedObj (c : HandleColors) :
    ((chamberRestriction W M).pointing.point (singletonSite W c)).obj () =
      (sp M).closedLabel (vacuumExpr W .lifted (code c)) :=
  (markedObj_eq_nullaryObject _ (emptyContext_blank W) (fromEmpty (singletonSite W c))).trans
    (congrArg ((sp M).familyDiagram.nullaryObject ((chamberFunctor_contextMap W).blank _
            (emptyContext_blank W)))
      (chamberFunctor_fromEmpty W c))

abbrev chamberDiagramEnd :
    chamberRestriction W M ⟶ (forgetContextMap W).pullObj (chamberDiagram W M) :=
  pullbackMap (chamberFunctor_contextMap W) (tight_forgetGeometry .lifted).toPreservesCuts
    (underlyingFunctorContextMap W) (chamberFunctor_erase W) (sp M).classMap

lemma we_chamberDiagramEnd : WeakEq (chamberDiagramEnd W M) :=
  pullbackMap_we _ _ _ _ _ (sp M).we_classMap

lemma chamberDiagramEnd_app (c : HandleColors) :
    (chamberDiagramEnd W M).app (singletonSite W c) =
      (sp M).classComparison.app (geometricContext ctx⟦W.collarInput .lifted (code c)⟧) := by
  refine (pullbackMap_app (chamberFunctor_contextMap W)
      (tight_forgetGeometry .lifted).toPreservesCuts
    (underlyingFunctorContextMap W) (chamberFunctor_erase W) (sp M).classMap (singletonSite W c) (Active.id _) (proj_id _)).trans ?_
  erw [(M.classDiagram .lifted).map_id, comp_id]
  rfl

abbrev atlasDiagramEnd :
    chamberRestriction W M ⟶ (atlasFunctorContextMap W P).pullObj (atlasDiagram P S) :=
  pullbackMap (chamberFunctor_contextMap W) (tight_project .lifted).toPreservesCuts
    ((atlasFunctorContextMap W P).comp (atlasCylinder_preservesCuts P)) (chamberFunctor_title W P)
      (sp M).spatialMap

lemma we_atlasDiagramEnd : WeakEq (atlasDiagramEnd W P M) :=
  pullbackMap_we _ _ _ _ _ (sp M).we_spatialMap

lemma atlasDiagramEnd_app (c : HandleColors) :
    (atlasDiagramEnd W P M).app (singletonSite W c) =
      (sp M).toGeometricFiber (W.collarInput .lifted (code c)) ≫
        includeGeometricFiber _ _ :=
  (pullbackMap_app (chamberFunctor_contextMap W) (tight_project .lifted).toPreservesCuts
    ((atlasFunctorContextMap W P).comp (atlasCylinder_preservesCuts P)) (chamberFunctor_title W P)
      (sp M).spatialMap (singletonSite W c)
    (representative_active (W.collarInput .lifted (code c))) (representative_projects _)).trans
      ((sp M).present_passage _).symm

open SlotAction.EndomorphismIso MonoidalCategory

section
variable {I : Type} [SmallCategory I] [HasProjections I] [HasInitialNullary I]
  {X Y Z : SplitDiagram I DGCat} (x : Pointing X) (y : Pointing Y) (z : Pointing Z)

omit [HasInitialNullary I] in
abbrev pointedComponent (a : I) :=
  EndomorphismIso.pointedCategory (X.obj a) ((x.point a).obj ())

abbrev pointedComponentMap (f : X ⟶ Y) (a : I) : pointedComponent x a ⟶ pointedComponent y a :=
  pointedMap (f.app a) _ _ (CategoryTheory.BigradedDG.Morita.DGAlgebra.maps_marker
      ((x.map y f).app a))

open OAI.CategoryTheory.DG.SplitDiagram

lemma pointedComponent_comparison (f : X ⟶ Y) (a : I) :
    derivedEval a (x.derivedEnd y (ho f)) = inducedEndMap (pointedComponentMap x y f a) := by
  rw [Pointing.derivedEnd_ho, derivedEval_ho]
  rfl

lemma comparison_comp {A B C : Under (𝟙_ DGCat)} (f : A ⟶ B) (g : B ⟶ C) :
    inducedEndMap (f ≫ g) = inducedEndMap f ≫ inducedEndMap g := by
  rw [inducedEndMap, Functor.map_comp, ho_comp]

lemma comparison_iso {A B : Under (𝟙_ DGCat)} (f : A ⟶ B) (h : DGCat.DKEquivalence f.right) :
    IsIso (inducedEndMap f) :=
  (CategoryTheory.BigradedDG.Morita.DGAlgebra.endAlg_we h.1).isIso

lemma component_eq_comp (f : X ⟶ Y) (g : X ⟶ Z) (wf : WeakEq f)
    (r : DerivedHom Y Z) (hr : ho f ≫ r = ho g)
    (a : I) {Fog Rod : Under (𝟙_ DGCat)}
    (d : pointedComponent y a ⟶ Fog)
    (s : Rod ⟶ pointedComponent x a) (ws : DGCat.DKEquivalence s.right)
    (fee : DerivedHom (CategoryTheory.BigradedDG.Morita.DGAlgebra.endAlg.obj Fog)
        (z.endAlgebra.obj a))
    (altar : ∀ (u : Rod ⟶ Fog) (v : Rod ⟶ pointedComponent z a),
      u.right = s.right ≫ f.app a ≫ d.right →
      v.right = s.right ≫ g.app a →
      inducedEndMap u ≫ fee = inducedEndMap v) :
    derivedEval a (y.derivedEnd z r) = inducedEndMap d ≫ fee := by
  have key : inducedEndMap (pointedComponentMap x y f a) ≫ derivedEval a (y.derivedEnd z r) =
      inducedEndMap (pointedComponentMap x z g a) := by
    rw [← pointedComponent_comparison, ← pointedComponent_comparison, ← hr, x.derivedEnd_comp y,
        HoAction.comp]
  have eq := altar (s ≫ pointedComponentMap x y f a ≫ d) (s ≫ pointedComponentMap x z g a) rfl rfl
  simp only [comparison_comp, assoc] at eq
  have hi := comparison_iso s ws
  have hj := comparison_iso (pointedComponentMap x y f a) (wf a)
  erw [← cancel_epi (inducedEndMap (pointedComponentMap x y f a)), key,
      ← cancel_epi (inducedEndMap s)]
  exact eq.symm

end

lemma pointedFun {h : PhaseMode} {F : Skein.SpatialAlgebra.GlobalDiagram h}
    {E : SplitDiagram (TermContext (BoundaryColor h)) DGCat} (s : ComparisonSpan F E)
    {a : BoundaryColor h} (t : ClosedExpression a)
    (x : PhasedTangle a.site) (hx : t.wire = x)
    (y : (E.obj ctx⟦a⟧).Obj) (hy : (s.toClassFiber t).obj x = y)
    (u : EndomorphismIso.pointedCategory (s.closedFiber a).toCategory t ⟶
        EndomorphismIso.pointedCategory (Skein.SpatialAlgebra.phasedFiber F a.site).toCategory x)
    (v : EndomorphismIso.pointedCategory (s.closedFiber a).toCategory t ⟶
        EndomorphismIso.pointedCategory (E.obj ctx⟦a⟧) y)
    (hu : u.right = s.toGeometric a) (hv : v.right = s.toClasses a) :
    inducedEndMap u ≫ (s.toClassFiberRibbon t x hx).go y hy = inducedEndMap v := by
  have q : (s.toClasses a).obj t = y :=
    hv ▸ CategoryTheory.BigradedDG.Morita.DGAlgebra.maps_marker v
  rw [show u = pointedMap (s.toGeometric a) t x hx from Under.UnderMorphism.ext hu,
      show v = pointedMap (s.toClasses a) t y q from Under.UnderMorphism.ext hv]
  exact s.toClassFiberRibbon_climb t x hx y hy q

open OAI.CategoryTheory.DG.SplitDiagram

local instance : IsIso (ho (atlasDiagramEnd W P M)) :=
  (we_atlasDiagramEnd W P M).isIso

def compare :
    DerivedHom ((atlasFunctorContextMap W P).pullObj (atlasDiagram P S))
      ((forgetContextMap W).pullObj (chamberDiagram W M)) :=
  inv (ho (atlasDiagramEnd W P M)) ≫ ho (chamberDiagramEnd W M)

lemma compare_spec : ho (atlasDiagramEnd W P M) ≫ compare W P M = ho (chamberDiagramEnd W M) :=
  IsIso.hom_inv_id_assoc _ _

lemma compare_iso : IsIso (compare W P M) := by
  have := (we_chamberDiagramEnd W M).isIso
  unfold compare
  infer_instance

abbrev chargeMap (z : Pointing (markedDiagram W M)) (c : HandleColors) :=
  (M.realization W .lifted).signedColor.inducedEndIso z (inc c)

abbrev pointedCategory (R : S.Reflection) (O : WestComplement p) (c : HandleColors) :=
  EndomorphismIso.pointedCategory (R.diskAction.emptyBoundaryCategory .lifted
      (chamber O (code c))).toCategory emptyTangle

abbrev pointedChamber (c : HandleColors) :=
  EndomorphismIso.pointedCategory ((sp M).closedFiber (W.collarInput .lifted (code c))).toCategory
    (vacuumExpr W .lifted (code c))

abbrev pointedChamberInclusion (c : HandleColors) :
    pointedChamber W M c ⟶ pointedComponent (chamberRestriction W M).pointing (singletonSite W c) :=
  pointedMap ((sp M).includeClosedFiber _) _ _ (chamberRestriction_markedObj W M c).symm

lemma compatibility_raw (y : Pointing (atlasDiagram P S)) (c : HandleColors)
    (d : pointedComponent (y.pull (atlasFunctorContextMap W P)) (singletonSite W c) ⟶
        CollarCoefficients.pointedCategory R O c)
    (e : includeGeometricFiber (S.globalDiagram .lifted) (W.collarInput .lifted (code c)).site ≫
        d.right = 𝟙 _) :
    (pointedChamberInclusion W M c).right ≫ (atlasDiagramEnd W P M).app (singletonSite W c) ≫ d.right =
      (sp M).toGeometric (W.collarInput .lifted (code c)) := by
  erw [atlasDiagramEnd_app, assoc, e, comp_id]
  exact ((sp M).toGeometric_eq _).symm

lemma right_comp_eq (c : HandleColors) :
    (pointedChamberInclusion W M c).right ≫ (chamberDiagramEnd W M).app (singletonSite W c) =
      (sp M).toClasses (W.collarInput .lifted (code c)) :=
  (congrArg ((pointedChamberInclusion W M c).right ≫ ·) (chamberDiagramEnd_app W M c)).trans
    ((sp M).toClasses_eq _).symm

abbrev strand (z : Pointing (markedDiagram W M)) :=
  (z.pull scaleContextMap).pull (forgetContextMap W)

lemma pointedChamber_pointedFun (z : Pointing (markedDiagram W M)) (c : HandleColors)
    (u : pointedChamber W M c ⟶ CollarCoefficients.pointedCategory R O c)
    (v : pointedChamber W M c ⟶ pointedComponent (strand W M z) (singletonSite W c))
    (hu : u.right = (sp M).toGeometric (W.collarInput .lifted (code c)))
    (hv : v.right = (sp M).toClasses (W.collarInput .lifted (code c))) :
    inducedEndMap u ≫ chargeMap W M z c = inducedEndMap v :=
  pointedFun (sp M) (vacuumExpr W .lifted (code c))
    emptyTangle (vacuumExpr_wire ..) _ ((M.realization W .lifted).signedColor.intertwinesActions z
        (inc c)) u v hu hv

theorem charge (y : Pointing (atlasDiagram P S)) (z : Pointing (markedDiagram W M))
    (c : HandleColors)
    (d : pointedComponent (y.pull (atlasFunctorContextMap W P)) (singletonSite W c) ⟶
        CollarCoefficients.pointedCategory R O c)
    (e : includeGeometricFiber (S.globalDiagram .lifted) (W.collarInput .lifted (code c)).site ≫
        d.right = 𝟙 _) :
    derivedEval (singletonSite W c)
      ((y.pull (atlasFunctorContextMap W P)).derivedEnd (strand W M z) (compare W P M)) =
      inducedEndMap d ≫ chargeMap W M z c :=
  component_eq_comp (chamberRestriction W M).pointing (y.pull (atlasFunctorContextMap W P))
    (strand W M z)
    (atlasDiagramEnd W P M) (chamberDiagramEnd W M) (we_atlasDiagramEnd W P M)
    (compare W P M) (compare_spec W P M)
    (singletonSite W c) d (pointedChamberInclusion W M c)
    ((sp M).we_includeClosedFiber _)
    (chargeMap W M z c)
    (fun u v h k => pointedChamber_pointedFun W M z c u v
      (h.trans (compatibility_raw W P M y c d e))
      (k.trans (right_comp_eq W M c)))

abbrev atlasRoots (S : Skein.SpatialAlgebra.PhasePair) :=
  (cylinderDiagram.roots S .lifted).pull (atlasInclusion P.atlas_regularAtlas.withDisk)

lemma compatibility_charge (z : Pointing (markedDiagram W M)) (c : HandleColors) :
    derivedEval (singletonSite W c)
      (((atlasRoots P S).pull (atlasFunctorContextMap W P)).derivedEnd (strand W M z)
          (compare W P M)) =
      ho (cylinderDiagram.evaluationOnEnd S .lifted (P.regularAtlas c)) ≫ chargeMap W M z c :=
  (charge W P M (atlasRoots P S) z c (cylinderDiagram.pointedEvaluation S .lifted (P.regularAtlas c))
    (cylinderDiagram.sectionAt_evaluate S .lifted (P.regularAtlas c)) :)

end Charge.CollarCoefficients

namespace Charge.CollarCoefficients

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open _root_.CategoryTheory Category Opposite
open Decomposition BigradedTrace CollarSlots Holonomy SlotAction OAI.CategoryTheory.DG Collar
  Skein.EnhancedSewing
open Manifold.TorusGluing

variable {r : HeightSplitting} {p : SeamDecomposition r} {O : WestComplement p}
variable (W : SlotAtlas O) (P : SeamCoefficients O)

variable {S : Skein.SpatialAlgebra.PhasePair} {R : S.Reflection}
  (M : Skein.Collar.EquivariantModel R)
  {H : CategoryTheory.BigradedDG.Morita.PerfectHulls} {b : CylinderOps}
  {s : CategoryTheory.BigradedDG.Morita.DegreeZeroClass (AnnularWords.vacuumEnd AnnularWords.models
        R.diskAction) ()}
  {F : CollarData H b s p}

/-- The shear, q- and e-reflections. -/
abbrev shear (n : ℤ) : TorusMatrix := ⟨1, n, 0, 1, by simp⟩

abbrev flipSecond : TorusMatrix := ⟨1, 0, 0, -1, by decide⟩

abbrev flipFirst : TorusMatrix := ⟨-1, 0, 0, 1, by decide⟩

section
variable (F)

lemma map_flipSecond :
    F.annular.map flipSecond = annularRotation.toCylinderPlacement := by
  apply Manifold.Collars.OrientedEmbedding.ext_fun
  funext a
  obtain ⟨⟨x, y, w⟩, rfl⟩ := torus.surjective a
  rw [DirectEmbedding.toCylinderPlacement, into_frame]
  obtain ⟨e, h⟩ := F.annular.chart flipSecond (x, y) w
  exact Prod.ext
    (e.trans (show _ = (x, y⁻¹) by simp [TorusMatrix.act]))
    (Subtype.ext (h.trans (show _ = -w.val by norm_num [flipSecond, TorusMatrix.det])))

lemma map_flipFirst :
    F.annular.map flipFirst = into torus torus annulusReflection.reflection := by
  apply Manifold.Collars.OrientedEmbedding.ext_fun
  funext a
  obtain ⟨⟨x, y, w⟩, rfl⟩ := torus.surjective a
  rw [into_frame]
  obtain ⟨e, h⟩ := F.annular.chart flipFirst (x, y) w
  exact Prod.ext
    (e.trans (show _ = (x⁻¹, y) by simp [TorusMatrix.act]))
    (Subtype.ext (h.trans (show _ = -w.val by norm_num [flipFirst, TorusMatrix.det])))

lemma shear_formula (n x y w) :
    (F.annular.map (shear n)).f (torus.chart.f (x, y, w)) =
      torus.chart.f (x * y^n, y, w) := by
  obtain ⟨e, h⟩ := F.annular.chart (shear n) (x, y) w
  exact Prod.ext
    (e.trans (show _ = (x*y^n, y) by simp [TorusMatrix.act]))
    (Subtype.ext (h.trans (show _ = w.val by simp [TorusMatrix.det])))

lemma map_shear (n) :
    ∃ f : DirectEmbedding torus torus,
      F.annular.map (shear n) = f.toCylinderPlacement ∧
        annularLoopBasis.MapsMeridian f.toFiberEmbedding false := by
  have ax : RotationEquivariant torus torus (F.annular.map (shear n)) := by
    intro t a
    obtain ⟨⟨x, y, w⟩, rfl⟩ := torus.surjective a
    rw [rotate_frame, shear_formula, shear_formula, rotate_frame, mul_assoc]
  exact ⟨ax.run, ax.toCylinderPlacement.symm, allowFlip_false _ fun ⟨y, w⟩ => by
    change (torus.rev.f ((F.annular.map _).f (torus.chart.f (1, y, w)))).2.1 = _
    rw [shear_formula, torus.rev_frame]⟩

end

open OAI.CategoryTheory.DG.SplitDiagram

def coefficientMap (O : WestComplement p) (F : CollarData H b s p) :
    ∀ c : HandleColors, DerivedHom (CategoryTheory.BigradedDG.Morita.DGAlgebra.endAlg.obj
        (pointedCategory R O c)) (rawTargets F (inc c))
  | .band => 𝟙 _
  | .vertex _ _ => 𝟙 _

structure GlobalCoefficients (k : GenericLocalization F) where
  z : Pointing (markedDiagram W M)
  gauge : Ho.of (z.pull scaleContextMap).endAlgebra ≅ Ho.of k.raw.restrictHandles.diagram
  coefficientAt (c : HandleColors) :
    chargeMap W M z c ≫ derivedEval ctx⟦c⟧ gauge.hom ≫ k.raw.restrictHandles.label c = coefficientMap O F c
  turn (t : TorusMatrix) :
    DerivedBimodule.Represents (k.raw.turn t) (R.diskAction.post _ _ _ (F.annular.map t))

open SlotActions

variable {G : VertexDiagram} {m : PlacementData AnnularWords.models p}

lemma realizes_turn {X : SplitDiagram (TermContext Color) DGCat}
    {D : PhasedCategories} {s : CategoryTheory.BigradedDG.Morita.DegreeZeroClass
        (AnnularWords.vacuumEnd AnnularWords.models D) ()}
    {k : GeometricRealization X D .lifted (chamber O)}
    {sp : VacuumCharge (GluingSquare.signedColor X) bandContext} {f : GluingSquare.signedColor X ⟶
        G}
    {j : ForgetPhase D AnnularWords.models p}
    (a : PhasedActions H b s m j)
    (L : LocalizedAction k sp f a.lit)
    (w : Pointing (GluingSquare.signedColor X))
    (u : TorusMatrix) :
    DerivedBimodule.Represents ((L.ordinaryVertexAlgebras a w).turn u)
      (D.post _ _ _ (m.turn u)) := by
  have eq : w.endAlgebra.map (turn_active Set.univ u) =
      w.endAlgebra.totalMap bandContext bandContext (VertexActions.total_step u) := by
    have h : bandContext.contextMap bandContext (VertexActions.step u) = turnOp Set.univ u :=
      VertexActions.line_step u
    simp only [← h]
    rfl
  let K := k.signedColor.inducedEndIso w .band
  change DerivedBimodule.Represents (inv (inv K) ≫ ho (w.endAlgebra.map _) ≫ inv K) _
  erw [eq, IsIso.inv_inv]
  have q : k.signedColor.RepresentsAction .band .band (VertexActions.total_step u) (m.turn u) :=
    L.compatibilityLaws.intertwinesActions.turn u
  exact q.denote w

def globalCoefficients
    {j : ForgetPhase R.diskAction AnnularWords.models p}
    (a : PhasedActions H b s m j)
    {sp : VacuumCharge (markedDiagram W M) bandContext} {f : markedDiagram W M ⟶ G}
    (L : LocalizedAction (M.realization W .lifted) sp f a.lit)
    (z : Pointing (markedDiagram W M)) (zz : Pointing G)
    (B : CategoryTheory.BigradedDG.Morita.FractionCalculus) :
    GlobalCoefficients W M (L.localizedSystem a z zz B) where
  z := z
  gauge := Iso.refl _
  coefficientAt c := by
    rw [Iso.refl_hom, HoAction.id]
    erw [id_comp]
    cases c with
    | band =>
      exact IsIso.hom_inv_id
        ((M.realization W .lifted).rawComparison z a.geometricLocalization .band)
    | vertex i _ =>
      exact IsIso.hom_inv_id
        ((M.realization W .lifted).rawComparison z a.geometricLocalization (SlotAction.vertex i))
  turn u := realizes_turn a L z u

end Charge.CollarCoefficients

end

end OAI.Geometry.ExoticSphere
