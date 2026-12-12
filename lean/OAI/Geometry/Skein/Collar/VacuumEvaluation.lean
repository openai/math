import OAI.Geometry.ExoticSphere.CollarSlots.PlacementWords
import OAI.Geometry.ExoticSphere.SlotAction.VacuumPlacements
import OAI.Geometry.Skein.Collar.EquivariantComparison
import OAI.Geometry.Skein.Collar.GuidedPaths

/-!
Restriction to collar placements identifies the vacuum objects and the unary and binary actions on
chamber fibers.
-/

namespace OAI.Geometry

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
set_option maxHeartbeats 40000

open _root_.CategoryTheory MonoidalCategory OAI.CategoryTheory.BigradedDG.Morita.Pointed
  OAI.CategoryTheory.DG ExoticSphere.SlotAction
open scoped OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass

namespace ExoticSphere.SlotAction.EndomorphismIso

abbrev pointedCategory (X : DGCat) (x : X.Obj) : Under (𝟙_ DGCat) :=
  Under.mk (DGCat.point x)

abbrev pointedMap {X Y : DGCat} (f : X ⟶ Y) (x y) (e : f.obj x = y) :
    pointedCategory X x ⟶ pointedCategory Y y :=
  Under.homMk f (DGCat.unit_ext e)

abbrev inducedEndMap {X Y : Under (𝟙_ DGCat)} (f : X ⟶ Y) :=
  ho (CategoryTheory.BigradedDG.Morita.DGAlgebra.endAlg.map f)

private theorem inducedEndMap_iso {X Y : Under (𝟙_ DGCat)} (f : X ⟶ Y)
    (hf : DGCat.QuasiFullyFaithful f.right) :
    IsIso (inducedEndMap f) :=
  (CategoryTheory.BigradedDG.Morita.DGAlgebra.endAlg_we hf).isIso

variable {X Y Z : Under (𝟙_ DGCat)}
open OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass (id assoc comp_id id_comp)

private theorem onBasepointEnd_section (f : Z ⟶ X) [_root_.CategoryTheory.IsIso (inducedEndMap f)]
    (k : (underlyingPointed X).marked ⟶ (underlyingPointed Z).marked)
    (hk : k ≫ MarkedDG.strict f.right = 𝟙 _)
    (e : k.obj (underlyingPointed X).basepoint = (underlyingPointed Z).basepoint) :
    (PointedFunctor.marked (underlyingPointed X) (underlyingPointed Z) k e).onBasepointEnd =
      DerivedBimodule.quasiFunctorClass (inv (inducedEndMap f)) := by
  let v := PointedFunctor.marked (underlyingPointed X) (underlyingPointed Z) k e

  have step :
      v ≫ᵥ PointedFunctor.underlyingPointedMap f = PointedFunctor.unit (underlyingPointed X) := by
    unfold v PointedFunctor.underlyingPointedMap
    rw [← PointedFunctor.marked_strict, ← PointedFunctor.marked_comp, ← PointedFunctor.marked_id]
    exact PointedFunctor.marked_congr hk
  have w : v.onBasepointEnd ≫ₜ DerivedBimodule.quasiFunctorClass (inducedEndMap f) = CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.id _ := by
    rw [inducedEndMap, PointedFunctor.algebraClass_endAlg, ← PointedFunctor.onBasepointEnd_compose,
        step, PointedFunctor.onBasepointEnd_unit]
  have t := congrArg (· ≫ₜ DerivedBimodule.quasiFunctorClass (inv (inducedEndMap f))) w
  rw [assoc, ← DerivedBimodule.quasiFunctorClass_comp, IsIso.hom_inv_id,
      DerivedBimodule.quasiFunctorClass_id, comp_id, id_comp] at t
  exact t

private theorem onBasepointEnd_span (f : Z ⟶ X) (g : Z ⟶ Y) [_root_.CategoryTheory.IsIso (inducedEndMap f)]
    (k : (underlyingPointed X).marked ⟶ (underlyingPointed Z).marked)
    (hk : k ≫ MarkedDG.strict f.right = 𝟙 _)
    (e : k.obj (underlyingPointed X).basepoint = (underlyingPointed Z).basepoint) :
    (PointedFunctor.marked (underlyingPointed X) (underlyingPointed Y) (k ≫ MarkedDG.strict g.right)
      ((congrArg g.right.obj e).trans (CategoryTheory.BigradedDG.Morita.DGAlgebra.maps_marker g))).onBasepointEnd =
      DerivedBimodule.quasiFunctorClass (inv (inducedEndMap f) ≫ inducedEndMap g) := by
  rw [PointedFunctor.marked_comp _ _ e (CategoryTheory.BigradedDG.Morita.DGAlgebra.maps_marker g),
      PointedFunctor.onBasepointEnd_compose,
      onBasepointEnd_section f k hk, PointedFunctor.marked_strict, DerivedBimodule.quasiFunctorClass_comp]
  rw [show DerivedBimodule.quasiFunctorClass (inducedEndMap g) =
      _ from PointedFunctor.algebraClass_endAlg g]

end ExoticSphere.SlotAction.EndomorphismIso

namespace Skein.Collar.ComparisonSpan

open EnhancedSewing SpatialAlgebra ExoticSphere.SlotAction.EndomorphismIso

variable {h : PhaseMode} {F : GlobalDiagram h} {E : SplitDiagram (TermContext (BoundaryColor h))
    DGCat}
    (S : ComparisonSpan F E)
    {a : BoundaryColor h}

local instance toGeometric_iso (s : ClosedExpression a) (x) (e : s.wire = x) :
    IsIso (inducedEndMap (pointedMap (S.toGeometric a) s x e)) :=
  inducedEndMap_iso _ (S.dk_toGeometric a).1

local instance toClasses_iso (s : ClosedExpression a) (y) (e) :
    IsIso (inducedEndMap (pointedMap (S.toClasses a) s y e)) :=
  inducedEndMap_iso _ (S.dk_toClasses a).1

private lemma toClasses_perch (s : ClosedExpression a) {x} (e : s.wire = x)
    {y} (p : (S.toClassFiber s).obj x = y) :
    (S.toClasses a).obj s = y :=
  (congrArg _ (liftConfiguration_at s e)).symm.trans p

def toClassFiberRibbon (s : ClosedExpression a) (x) (e : s.wire = x) :
    EndomorphismIso (S.toClassFiber s) x where
  go y hy :=
    inv (inducedEndMap (pointedMap (S.toGeometric a) s x e)) ≫
      inducedEndMap (pointedMap (S.toClasses a) s y (S.toClasses_perch s e hy))
  iso y hy := inferInstanceAs (_root_.CategoryTheory.IsIso
    (inv (inducedEndMap (pointedMap (S.toGeometric a) s x e)) ≫
      inducedEndMap (pointedMap (S.toClasses a) s y (S.toClasses_perch s e hy))))
  etch y hy :=
    (onBasepointEnd_span (pointedMap (S.toGeometric a) s x e)
      (pointedMap (S.toClasses a) s y (S.toClasses_perch s e hy)) (S.liftToClosed s)
      (S.liftToClosed_toGeometric s) (liftConfiguration_at s e)).symm

/-- Characterizes the end-algebra identification via `ComparisonSpan`. -/
theorem toClassFiberRibbon_climb (s : ClosedExpression a) (x) (e : s.wire = x) (y hy)
    (q : (S.toClasses a).obj s = y) :
    inducedEndMap (pointedMap (S.toGeometric a) s x e) ≫ (S.toClassFiberRibbon s x e).go y hy =
      inducedEndMap (pointedMap (S.toClasses a) s y q) :=
  IsIso.hom_inv_id_assoc (inducedEndMap (pointedMap (S.toGeometric a) s x e)) _

end Skein.Collar.ComparisonSpan

end

end OAI.Geometry

namespace OAI.Geometry.Skein.Collar.EquivariantModel

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open _root_.CategoryTheory Category
open ExoticSphere.Decomposition EnhancedSewing ExoticSphere.CollarSlots ExoticSphere.SlotAction
  OAI.CategoryTheory.DG

variable {r : HeightSplitting} {p : SeamDecomposition r} {O : WestComplement p} {W : SlotAtlas O}
  {S : SpatialAlgebra.PhasePair} {R : S.Reflection} (M : EquivariantModel R) {h : PhaseMode}

attribute [local instance] DGCat.relativeDK

abbrev worldMap (W : SlotAtlas O) (h : PhaseMode) :=
  (W.rename h).preservesSlots.toPreservesCuts

abbrev restrictedDiagram (M : EquivariantModel R) (W : SlotAtlas O) (h : PhaseMode) :
    SplitDiagram (TermContext Color) DGCat :=
  (worldMap W h).pullObj (M.classDiagram h)

theorem restrictedDiagram_segal : (M.restrictedDiagram W h).Segal :=
  (M.segalClasses h).pull _

private theorem forget_operation {I : Type} [Finite I] {a : I → Color} {b : Color}
    (W : SlotAtlas O) (h : PhaseMode) (q : SlotOperation a b) :
    PhaseChange.forget.placementClass (W.operation h q) = W.operation .bare q := by
  unfold SlotAtlas.operation; rw [PhaseChange.placementClass_placement]; rfl

private theorem rename_forget (W : SlotAtlas O) (h : PhaseMode) :
    (W.rename h).functor ⋙ (forget h).raw = (W.rename .bare).functor := by
  rw [SubstitutionMap.functor, SubstitutionMap.functor, TermContext.normalization_eq_id,
      TermContext.normalization_eq_id]
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro x y f
  rw [eqToHom_refl, id_comp, eqToHom_refl, comp_id]
  exact TermContext.hom_ext fun i => forget_operation W h (f.term i)

section
variable {A B : Type*} [Category* A] [Category* B] [HasProjections A] [HasProjections B]
  {u v : A ⥤ B}

private def pullbackCongr (s : PreservesCuts u) (t : PreservesCuts v) (e : u = v)
    (X : SplitDiagram B DGCat) :
    s.pullObj X ⟶ t.pullObj X := eqToHom (by subst v; rfl)

private theorem pullbackCongr_app (s : PreservesCuts u) (t : PreservesCuts v) (e : u = v)
    (X : SplitDiagram B DGCat)
    (x : A) {f : u.obj x ⟶ v.obj x} (hf : Active f)
    (h : f = eqToHom (congrArg (fun F => F.obj x) e)) :
    (pullbackCongr s t e X).app x = X.map hf := by
  subst v f
  exact (X.map_id _).symm

end

def forgetPhase (W : SlotAtlas O) (h : PhaseMode) :
    M.restrictedDiagram W h ⟶ M.restrictedDiagram W .bare :=
  ((worldMap W h).pull DGCat).map (M.forgetClassPhase h) ≫
  pullbackCongr ((worldMap W h).comp (forget_preservesCuts h)) (worldMap W .bare) (rename_forget W h)
    (M.classDiagram .bare)

theorem dimmer_atom (c : Color) :
    (M.forgetPhase W h).app ctx⟦c⟧ =
      (M.forgetClassPhase h).app ctx⟦W.collarInput h c⟧ ≫
      (M.classDiagram .bare).map (emitActive ((forget h).raw.obj ctx⟦W.collarInput h c⟧)) :=
  congrArg ((M.forgetClassPhase h).app _ ≫ ·)
    (pullbackCongr_app ((worldMap W h).comp (forget_preservesCuts h)) (worldMap W .bare)
      (rename_forget W h) _ ctx⟦c⟧ (emitActive _) (TermContext.toNormalized_eq _))

end

end OAI.Geometry.Skein.Collar.EquivariantModel

namespace OAI.Geometry.Skein.Collar.EquivariantModel

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open _root_.CategoryTheory Category
open ExoticSphere.Decomposition EnhancedSewing ExoticSphere.CollarSlots ExoticSphere.SlotAction
  OAI.CategoryTheory.DG

variable {r : HeightSplitting} {p : SeamDecomposition r} {O : WestComplement p} {W : SlotAtlas O}
  {S : SpatialAlgebra.PhasePair} {R : S.Reflection} (M : EquivariantModel R) {h : PhaseMode}

def evaluationSystem (W : SlotAtlas O) (h : PhaseMode) {x y : TermContext Color} (f : x ⟶ y) :
    PlacementFamily ((W.rename h).functor.obj x) ((W.rename h).functor.obj y) :=
  PlacementFamily.normalize (x := x.post (W.collarInput h)) (y := y.post (W.collarInput h))
    ⟨fun j => (W.exists_orderedPlacements (f.term j)).choose_spec.insertion h, f.apart⟩

theorem evaluationSystem_pullbackColor (W : SlotAtlas O) (h : PhaseMode) {x y : TermContext Color}
    (f : x ⟶ y) :
    (evaluationSystem W h f).inducedMap = (W.rename h).functor.map f := by
  unfold evaluationSystem
  rw [PlacementFamily.format_inducedMap]; rfl

abbrev vacuumTuple (W : SlotAtlas O) (h : PhaseMode) (x : TermContext Color) :
    ctx⟦⟧ ⟶ (W.rename h).functor.obj x :=
  (W.rename h).functor.map (LinearGrammar.vacuumMap x)

lemma vacuumTuple_term (W : SlotAtlas O) (h : PhaseMode) (x : TermContext Color)
    (i : ((W.rename h).functor.obj x).Pos)
    {s : ClosedExpression (((W.rename h).functor.obj x).color i)}
    (q : Expression.Vacuum (ι := Fin 0) s) :
    (vacuumTuple W h x).term i = s.erase := by
  rw [vacuumTuple, ← evaluationSystem_pullbackColor]
  exact congrArg Expression.erase (Expression.Vacuum.unique (.placement_empty (ι := Fin 0) _) q)

lemma nullaryObject_vacuumTuple (x : TermContext Color) :
    (M.classDiagram h).nullaryObject (inferInstanceAs (IsEmpty (Fin 0))) (vacuumTuple W h x) =
      (M.restrictedDiagram W h).distinguishedObj x := rfl

abbrev vacuumExpr (W : SlotAtlas O) (h : PhaseMode) (c : Color) :
    ClosedExpression (W.collarInput h c) :=
  ClosedExpression.vac _ rfl

lemma vacuumExpr_vacuum (W : SlotAtlas O) (h : PhaseMode) (c : Color) :
    Expression.Vacuum (ι := Fin 0) (vacuumExpr W h c) :=
  ClosedExpression.vacuum_vac ..

lemma vacuumExpr_wire (W : SlotAtlas O) (h : PhaseMode) (c : Color) :
    (vacuumExpr W h c).wire = emptyTangle :=
  ClosedExpression.wire_vac (W.window c)

theorem vacuumExpr_atom (c : Color) :
    (M.classDiagram h).closedTermValue (c := W.collarInput h c) (vacuumExpr W h c).erase =
      (M.restrictedDiagram W h).distinguishedObj ctx⟦c⟧ := by
  rw [← M.nullaryObject_vacuumTuple, SplitDiagram.closedTermValue]
  exact congrArg _ ((termArrow_eq ..).mpr
    (vacuumTuple_term W h ctx⟦c⟧ (0 : Fin 1) (vacuumExpr_vacuum W h c)).symm)

end

end OAI.Geometry.Skein.Collar.EquivariantModel

namespace OAI.Geometry.Skein.Collar.EquivariantModel

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open _root_.CategoryTheory Category
open ExoticSphere.Decomposition EnhancedSewing ExoticSphere.CollarSlots ExoticSphere.SlotAction
  OAI.CategoryTheory.DG

variable {r : HeightSplitting} {p : SeamDecomposition r} {O : WestComplement p} {W : SlotAtlas O}
  {S : SpatialAlgebra.PhasePair} {R : S.Reflection} (M : EquivariantModel R) {h : PhaseMode}

theorem vacuum_switched {k : PhaseMode} {a : BoundaryColor h} {x : ClosedExpression a}
    (hx : Expression.Vacuum (ι := Fin 0) x) (s : PhaseChange h k) :
    Expression.Vacuum (ι := Fin 0) (x.switched s) := by
  let m := s.geometricColor.raw.map (geometricArrow x)
  have e : (m ≫ s.mapSingleton a).term (0 : Fin 1) = m.term (0 : Fin 1) :=
    SubstitutionSystem.var_sub (x := s.geometricColor.raw.obj (geometricContext ctx⟦a⟧))
      (0 : Fin 1) m.term m.apart
  have ms :=
    e.symm ▸ (show Expression.Vacuum (ι := Fin 0) (m.term (0 : Fin 1)) from hx.phaseChange s)
  exact ms.sub s.mapEmpty.apart

open OAI.CategoryTheory.DG.MarkedDG

abbrev includeFiber (M : EquivariantModel R) (W : SlotAtlas O) (h : PhaseMode) (c : Color) :
    (R.diskAction.emptyBoundaryCategory h (chamber O c)).indexed ⟶
      ((M.restrictedDiagram W h).obj ctx⟦c⟧).marked :=
  (M.comparisonSpan h).toClassFiber (vacuumExpr W h c)

lemma includeFiber_vac (c : Color) :
    (M.includeFiber W h c).obj emptyTangle = (M.restrictedDiagram W h).distinguishedObj ctx⟦c⟧ := by
  rw [includeFiber, ComparisonSpan.toClassFiber_obj, ComparisonSpan.liftConfiguration_at _
      (vacuumExpr_wire W h c)]
  exact M.vacuumExpr_atom _

theorem includeFiber_dimmer (c : Color) :
    ∃ t, Comparison (M.includeFiber W h c ≫ strict ((M.forgetPhase W h).app ctx⟦c⟧))
      (strict (S.down (W.collarInput h c).site) ≫ M.includeFiber W .bare c) t ∧ t emptyTangle =
        1 := by
  apply (M.comparisonSpan .bare).via_toClassFiber
    ((M.comparisonSpan h).liftToClosed (vacuumExpr W h c) ≫ strict (M.forgetClosed (W.collarInput h c)))
  · rw [assoc, ← strict_comp, M.forgetClosed_toClasses, strict_comp]
    rw [includeFiber, ComparisonSpan.toClassFiber, dimmer_atom, assoc]
  · rw [assoc, ← strict_comp, M.forgetClosed_raw, strict_comp,
        ComparisonSpan.liftToClosed_toGeometric_assoc]
  · rw [comp_obj, Function.comp_apply, ComparisonSpan.liftToClosed_obj,
        ComparisonSpan.liftConfiguration_at _ (vacuumExpr_wire W h c)]
    exact Expression.Vacuum.unique (vacuum_switched (vacuumExpr_vacuum W h c) PhaseChange.forget)
      (vacuumExpr_vacuum W .bare c)

open MonoidalCategory ExoticSphere.SlotAction.ContextPresentation

abbrev pairedColor (a b : Color) := (atom a).sum (atom b)

abbrev includePairFibers (M : EquivariantModel R) (W : SlotAtlas O) (h : PhaseMode) (a b : Color) :
    (R.diskAction.emptyBoundaryCategory h (chamber O a)).indexed ⊗
      (R.diskAction.emptyBoundaryCategory h (chamber O b)).indexed ⟶
      ((M.restrictedDiagram W h).obj (pairedColor a b).ctx).marked :=
  (M.comparisonSpan h).toClassPair (vacuumExpr W h a) (vacuumExpr W h b)

lemma includePairFibers_vac (a b : Color) :
    (M.includePairFibers W h a b).obj (emptyTangle, emptyTangle) =
      (M.restrictedDiagram W h).distinguishedObj (pairedColor a b).ctx := by
  rw [includePairFibers, ComparisonSpan.toClassPair_obj _ (vacuumExpr_wire ..) (vacuumExpr_wire ..),
      ← nullaryObject_vacuumTuple]
  congr 1
  apply TermContext.hom_ext
  intro i
  change Fin 2 at i
  fin_cases i
  · exact (vacuumTuple_term W h (pairedColor a b).ctx (0 : Fin 2) (vacuumExpr_vacuum W h a)).symm
  · exact (vacuumTuple_term W h (pairedColor a b).ctx (1 : Fin 2) (vacuumExpr_vacuum W h b)).symm

private theorem restrictedDiagram_split (a b : Color) :
    (M.restrictedDiagram W h).split ((atom a).cuts (atom b)) =
      (M.classDiagram h).splitPartition (ContextPartition.first (W.collarInput h a) ctx⟦W.collarInput h b⟧) := by
  have hl : (W.rename h).functor.map
      (contextMap ((atom a).sum (atom b)) (atom a) ((atom a).fst (atom b))) =
      (ContextPartition.first (W.collarInput h a) ctx⟦W.collarInput h b⟧).fst := by
    rw [fst, contextMap_pick, SubstitutionMap.toSelect]
    apply TermContext.hom_ext; intro i
    obtain rfl : i = (0 : Fin 1) := Fin.eq_zero i
    rfl
  have hr : (W.rename h).functor.map
      (contextMap ((atom a).sum (atom b)) (atom b) ((atom a).snd (atom b))) =
      (ContextPartition.first (W.collarInput h a) ctx⟦W.collarInput h b⟧).snd := by
    rw [snd, contextMap_pick, SubstitutionMap.toSelect]
    apply TermContext.hom_ext; intro i
    obtain rfl : i = (0 : Fin 1) := Fin.eq_zero i
    rfl
  change (M.classDiagram h).split ((worldMap W h).cuts ((atom a).cuts (atom b))) = _
  simp only [hl, hr]

theorem includePairFibers_split (a b : Color) :
    M.includePairFibers W h a b ≫ strict ((M.restrictedDiagram W h).split
        ((atom a).cuts (atom b))) =
      M.includeFiber W h a ⊗ₘ M.includeFiber W h b := by
  rw [restrictedDiagram_split]
  exact (M.comparisonSpan h).toClassPair_split ..

end

end OAI.Geometry.Skein.Collar.EquivariantModel

namespace OAI.Geometry.Skein.Collar.EquivariantModel

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open _root_.CategoryTheory Category
open ExoticSphere.Decomposition EnhancedSewing ExoticSphere.CollarSlots ExoticSphere.SlotAction
  OAI.CategoryTheory.DG

variable {r : HeightSplitting} {p : SeamDecomposition r} {O : WestComplement p} {W : SlotAtlas O}
  {S : SpatialAlgebra.PhasePair} {R : S.Reflection} (M : EquivariantModel R) {h : PhaseMode}

open ExoticSphere.SlotAction.ContextPresentation OAI.CategoryTheory.DG.MarkedDG

private theorem fiberLabels_map (x : ContextPresentation Color) (c : Color)
    {f : x.toInputs ⟶ (atom c).toInputs} (hf : Inputs.Total f)
    {e : SlotAtlas.Placements x c O} (k : W.Realized x c f e)
    {t : Expression (W.normalizedInput h x).color (W.collarInput h c)}
    (ht : Active (termArrow (x := W.normalizedInput h x) (c := W.collarInput h c) t.erase))
    (d : t = ((k.placementFamily hf h).term (0 : Fin 1)).expression) :
    (M.restrictedDiagram W h).totalMap x (atom c) hf = (M.classDiagram h).map ht := by
  have g : (W.rename h).functor.map (contextMap x (atom c) f) =
      termArrow (x := W.normalizedInput h x) (c := W.collarInput h c) t.erase := by
    rw [← k.inducesMap hf h, d]
    exact ((termArrow_eq ..).mpr rfl).symm
  change (M.classDiagram h).map ((worldMap W h).active (act _ _ hf)) = _
  simp only [g]

section
variable {a c : Color}
variable {f : (atom a).toInputs ⟶ (atom c).toInputs} (hf : Inputs.Total f)
variable {e : Manifold.Collars.OrientedEmbedding (chamberSpace O a) (chamberSpace O c)}
    (k : W.Realized (atom a) c f (fun _ => e))

private def realizedUnary (h : PhaseMode) (hf : Inputs.Total f)
    (k : W.Realized (atom a) c f (fun _ => e)) :
    UnaryExpression (W.collarInput h a) (W.collarInput h c) where
  expression := ((k.placementFamily hf h).term (0 : Fin 1)).expression
  uses := (Placement.used_expression _).trans (k.used hf h _)

private theorem realizedUnary_vacuumExpr :
    (realizedUnary h hf k).act (vacuumExpr W h a) = vacuumExpr W h c := by
  refine Expression.Vacuum.unique ?_ (vacuumExpr_vacuum ..)
  unfold UnaryExpression.act
  dsimp only [realizedUnary]
  apply Expression.Vacuum.placement
  intro i
  obtain rfl : i = (0 : Fin 1) := Fin.eq_zero i
  exact vacuumExpr_vacuum ..

private theorem realizedUnary_uno (D : EmptyBoundaryOps) :
    (realizedUnary h hf k).uno = D.one h (chamber O a) (chamber O c) e := by
  refine PhasedTangle.phasedUnary_span ?_ emptyTangle ?_
  · obtain ⟨_, g, j⟩ := (k.has hf h ()).filmed
    rw [(D.unary_supported ..).1]
    exact congrArg Manifold.Collars.OrientedEmbedding.f (((realizedUnary h hf k).uno_e _ g).trans j)
  · rw [D.unary_empty]
    have g := (realizedUnary h hf k).act_wire (vacuumExpr W h a)
    rw [realizedUnary_vacuumExpr, vacuumExpr_wire, vacuumExpr_wire] at g
    exact g.symm

include k in
theorem via_fiberLabels :
    ∃ t, Comparison
      (M.includeFiber W h a ≫ strict ((M.restrictedDiagram W h).totalMap (atom a) (atom c) hf))
      ((R.diskAction.unaryPlacementAction h (chamber O a) (chamber O c) e).markedMap ≫ M.includeFiber W h c) t ∧
      t emptyTangle = 1 := by
  rw [M.fiberLabels_map _ _ hf k (realizedUnary h hf k).erased rfl,
      PhasedCategories.unaryPlacementAction, R.diskAction_unary_markedMap, ← realizedUnary_uno hf k]
  exact (M.comparisonSpan h).toClassFiber_role (realizedUnary h hf k) (vacuumExpr_wire ..)
    (realizedUnary_vacuumExpr ..)

end

variable {a b c : Color}
variable {f : (pairedColor a b).toInputs ⟶ (atom c).toInputs} (hf : Inputs.Total f)
variable {e : TangleCategory.SplitPlace (chamberSpace O a) (chamberSpace O b) (chamberSpace O c)}
variable {z : SlotAtlas.Placements (pairedColor a b) c O}
  (k : W.Realized (pairedColor a b) c f z)
  (l : z (.inl ()) = e.l) (o : z (.inr ()) = e.r)

private def realizedBinary (h : PhaseMode) (hf : Inputs.Total f)
    (k : W.Realized (pairedColor a b) c f z) :
    BinaryExpression (W.collarInput h a) (W.collarInput h b) (W.collarInput h c) where
  expression := ((k.placementFamily hf h).term (0 : Fin 1)).expression
  uses := (Placement.used_expression _).trans (k.used hf h _)

private theorem realizedBinary_vacuumExpr :
    (realizedBinary h hf k).act (vacuumExpr W h a) (vacuumExpr W h b) = vacuumExpr W h c := by
  refine Expression.Vacuum.unique ?_ (vacuumExpr_vacuum ..)
  unfold BinaryExpression.act
  dsimp only [realizedBinary]
  apply Expression.Vacuum.placement
  intro i
  change Fin 2 at i
  fin_cases i
  · exact vacuumExpr_vacuum ..
  · exact vacuumExpr_vacuum ..

include l o in
private theorem realizedBinary_two (D : EmptyBoundaryOps) :
    (realizedBinary h hf k).two = D.binaryOp h (chamber O a) (chamber O b) (chamber O c) e := by
  refine PhasedTangle.two_span ?_ ?_ emptyTangle emptyTangle ?_
  · obtain ⟨_, g, j⟩ := (k.has hf h (.inl ())).filmed
    rw [(D.binary_supported ..).1]
    exact congrArg Manifold.Collars.OrientedEmbedding.f (((realizedBinary h hf k).two_l _ g).trans
        (j.trans l))
  · obtain ⟨_, g, j⟩ := (k.has hf h (.inr ())).filmed
    rw [(D.binary_supported ..).2.1]
    exact congrArg Manifold.Collars.OrientedEmbedding.f (((realizedBinary h hf k).two_r _ g).trans
        (j.trans o))
  · rw [D.binary_empty]
    have g := (realizedBinary h hf k).act_wire (vacuumExpr W h a) (vacuumExpr W h b)
    rw [realizedBinary_vacuumExpr, vacuumExpr_wire, vacuumExpr_wire, vacuumExpr_wire] at g
    exact g.symm

include k l o in
theorem via_fiberLabels_pair :
    ∃ t, Comparison
      (M.includePairFibers W h a b ≫ strict ((M.restrictedDiagram W h).totalMap (pairedColor a b)
            (atom c) hf))
      ((R.diskAction.binaryOp (R.diskAction.emptyBoundaryOps.binaryOp h (chamber O a) (chamber O b)
              (chamber O c) e)).markedMap ≫
        M.includeFiber W h c) t ∧
      t (emptyTangle, emptyTangle) = 1 := by
  rw [M.fiberLabels_map _ _ hf k (realizedBinary h hf k).erased rfl,
      R.diskAction_binary_markedMap, ← realizedBinary_two hf k l o]
  exact (M.comparisonSpan h).toClassPair_role (realizedBinary h hf k) (vacuumExpr_wire ..)
    (vacuumExpr_wire ..) (realizedBinary_vacuumExpr ..)

end

end OAI.Geometry.Skein.Collar.EquivariantModel

namespace OAI.Geometry.Skein.Collar.EquivariantModel

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open _root_.CategoryTheory Category
open ExoticSphere.Decomposition EnhancedSewing ExoticSphere.CollarSlots ExoticSphere.SlotAction
  OAI.CategoryTheory.DG

variable {r : HeightSplitting} {p : SeamDecomposition r} {O : WestComplement p} {W : SlotAtlas O}
  {S : SpatialAlgebra.PhasePair} {R : S.Reflection} (M : EquivariantModel R) {h : PhaseMode}

open ExoticSphere.SlotAction.ContextPresentation

def realization (M : EquivariantModel R) (W : SlotAtlas O) (h : PhaseMode) :
    GeometricRealization (M.restrictedDiagram W h) R.diskAction h (chamber O) where
  k := M.includeFiber W h
  dk c := (M.comparisonSpan h).dk_toClassFiber (vacuumExpr W h c)
  vac := M.includeFiber_vac
  endomorphismIso c := (M.comparisonSpan h).toClassFiberRibbon (vacuumExpr W h c) emptyTangle (vacuumExpr_wire ..)

theorem phaseCompatible (W : SlotAtlas O) :
    (M.realization W .lifted).CompatibleTransformation (M.realization W .bare) R.forgetfulTransport
      (M.forgetPhase W .lifted) :=
  fun c => M.includeFiber_dimmer (h := .lifted) c

theorem realizesUnary {a c : Color}
    {f : (atom a).toInputs ⟶ (atom c).toInputs}
    {e : Manifold.Collars.OrientedEmbedding (chamberSpace O a) (chamberSpace O c)} (hf : Inputs.Total f)
    (k : W.Realized (atom a) c f (fun _ => e)) :
    (M.realization W h).RepresentsAction a c hf e :=
  M.via_fiberLabels hf k

theorem pair {a b c : Color}
    {f : ((atom a).sum (atom b)).toInputs ⟶ (atom c).toInputs}
    {e : TangleCategory.SplitPlace (chamberSpace O a) (chamberSpace O b) (chamberSpace O c)}
    {z : SlotAtlas.Placements ((atom a).sum (atom b)) c O}
    (hf : Inputs.Total f)
    (k : W.Realized ((atom a).sum (atom b)) c f z)
    (zl : z (.inl ()) = e.l) (zr : z (.inr ()) = e.r) :
    (M.realization W h).Pair a b c hf e :=
  ⟨M.includePairFibers W h a b, M.includePairFibers_split a b, M.includePairFibers_vac a b,
    M.via_fiberLabels_pair hf k zl zr⟩

end

end OAI.Geometry.Skein.Collar.EquivariantModel
