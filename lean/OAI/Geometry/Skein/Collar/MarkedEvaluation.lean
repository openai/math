import OAI.Geometry.ExoticSphere.CollarSlots.GridPlacements
import OAI.Geometry.ExoticSphere.SlotAction.Denominators
import OAI.Geometry.ExoticSphere.SlotAction.SlotGeometry
import OAI.Geometry.ExoticSphere.SlotAction.TensorGenerators
import OAI.Geometry.Skein.Collar.PartialSubstitution
import OAI.Geometry.Skein.Collar.RealizingTuples
import OAI.Geometry.Skein.Collar.VacuumEvaluation

/-!
Inserting a tuple of marked inputs realizes the corresponding geometric evaluation. The comparison
maps preserve its value.
-/

/-! Coordinates for actual row labels. -/

namespace OAI.Geometry.Skein.Collar

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
set_option maxHeartbeats 60000

open _root_.CategoryTheory Category
open ExoticSphere.Decomposition EnhancedSewing ExoticSphere.CollarSlots
  ExoticSphere.CollarSlots.SlotAtlas OAI.CategoryTheory.DG ExoticSphere.SlotAction
  ExoticSphere.SlotAction.GluingSquare ExoticSphere.SlotAction.ContextPresentation

variable {r : HeightSplitting} {p : SeamDecomposition r} {O : WestComplement p}
variable {S : SpatialAlgebra.PhasePair} {R : S.Reflection} (M : EquivariantModel R)
variable (W : SlotAtlas O) {b : Bool}

namespace EquivariantModel

private abbrev liftedRestriction := M.restrictedDiagram W .lifted

private abbrev nils : IsEmpty (Slot (ctx⟦⟧ : TermContext (BoundaryColor .lifted))) :=
  inferInstanceAs (IsEmpty (Fin 0))

private def insertedObject (y : VertexWires b p) (i : (Vertices' b).ι) :
    ClosedExpression (W.collarInput .lifted ((Vertices' b).color i)) :=
  ComparisonSpan.liftConfiguration (vacuumExpr W .lifted (.vertex i)) (y i)

private lemma input_vacuum (i : (Vertices' b).ι) :
    insertedObject W (b := b) (fun _ => emptyTangle) i = vacuumExpr W .lifted (.vertex i) :=
  ComparisonSpan.liftConfiguration_at _ (vacuumExpr_wire ..)

private abbrev word (y : VertexWires b p) :=
  RealizingTuple.fill W .lifted (Vertices' b) (insertedObject W y)

variable (y : VertexWires b p)

def selectedObject : ((M.restrictedDiagram W .lifted).obj (Vertices' b).ctx).Obj :=
  (M.classDiagram .lifted).nullaryObject nils (word W y).pullbackColor

private lemma vignette_look (X : SplitDiagram (TermContext (BoundaryColor .lifted)) DGCat)
    {x z : TermContext (BoundaryColor .lifted)} (f : ctx⟦⟧ ⟶ x) (g : x ⟶ z) :
    X.mapObj g (X.nullaryObject nils f) = X.nullaryObject nils (f ≫ g) := by
  rw [SplitDiagram.nullaryObject, ← X.mapObj_active, ← X.mapObj_comp,
    X.mapObj_active (Active.of_isEmpty nils)]
  rfl

lemma selectedObject_ear (i) :
    (M.restrictedDiagram W .lifted).componentAt (Vertices' b) i (M.selectedObject W y) =
      ((M.realization W .lifted).k (.vertex i)).obj (y i) := by
  unfold restrictedDiagram
  rw [SplitDiagram.componentAt, SplitDiagram.familyMap, PreservesCuts.pull_mapObj, selectedObject,
      vignette_look,
    RealizingTuple.pullbackColor_pin]
  rfl

lemma selectedObject_vacuum (b : Bool) :
    M.selectedObject W (b := b) (fun _ => emptyTangle) =
      (M.restrictedDiagram W .lifted).distinguishedObj (Vertices' b).ctx := by
  rw [← M.nullaryObject_vacuumTuple, selectedObject]
  refine congrArg _ (RealizingTuple.pin_joint fun i => ?_)
  rw [RealizingTuple.pullbackColor_pin, RealizingTuple.projectionAt, vacuumTuple,
      ← Functor.map_comp, LinearGrammar.eq_vacuumMap (_ ≫ _)]
  change termArrow (x := ctx⟦⟧) (c := W.collarInput .lifted (.vertex i))
    (insertedObject W _ i).erase = _
  rw [input_vacuum]
  exact (termArrow_eq ..).mpr (vacuumTuple_term W .lifted ctx⟦Color.vertex i⟧
    (0 : Fin 1) (vacuumExpr_vacuum ..)).symm

def realizationClosedExpression : ClosedExpression (W.collarInput .lifted (.ambient b)) :=
  (word W y).substitute (W.realized_weave b) (total_glueVertices b)

lemma realizationClosedExpression_wire :
    (realizationClosedExpression W y).wire = W.vertexRow b y := by
  refine (RealizingTuple.orbit ..).unique ?_
  have e : (fun i => ClosedExpression.wire ((word W y).expressions i)) = y :=
    funext fun _ => ComparisonSpan.liftConfiguration_wire ..
  rw [e]
  exact W.row_orbit b y

lemma realizationClosedExpression_toClasses :
    ((M.comparisonSpan .lifted).toClasses _).obj (realizationClosedExpression W y) =
      (fromVertices (M.restrictedDiagram W .lifted) b).obj (M.selectedObject W y) := by
  change (M.classDiagram .lifted).closedTermValue (c := W.collarInput .lifted (.ambient b))
      (realizationClosedExpression W y).erase = _
  rw [realizationClosedExpression, SplitDiagram.closedTermValue, RealizingTuple.erase_mount]
  exact (M.classDiagram .lifted).nullaryObject_comp nils _
    ((worldMap W .lifted).active (act _ _ (total_glueVertices b)))

lemma realization_vacuum (b : Bool) :
    realizationClosedExpression W (b := b) (fun _ => emptyTangle) = vacuumExpr W .lifted
      (.ambient b) := by
  refine RealizingTuple.forgetLabelsPhase _ _ _ fun i => ?_
  change Expression.Vacuum (insertedObject W _ i)
  rw [input_vacuum]
  exact vacuumExpr_vacuum ..

private abbrev band := ctx⟦W.collarInput .lifted .band⟧

private abbrev variableExpression := Expression.var (band W).color (0 : Fin 1)

private def chosenExpression :
    (i : (VerticesWithBand' b).ι) → Expression (band W).color (W.collarInput .lifted
        ((VerticesWithBand' b).color i))
  | .inl i => ClosedExpression.weaken (insertedObject W y i) (band W)
  | .inr _ => variableExpression W

private lemma unique_input_of_mem_used {i} {j} (u : j ∈ (chosenExpression W y i).used) :
    i = .inr () := by
  cases i with
  | inl i =>
    rw [chosenExpression, ClosedExpression.release_used] at u
    exact u.elim
  | inr => rfl

private def chosenRealization : RealizingTuple W (band W) (VerticesWithBand' b) where
  expressions := chosenExpression W y
  disjointUses := fun _ _ _ f g => (unique_input_of_mem_used W y f).trans (unique_input_of_mem_used W y g).symm

private abbrev closedRealization : RealizingTuple W (h := .lifted) ctx⟦⟧ (VerticesWithBand' b) :=
  RealizingTuple.fill W _ _ (fun
    | .inl i => insertedObject W y i
    | .inr _ => vacuumExpr W .lifted .band)

variable (a : Incidence b)

def insertedExpression :
    UnaryExpression (W.collarInput .lifted .band) (W.collarInput .lifted (.ambient b)) where
  expression := (chosenRealization W y).substitute (W.realized_insertBand a) (total_insertBand a)
  uses := Set.eq_univ_of_forall fun i => RealizingTuple.used (chosenRealization W y) _ _ (.inr ()) <| by
    change i ∈ (variableExpression W).used
    rw [variableExpression, Expression.used_var]
    exact Fin.eq_zero i

lemma insertedExpression_vacuumExpr :
    (insertedExpression W y a).act (vacuumExpr W .lifted .band) =
      realizationClosedExpression W y := by
  refine Eq.trans (RealizingTuple.follow (chosenRealization W y) _ _ (closedRealization W y) _ _
    (fun | .inl i => ClosedExpression.sub_weaken_closed _ (geometricArrow (vacuumExpr W .lifted .band))
         | .inr _ => Expression.one_sub _ _ (.v (0 : Fin 1)))) ?_
  refine Expression.ext_has fun l u => ?_
  rw [realizationClosedExpression, RealizingTuple.legs, RealizingTuple.legs]
  constructor
  · rintro ⟨i|i,g⟩
    · exact ⟨i, g⟩
    obtain ⟨_, h, _⟩ := g
    exact False.elim (Set.eq_empty_iff_forall_notMem.mp
      (vacuumExpr_vacuum W .lifted .band) _ h)
  · rintro ⟨i, g⟩
    exact ⟨.inl i, g⟩

lemma insertedExpression_uno :
    (insertedExpression W y a).uno = (W.rowSlot b y a.s).val := by
  refine PhasedTangle.phasedUnary_span ?_ emptyTangle ?_
  · obtain ⟨g, h⟩ := (insertedExpression W y a).mem_zero
    rw [(insertedExpression W y a).uno_e _ h, rowSlot_e]
    obtain ⟨i, u, k, j⟩ := (RealizingTuple.legs (chosenRealization W y) _ _ _ _).mp h
    have gi : i = .inr () := unique_input_of_mem_used W y ⟨u, k⟩
    subst i

    change (variableExpression W).HasLeg _ _ at k
    rw [variableExpression, Expression.var, Expression.HasLeg, Expression.legs_one,
        Set.mem_singleton_iff] at k
    cases k
    exact congrArg Manifold.Collars.OrientedEmbedding.f j.symm
  · have e := (insertedExpression W y a).act_wire (vacuumExpr W .lifted .band)
    rw [insertedExpression_vacuumExpr, realizationClosedExpression_wire, vacuumExpr_wire] at e
    exact e.symm.trans (W.rowSlot b y a.s).prop.symm

open RealizingTuple

private abbrev restrictionMap :=
  changeOfColors.rename.preservesSlots.toPreservesCuts.comp (worldMap W .lifted)

private abbrev render (x y : ContextPresentation SignedColor) (f : x.toInputs ⟶ y.toInputs) :=
  (changeOfColors.rename.functor ⋙ (W.rename .lifted).functor).map (x.contextMap y f)

private lemma cat (x y z : ContextPresentation SignedColor) (f : x.toInputs ⟶ y.toInputs)
    (g : y.toInputs ⟶ z.toInputs) :
    render W x y f ≫ render W y z g = render W x z (f ≫ g) := by
  rw [render, render, render, contextMap_comp, Functor.map_comp]

private lemma un (x : ContextPresentation SignedColor) :
    render W x x (𝟙 _) = 𝟙 _ := by rw [render,contextMap_id,CategoryTheory.Functor.map_id]

private lemma projectionAt_eq_map (x : ContextPresentation SignedColor) (i) :
    projectionAt W .lifted (x.post VertexColor.color) i =
      render W x (ContextPresentation.atom _) (x.projection i) := by
  rw [render, Functor.comp_map, ← contextMap_post, ContextPresentation.projection,
      changeOfColors.arrow_pick]
  rfl

private abbrev left (b : Bool) :=
  render W (GluingSquare.VerticesWithBand b) (Vertices b) ((Vertices b).fst bandContext)

private abbrev right (b : Bool) :=
  render W (GluingSquare.VerticesWithBand b) bandContext ((Vertices b).snd bandContext)

private lemma cut (b : Bool) : Cuts (EquivariantModel.left W b) (EquivariantModel.right W b) :=
  (restrictionMap W).cuts ((Vertices b).cuts bandContext)

private lemma left_pin (i) :
    projectionAt W .lifted (VerticesWithBand' b) (.inl i) =
      EquivariantModel.left W b ≫ projectionAt W .lifted (Vertices' b) i := by
  rw [EquivariantModel.left, projectionAt_eq_map, projectionAt_eq_map, cat, fst_projection]
  rfl

private lemma right_pin (b : Bool) :
    projectionAt W .lifted (VerticesWithBand' b) (.inr ()) =
      EquivariantModel.right W b := by
  have e : bandContext.projection () = 𝟙 _ := Inputs.hom_ext fun _ => term_projection _ _
  rw [projectionAt_eq_map, ← snd_projection, e, comp_id]
  rfl

private lemma joint {x} {f g : x ⟶ W.normalizedInput .lifted (VerticesWithBand' b)}
    (l : f ≫ EquivariantModel.left W b = g ≫ EquivariantModel.left W b)
    (r : f ≫ EquivariantModel.right W b = g ≫ EquivariantModel.right W b) :
    f = g := by
  apply pin_joint
  rintro (i|⟨⟩)
  · rw [left_pin, ← assoc, l, assoc]
  · rw [right_pin, r]

private def toEmpty : band W ⟶ ctx⟦⟧ :=
  ⟨fun i => Fin.elim0 i, fun {i} => Fin.elim0 i⟩

private lemma insertion_left :
    (chosenRealization W y).pullbackColor ≫ EquivariantModel.left W b =
      toEmpty W ≫ (word W y).pullbackColor := by
  refine pin_joint (W := W) (h := .lifted) (z := Vertices' b) fun i => ?_
  rw [assoc, ← left_pin, pullbackColor_pin, assoc, pullbackColor_pin]
  rw [show (chosenRealization W y).expressions (.inl i) = ClosedExpression.weaken
      ((word W y).expressions i) (band W) from rfl,
      ClosedExpression.release_erase]
  exact termArrow_comp _ (toEmpty W)

private lemma insertion_right :
    (chosenRealization W y).pullbackColor ≫ EquivariantModel.right W b = 𝟙 _ := by
  rw [← right_pin, pullbackColor_pin]
  refine (termArrow_eq ..).mpr ?_
  rfl

private lemma active : Active (chosenRealization W y).pullbackColor := by
  intro s
  have h :
      s ∈ CategoryTheory.DG.live ((chosenRealization W y).pullbackColor ≫
          EquivariantModel.right W b) := by
    rw [insertion_right]
    exact Active.id _ _
  exact live_comp_le _ _ h

private lemma toEmptyCuts : Cuts (toEmpty W) (𝟙 _) := by
  constructor
  · convert TermContext.projects_select (x := band W) (y := ctx⟦⟧) (fun i => Fin.elim0 i)
      (fun {i} => Fin.elim0 i) (fun i => Fin.elim0 i) using 1
    exact TermContext.hom_ext (fun i => Fin.elim0 i)
  · exact MorphismProperty.id_mem ..
  · rw [live_id]
    ext s
    exact ⟨fun _ ⟨i, _⟩ => Fin.elim0 i, fun _ => trivial⟩

private abbrev empty : ContextPresentation SignedColor := ContextPresentation.nil

private abbrev nullaryArrow := render W empty bandContext (Inputs.zero _ _)

private abbrev side (b : Bool) :=
  render W (Vertices b) (GluingSquare.VerticesWithBand b) ((Vertices b).toInputs.left _)

private lemma side_nullaryArrow :
    (word W y).pullbackColor ≫ EquivariantModel.side W b = nullaryArrow W ≫
      (chosenRealization W y).pullbackColor := by
  apply joint W
  · have q : nullaryArrow W ≫ toEmpty W = 𝟙 _ := TermContext.hom_ext fun i => Fin.elim0 i
    rw [assoc, assoc, insertion_left, ← assoc (nullaryArrow _), q, id_comp]
    have e : EquivariantModel.side W b ≫ EquivariantModel.left W b = 𝟙 _ :=
      (cat ..).trans ((congrArg _ (Inputs.left_fst ..)).trans (un ..))
    rw [e]; exact comp_id _
  · rw [assoc, assoc, insertion_right]
    refine Eq.trans ?_ (comp_id (nullaryArrow W)).symm
    have q : (word W y).pullbackColor ≫ render W (Vertices b) empty (Inputs.zero _ _) = 𝟙 _ :=
      TermContext.hom_ext fun i => Fin.elim0 i
    have d := cat W (Vertices b) empty bandContext (Inputs.zero _ _) (Inputs.zero _ _)
    rw [Inputs.zero_comp] at d
    have e :
        EquivariantModel.side W b ≫ EquivariantModel.right W b = render W (Vertices b) empty
          (Inputs.zero _ _) ≫ nullaryArrow W :=
      (cat ..).trans ((congrArg _ (Inputs.left_snd ..)).trans d.symm)
    rw [e, ← assoc, q]; exact id_comp _

private lemma nullaryArrow_wisp :
    (signedColor (M.liftedRestriction W)).distinguishedObj bandContext.ctx =
      (M.classDiagram .lifted).nullaryObject nils (nullaryArrow W) := by
  unfold nullaryArrow render
  rw [LinearGrammar.eq_vacuumMap (empty.contextMap bandContext _)]
  rfl

private abbrev insertionMap := (M.classDiagram .lifted).map (active W y)

private lemma liftCharge_selectedObject
    (s : VacuumCharge (signedColor (M.liftedRestriction W)) bandContext) :
    s.liftCharge (Vertices b) (M.selectedObject W y) = s.cell.map (M.insertionMap W y) := by
  apply s.liftCharge_entry
  · exact entry_left _ nils _ _ (toEmptyCuts W)
      (cut W b) (active W y) (insertion_left W y) (insertion_right W y)
  · rw [selectedObject, nullaryArrow_wisp]
    refine ((M.classDiagram .lifted).nullaryObject_comp nils _
      ((restrictionMap W).active (act (Vertices b) (GluingSquare.VerticesWithBand b) (Inputs.total_left _ _)))).symm.trans ?_
    refine (congrArg _ (side_nullaryArrow W y)).trans ?_
    exact (M.classDiagram .lifted).nullaryObject_comp nils _ (active W y)

private lemma through :
    (M.classDiagram .lifted).map (insertedExpression W y a).erased =
      M.insertionMap W y ≫ (M.liftedRestriction W).totalMap (VerticesWithBand' b) (Ambient b)
        (total_insertBand a) := by
  refine Eq.trans ?_ ((M.classDiagram .lifted).map_comp (active W y)
    ((worldMap W .lifted).active (act _ _ (total_insertBand a))))
  have e :
      termArrow (x := band W) (c := W.collarInput .lifted (.ambient b))
        (insertedExpression W y a).expression.erase =
      (chosenRealization W y).pullbackColor ≫ (W.rename .lifted).functor.map
        ((VerticesWithBand' b).contextMap (Ambient b) (insertBand a)) :=
    erase_mount ..
  simp only [e]

theorem map_insertedExpression_eq_variableEnd (s : VacuumCharge (signedColor (M.restrictedDiagram W .lifted))
      bandContext)
    (hs : s.TurnInvariant) :
    s.cell.map ((M.classDiagram .lifted).map (insertedExpression W y a).erased) =
      ((s.vertexAction b).variableEnd (M.selectedObject W y) a).map
        (fromVertices (M.restrictedDiagram W .lifted) b) := by
  rw [through, BasedEnd₀.map_comp, ← M.liftCharge_selectedObject W y s]
  exact s.cameo hs _ _

end EquivariantModel

end

end OAI.Geometry.Skein.Collar

namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
set_option maxHeartbeats 50000

open _root_.CategoryTheory Category OAI.CategoryTheory.DG OAI.Geometry.ExoticSphere.SlotAction

namespace CategoryTheory.DG.DGCat

variable {A B : DG.DGCat} {I : Type}

lemma qff_liftToInduced {f : A ⟶ B} (h : QuasiFullyFaithful f) (s : I → B.Obj) (r e) :
    QuasiFullyFaithful (liftToInduced s f r e) := by
  apply QuasiFullyFaithful.left _ (qff_inducedInclusion s)
  rw [liftToInduced_point]
  exact h

lemma point_objectEnd (s : I → A.Obj) (i : I) (x : End₀ A (s i)) :
    (BasedEnd₀.mk (A := induced s) i x).map (inducedInclusion s) = BasedEnd₀.mk (A := A)
      (s i) x := by
  erw [BasedEnd₀.map_mk, BasedEnd₀.ext_mk]
  apply BigradedDG.Morita.DegreeZeroEnd.unique
  erw [mapEnd₀_cls]
  open OAI.Algebra.BigradedComplex BigradedDG in
    change mapH (Cochain.id _) _ = _
    rw [mapH_id]
    rfl

end CategoryTheory.DG.DGCat

namespace Geometry.ExoticSphere.SlotAction.PolynomialAction

variable {A B : DGCat} {P : Type}

def takeFrom (u : PolynomialAction P (UnderlyingDG B))
    {f : A ⟶ B} (h : DGCat.QuasiFullyFaithful f) : PolynomialAction P (UnderlyingDG A) where
  eval i :=
    (AlgEquiv.ofBijective _ (h.mapEnd₀ i)).symm.toAlgHom.comp (u.eval (f.obj i))

lemma takeFrom_preservedBy (u : PolynomialAction P (UnderlyingDG B))
    {f : A ⟶ B} (h : DGCat.QuasiFullyFaithful f) :
    (u.takeFrom h).PreservedBy u (CategoryTheory.BigradedDG.Morita.toQuasiFunctor f) := by
  rw [preservedBy_variableEnd]
  intro i p
  rw [variableEnd, BasedEnd₀.map_mk, variableEnd, BasedEnd₀.ext_mk]
  exact (AlgEquiv.ofBijective _ (h.mapEnd₀ i)).apply_symm_apply _

lemma variableEnd_sub (u : PolynomialAction P (UnderlyingDG A)) {I : Type} (s : I → A.Obj) (i p) :
    (variableEnd (A := DGCat.induced s) (u.sub s) i p).map (DGCat.inducedInclusion s) =
      u.variableEnd (s i) p :=
  DGCat.point_objectEnd ..

end Geometry.ExoticSphere.SlotAction.PolynomialAction

namespace Geometry.Skein.Collar.EquivariantModel

open ExoticSphere.Decomposition EnhancedSewing ExoticSphere.CollarSlots
  ExoticSphere.CollarSlots.SlotAtlas ExoticSphere.SlotAction ExoticSphere.SlotAction.GluingSquare
  ExoticSphere.Sweep

variable {r : HeightSplitting} {p : SeamDecomposition r} {O : WestComplement p}
variable {S : SpatialAlgebra.PhasePair} {R : S.Reflection}
variable (M : EquivariantModel R)
variable (W : SlotGeometry O) (b : Bool)

abbrev geometricFiber (R : S.Reflection) (W : SlotGeometry O) (b : Bool) :=
  DGCat.induced (A := (R.diskAction.C (nil .lifted (ambientPiece O b))).toCategory) (W.vertexRow b)

abbrev sourceFiber :=
  DGCat.induced (A := ((M.comparisonSpan .lifted).closedFiber (W.toSlotAtlas.collarInput .lifted
          (.ambient b))).toCategory)
    (realizationClosedExpression W.toSlotAtlas (b := b))

abbrev inputFiber :=
  DGCat.induced (A := (M.restrictedDiagram W.toSlotAtlas .lifted).obj (Vertices' b).ctx)
    (M.selectedObject W.toSlotAtlas (b := b))

abbrev classObject (y : VertexWires b p) :=
  (fromVertices (M.restrictedDiagram W.toSlotAtlas .lifted) b).obj
    (M.selectedObject W.toSlotAtlas y)

abbrev classFiber :=
  DGCat.induced (A := (M.restrictedDiagram W.toSlotAtlas .lifted).obj (Ambient b).ctx)
    (M.classObject W b)

abbrev includeSource :
    M.sourceFiber W b ⟶ ((M.comparisonSpan .lifted).closedFiber (W.toSlotAtlas.collarInput .lifted
          (.ambient b))).toCategory :=
  DGCat.inducedInclusion _

abbrev includeObjects (R : S.Reflection) (W : SlotGeometry O) (b : Bool) :
    geometricFiber R W b ⟶ (R.diskAction.C (nil .lifted (ambientPiece O b))).toCategory :=
  DGCat.inducedInclusion _

abbrev includeInputs :
    M.inputFiber W b ⟶ (M.restrictedDiagram W.toSlotAtlas .lifted).obj (Vertices' b).ctx :=
  DGCat.inducedInclusion _

abbrev includeClasses :
    M.classFiber W b ⟶ (M.restrictedDiagram W.toSlotAtlas .lifted).obj (Ambient b).ctx :=
  DGCat.inducedInclusion _

def toGeometricFiber : M.sourceFiber W b ⟶ geometricFiber R W b :=
  DGCat.liftToInduced _ (M.includeSource W b ≫ (M.comparisonSpan .lifted).toGeometric _) id
    (realizationClosedExpression_wire W.toSlotAtlas)

def toClassFiber : M.sourceFiber W b ⟶ M.classFiber W b :=
  DGCat.liftToInduced _ (M.includeSource W b ≫ (M.comparisonSpan .lifted).toClasses _) id
    (M.realizationClosedExpression_toClasses W.toSlotAtlas)

def toClassFromInput : M.inputFiber W b ⟶ M.classFiber W b :=
  DGCat.liftToInduced _ (M.includeInputs W b ≫ fromVertices _ b) id fun _ => rfl

lemma toGeometricFiber_mark :
    M.toGeometricFiber W b ≫ includeObjects R W b =
      M.includeSource W b ≫ (M.comparisonSpan .lifted).toGeometric _ :=
  DGCat.liftToInduced_point ..

lemma toClassFiber_mark :
    M.toClassFiber W b ≫ M.includeClasses W b =
      M.includeSource W b ≫ (M.comparisonSpan .lifted).toClasses _ :=
  DGCat.liftToInduced_point ..

lemma toClassFromInput_mark :
    M.toClassFromInput W b ≫ M.includeClasses W b =
      M.includeInputs W b ≫ fromVertices _ b :=
  DGCat.liftToInduced_point ..

lemma ff_toGeometricFiber : DGCat.QuasiFullyFaithful (M.toGeometricFiber W b) :=
  DGCat.qff_liftToInduced ((DGCat.qff_inducedInclusion _).comp
      ((M.comparisonSpan .lifted).dk_toGeometric _).1) _ _ _

lemma ff_toClassFiber : DGCat.QuasiFullyFaithful (M.toClassFiber W b) :=
  DGCat.qff_liftToInduced ((DGCat.qff_inducedInclusion _).comp
      ((M.comparisonSpan .lifted).dk_toClasses _).1) _ _ _

variable {pin : CategoryTheory.BigradedDG.Morita.DegreeZeroClass
    (ExoticSphere.AnnularWords.vacuumEnd ExoticSphere.AnnularWords.models R.diskAction) ()}
variable {D : CylinderOps}
variable (rho : SweepCompatibility D pin)
variable (s : VacuumCharge (signedColor (M.restrictedDiagram W.toSlotAtlas .lifted)) bandContext)

abbrev geometricEvaluation : PolynomialAction (Incidence b) (UnderlyingDG (geometricFiber R W b)) :=
  ((W.slotAction rho b).rename Incidence.s).sub (W.zeroWidthWire b D)

abbrev sourceEvaluation : PolynomialAction (Incidence b) (UnderlyingDG (M.sourceFiber W b)) :=
  (geometricEvaluation W b rho).takeFrom (M.ff_toGeometricFiber W b)

abbrev inputEvaluation : PolynomialAction (Incidence b) (UnderlyingDG (M.inputFiber W b)) :=
  (s.vertexAction b).sub _

def classEvaluation : PolynomialAction (Incidence b) (UnderlyingDG (M.classFiber W b)) where
  eval y := (DGCat.mapEnd₀ (M.toClassFiber W b) y).comp ((M.sourceEvaluation W b rho).eval y)

lemma preserves_geometricEvaluation :
    (M.sourceEvaluation W b rho).PreservedBy (geometricEvaluation W b rho)
      (CategoryTheory.BigradedDG.Morita.toQuasiFunctor (M.toGeometricFiber W b)) :=
  PolynomialAction.takeFrom_preservedBy _ _

lemma preserves_classEvaluation :
    (M.sourceEvaluation W b rho).PreservedBy (M.classEvaluation W b rho)
      (CategoryTheory.BigradedDG.Morita.toQuasiFunctor (M.toClassFiber W b)) :=
  (PolynomialAction.preservedBy_variableEnd ..).mpr fun _ _ => rfl

lemma sourceEvaluation_compatible : (M.sourceEvaluation W b rho).AlmostCentral :=
  ((M.preserves_geometricEvaluation W b rho).almostCentral_iff
    ((DGCat.qff_iff_quasiFunctor _).mp (M.ff_toGeometricFiber W b))).mpr
      ((((W.slotAction_almost rho b).precomp _).sub _).sub _)

lemma classEvaluation_compatible : (M.classEvaluation W b rho).AlmostCentral :=
  ((M.preserves_classEvaluation W b rho).almostCentral_iff
    ((DGCat.qff_iff_quasiFunctor _).mp (M.ff_toClassFiber W b))).mp
      (M.sourceEvaluation_compatible W b rho)

attribute [local irreducible] CategoryTheory.BigradedDG.Cochain.coh
abbrev markedClass (R : S.Reflection) (pin : CategoryTheory.BigradedDG.Morita.DegreeZeroClass
      (ExoticSphere.AnnularWords.vacuumEnd ExoticSphere.AnnularWords.models R.diskAction) ()) :
    BasedEnd₀ (R.diskAction.C (nil .lifted torusCylinder)).toCategory :=
  ⟨emptyTangle, pin.val, pin.degree⟩

private lemma map_phasedUnary_of_send_eq {u v : PhasedSite .lifted} (f : UnaryOp u v)
    (x : EnhancedSewing.PhasedTangle u) (p : DGCat.End₀ (R.diskAction.C u).toCategory x)
    {y : EnhancedSewing.PhasedTangle v} (q : DGCat.End₀ (R.diskAction.C v).toCategory y)
    (e : f.obj x = y)
    (g : ExoticSphere.SlotAction.send R.diskAction f e p.cls = q.cls) :
    (BasedEnd₀.mk (A := (R.diskAction.C u).toCategory) x p).map (SpatialAlgebra.phasedUnary
        (S.globalDiagram .lifted) f) =
      BasedEnd₀.mk (A := (R.diskAction.C v).toCategory) y q := by
  subst y
  exact BasedEnd₀.mapMarked_eq (B := (R.diskAction.C v).toCategory) _ _ g

private lemma spatialEvaluation_unary (y : VertexWires b p) (a : Incidence b) :
    (markedClass R pin).map (SpatialAlgebra.phasedUnary (S.globalDiagram .lifted)
        (insertedExpression W.toSlotAtlas y a).uno) =
      ((geometricEvaluation W b rho).variableEnd y a).map (includeObjects R W b) := by
  rw [insertedExpression_uno, PolynomialAction.variableEnd]
  refine Eq.trans ?_ (DGCat.point_objectEnd _ _ _).symm
  apply map_phasedUnary_of_send_eq _ _ _ _ (W.rowSlot b y a.s).prop
  change _ = ((W.slotAction rho b).rename Incidence.s).var (W.zeroWidthWire b D y) a
  rw [PolynomialAction.var_rename, W.slotAction_zeroWidthWire]

private abbrev liftedMarkedClass (pin : CategoryTheory.BigradedDG.Morita.DegreeZeroClass
      (ExoticSphere.AnnularWords.vacuumEnd ExoticSphere.AnnularWords.models R.diskAction) ()) :
    BasedEnd₀ ((M.comparisonSpan .lifted).closedFiber (W.collarInput .lifted .band)).toCategory :=
  (markedClass R pin).mapMarked ((M.comparisonSpan .lifted).liftToClosed
      (vacuumExpr W.toSlotAtlas .lifted .band))

private lemma liftedMarkedClass_site :
    (M.liftedMarkedClass W pin).obj = vacuumExpr W.toSlotAtlas .lifted .band :=
  ComparisonSpan.liftConfiguration_at _ (vacuumExpr_wire W.toSlotAtlas .lifted .band)

private lemma liftedMarkedClass_raw :
    (M.liftedMarkedClass W pin).map ((M.comparisonSpan .lifted).toGeometric _) =
      markedClass R pin := by
  rw [liftedMarkedClass, BasedEnd₀.map, ← BasedEnd₀.mapMarked_comp,
      ComparisonSpan.liftToClosed_toGeometric]
  exact BasedEnd₀.mapMarked_id (markedClass R pin)

private lemma sourceEvaluation_unary (y : VertexWires b p) (a : Incidence b) :
    (M.liftedMarkedClass W pin).map ((M.comparisonSpan .lifted).unaryMap
        (insertedExpression W.toSlotAtlas y a)) =
      ((M.sourceEvaluation W b rho).variableEnd y a).map (M.includeSource W b) := by
  refine BasedEnd₀.cancel ((M.comparisonSpan .lifted).dk_toGeometric _).1 ?_ ?_
  · rw [BasedEnd₀.map_obj, liftedMarkedClass_site, ComparisonSpan.unaryMap_obj, insertedExpression_vacuumExpr]; rfl
  rw [← BasedEnd₀.map_comp, ComparisonSpan.unaryMap_toGeometric, BasedEnd₀.map_comp,
      liftedMarkedClass_raw,
    ← BasedEnd₀.map_comp, ← M.toGeometricFiber_mark, BasedEnd₀.map_comp]
  rw [(PolynomialAction.preservedBy_variableEnd ..).mp (M.preserves_geometricEvaluation W b rho) y
      a]
  exact spatialEvaluation_unary W b rho y a

variable (st : s.TurnInvariant)
variable (cell : (markedClass R pin).mapMarked ((M.realization W.toSlotAtlas .lifted).k .band) =
    s.cell)

include cell in
private lemma liftedMarkedClass_toClasses :
    (M.liftedMarkedClass W pin).map ((M.comparisonSpan .lifted).toClasses _) = s.cell := by
  rw [liftedMarkedClass, BasedEnd₀.map, ← BasedEnd₀.mapMarked_comp]
  exact cell

include st cell in
lemma preserves_inputEvaluation :
    (M.inputEvaluation W b s).PreservedBy (M.classEvaluation W b rho)
      (CategoryTheory.BigradedDG.Morita.toQuasiFunctor (M.toClassFromInput W b)) := by
  rw [PolynomialAction.preservedBy_variableEnd]
  intro y a
  refine BasedEnd₀.cancel (f := M.includeClasses W b) (DGCat.qff_inducedInclusion _) rfl ?_
  rw [← BasedEnd₀.map_comp, toClassFromInput_mark, BasedEnd₀.map_comp]
  have l : ((M.inputEvaluation W b s).variableEnd y a).map (M.includeInputs W b) =
      (s.vertexAction b).variableEnd (M.selectedObject W.toSlotAtlas y) a :=
    PolynomialAction.variableEnd_sub (s.vertexAction b) _ y a
  have q :=
    (PolynomialAction.preservedBy_variableEnd ..).mp (M.preserves_classEvaluation W b rho) y a
  rw [l, ← M.map_insertedExpression_eq_variableEnd W.toSlotAtlas y a s st,
      ← M.liftedMarkedClass_toClasses W s cell,
    ← BasedEnd₀.map_comp, ← ComparisonSpan.unaryMap_toClasses, BasedEnd₀.map_comp,
    M.sourceEvaluation_unary W b rho y a, ← BasedEnd₀.map_comp, ← M.toClassFiber_mark, BasedEnd₀.map_comp, q]
  rfl

private lemma equivalent_of_componentwise {X : SplitDiagram (TermContext Color) DGCat}
    (g : SegalReplacement X)
    (x : ContextPresentation Color) (i j)
    (h : ∀ a, (X.obj ctx⟦x.color a⟧).bundled.Isomorphic (X.componentAt x a i)
        (X.componentAt x a j)) :
    (X.obj x.ctx).bundled.Isomorphic i j := by
  apply CategoryTheory.BigradedDG.Morita.BundledCategory.Isomorphic.lift
    (F := DGCat.quasiFunctor (g.f.app _))
    ((DGCat.qff_iff_quasiFunctor _).mp (g.weakEquivalence x.ctx).1)
  apply (g.fullyFaithfulSurjSplits.axes x).isomorphic
  intro a
  erw [g.f.componentAt, g.f.componentAt]
  exact (h a).map (DGCat.quasiFunctor (g.f.app _))

lemma selectedObject_like [HasSegalReplacements]
    (x : ((M.restrictedDiagram W.toSlotAtlas .lifted).obj (Vertices' b).ctx).Obj) :
    ∃ y, ((M.restrictedDiagram W.toSlotAtlas .lifted).obj (Vertices' b).ctx).bundled.Isomorphic x
      (M.selectedObject W.toSlotAtlas (b := b) y) := by
  choose y _ h using fun i : (Vertices' b).ι =>
    ((M.realization W.toSlotAtlas .lifted).dk _).cover ((M.restrictedDiagram W.toSlotAtlas .lifted).componentAt (Vertices' b) i x)
  obtain ⟨g⟩ := HasSegalReplacements.realize (M.restrictedDiagram W.toSlotAtlas .lifted)
    (fun _ _ _ _ _ c => DGCat.DKEquivalence.morita (M.restrictedDiagram_segal c))
  refine ⟨y, equivalent_of_componentwise g (Vertices' b) _ _ fun i => ?_⟩
  rw [selectedObject_ear]
  exact ⟨(h i).iso⟩

end Geometry.Skein.Collar.EquivariantModel

end

end OAI
