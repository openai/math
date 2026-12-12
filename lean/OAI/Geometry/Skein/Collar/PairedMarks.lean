import OAI.Geometry.Skein.Collar.BinaryExpressions
import OAI.Geometry.Skein.Collar.ComparisonSpan

/-!
The comparison span identifies paired marked objects with the spatial binary action. Restriction
along legs tracks occurrences under substitution.
-/

/-! Paired marked values. -/

namespace OAI.Geometry.Skein.Collar

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory Opposite
open OAI.CategoryTheory.DG SpatialAlgebra EnhancedSewing

attribute [local instance] DGCat.relativeDK

variable {h : PhaseMode}

section
variable {J : Type*} [Category* J] [HasProjections J]
variable (P : SplitDiagram J DGCat) {x y z w : J}

lemma split_nullaryObject {p : x ⟶ y} {q : x ⟶ z}
    (c : Cuts p q) (e : IsEmpty (Slot w)) (t : w ⟶ x) :
    (P.split c).obj (P.nullaryObject e t) =
      (P.nullaryObject e (t ≫ p), P.nullaryObject e (t ≫ q)) := by
  have d : Cuts (𝟙 w) (𝟙 w) :=
    ⟨proj_id _, proj_id _, Set.ext fun i => (e.false i).elim⟩
  let := (HasObjectLabels.unique_obj P e).some
  refine (DGCat.obj_congr (P.natural d c (Active.of_isEmpty (f := t) e)
      (Active.of_isEmpty (f := t ≫ p) e)
      (Active.of_isEmpty (f := t ≫ q) e) (by rw [id_comp]) (by rw [id_comp]))
    ((P.unit e).inv.obj ())).trans ?_
  exact Prod.ext (congrArg (P.map (Active.of_isEmpty (f := t ≫ p) e)).obj
    (Subsingleton.elim ..)) (congrArg (P.map (Active.of_isEmpty (f := t ≫ q) e)).obj
    (Subsingleton.elim ..))

end

variable {a b c : BoundaryColor h}

namespace BinaryExpression

variable (t : BinaryExpression a b c)

def act (x : ClosedExpression a) (y : ClosedExpression b) : ClosedExpression c :=
  t.expression.sub (includePair x y) (fun {_ _ i} => Fin.elim0 i)

lemma active : Active (geometricArrow t.expression) :=
  active_geometricArrow _ t.uses

lemma erased :
    Active (termArrow (x := ctx⟦a, b⟧) (c := c) t.expression.erase) :=
  active_termArrow _ t.uses

lemma act_wire (x : ClosedExpression a) (y : ClosedExpression b) :
    (t.act x y).wire = t.two.obj x.wire y.wire := by
  apply (PhasedTangle.basedTangleEquiv _).injective
  apply PhasedTangle.DecoratedTangle.ext
  change (Expression.configuration (ι := Fin 0) (t.act x y)).field =
    (PhasedTangle.decoratedTangle _).field
  unfold act
  rw [Expression.configuration_field, Expression.sub_actOnField]
  exact (t.two_act x.wire y.wire _
    (Expression.configuration_field (ι := Fin 0) x).symm
    (Expression.configuration_field (ι := Fin 0) y).symm).symm

end BinaryExpression

def geometricPair (x : ClosedExpression a) (y : ClosedExpression b) :
    geometricContext ctx⟦⟧ ⟶ geometricContext ctx⟦a, b⟧ :=
  ⟨BinaryExpression.includePair x y, fun {_ _ i} => Fin.elim0 i⟩

lemma BinaryExpression.geometricArrow_act (t : BinaryExpression a b c)
    (x : ClosedExpression a) (y : ClosedExpression b) :
    geometricArrow (t.act x y) = geometricPair x y ≫ geometricArrow t.expression :=
  (geometricArrow_eq ..).mpr rfl

def classPair (x : SubstitutionSystem.Term ctx⟦⟧ a) (y : SubstitutionSystem.Term ctx⟦⟧ b) :
    ctx⟦⟧ ⟶ ctx⟦a, b⟧ :=
  ⟨BinaryExpression.includePair x y, fun {_ _ i} => Fin.elim0 i⟩

lemma erase_geometricPair (x : ClosedExpression a) (y : ClosedExpression b) :
    (erase h).raw.map (geometricPair x y) = classPair (a := a) (b := b) x.erase y.erase := by
  refine TermContext.hom_ext ?_
  intro i
  change Fin 2 at i
  fin_cases i <;> rfl

def splitPair (a b : BoundaryColor h) :
    ContextPartition (geometricContext ctx⟦a, b⟧) (geometricContext ctx⟦a⟧)
      (geometricContext ctx⟦b⟧) :=
  let c := ContextPartition.first a ctx⟦b⟧
  ⟨c.leftIndex, c.rightIndex, c.left_mono, c.right_mono,
    (fun i => congrArg GeometricColor.mk (c.left_color i)),
    (fun i => congrArg GeometricColor.mk (c.right_color i)), c.parts⟩

lemma splitPair_fst (a b : BoundaryColor h) :
    (erase h).raw.map (splitPair a b).fst = (ContextPartition.first a ctx⟦b⟧).fst :=
  TermContext.hom_ext fun i => by obtain rfl := Subsingleton.elim (α := Fin 1) i 0; rfl

lemma splitPair_snd (a b : BoundaryColor h) :
    (erase h).raw.map (splitPair a b).snd = (ContextPartition.first a ctx⟦b⟧).snd :=
  TermContext.hom_ext fun i => by obtain rfl := Subsingleton.elim (α := Fin 1) i 0; rfl

lemma geometricPair_fst (x : ClosedExpression a) (y : ClosedExpression b) :
    geometricPair x y ≫ (splitPair a b).fst = geometricArrow x :=
  ((geometricArrow_eq ..).mpr (SubstitutionSystem.var_sub (0 : Fin 2)
    _ (geometricPair x y).apart).symm).symm

lemma geometricPair_snd (x : ClosedExpression a) (y : ClosedExpression b) :
    geometricPair x y ≫ (splitPair a b).snd = geometricArrow y :=
  ((geometricArrow_eq ..).mpr (SubstitutionSystem.var_sub (1 : Fin 2)
    _ (geometricPair x y).apart).symm).symm

namespace ComparisonSpan
variable {F : GlobalDiagram h} {E : SplitDiagram (TermContext (BoundaryColor h)) DGCat}
  (S : ComparisonSpan F E)

lemma segal_pointDiagram : S.pointDiagram.Segal := by
  have h := S.isLocal.labelledDiagram.segal.pull (project_constantFamily_unit_preservesCuts h)
  intro x y z p q c
  rw [← WeakEq.left (g := S.spatialComparison.app y ⊗ₘ S.spatialComparison.app z)
    (WeakEq.tensor (S.we_spatialComparison y) (S.we_spatialComparison z)), ← S.spatialComparison.split, WeakEq.right (S.we_spatialComparison x)]
  exact h c

def doubleClosedLabel (x : ClosedExpression a × ClosedExpression b) :
    (S.pointDiagram.obj (geometricContext ctx⟦a, b⟧)).Obj :=
  S.pointDiagram.nullaryObject (isEmpty_vacuum h) (geometricPair x.1 x.2)

/-- Strict DG category on literal pairs. -/
def pairFiber (a b : BoundaryColor h) :
    CategoryTheory.BigradedDG.Morita.IndexedCategory (ClosedExpression a × ClosedExpression b) :=
  (CategoryTheory.BigradedDG.Morita.IndexedCategory.ofCategory (S.pointDiagram.obj
        (geometricContext ctx⟦a, b⟧))).restrict S.doubleClosedLabel

def includePairFiber (a b : BoundaryColor h) :
    (S.pairFiber a b).toCategory ⟶ S.pointDiagram.obj (geometricContext ctx⟦a, b⟧) :=
  DGCat.inducedInclusion S.doubleClosedLabel

lemma doubleClosedLabel_peel (x : ClosedExpression a × ClosedExpression b) :
    (S.pointDiagram.splitPartition (splitPair a b)).obj (S.doubleClosedLabel x) =
      (S.closedLabel x.1, S.closedLabel x.2) := by
  rw [SplitDiagram.splitPartition, doubleClosedLabel, split_nullaryObject, geometricPair_fst,
      geometricPair_snd]
  rfl

def separate (a b : BoundaryColor h) :
    (S.pairFiber a b).toCategory ⟶ (S.closedFiber a).toCategory ⊗ (S.closedFiber b).toCategory :=
  DGCat.liftToInduced
    (A := S.pointDiagram.obj (geometricContext ctx⟦a⟧) ⊗ S.pointDiagram.obj
        (geometricContext ctx⟦b⟧))
    (Prod.map S.closedLabel S.closedLabel)
    (S.includePairFiber a b ≫ S.pointDiagram.splitPartition (splitPair a b))
    id S.doubleClosedLabel_peel

@[reassoc]
lemma separate_include (a b : BoundaryColor h) :
    S.separate a b ≫ (S.includeClosedFiber a ⊗ₘ S.includeClosedFiber b) =
      S.includePairFiber a b ≫ S.pointDiagram.splitPartition (splitPair a b) := by
  rw [includeClosedFiber, includeClosedFiber, DGCat.inducedInclusion_tensor]
  exact DGCat.liftToInduced_point ..

theorem dk_separate (a b : BoundaryColor h) :
    DGCat.DKEquivalence (S.separate a b) := by
  constructor
  · refine DGCat.QuasiFullyFaithful.left ?_ (WeakEq.tensor (S.we_includeClosedFiber a)
        (S.we_includeClosedFiber b)).1
    erw [S.separate_include]
    exact DGCat.QuasiFullyFaithful.comp (DGCat.qff_inducedInclusion _) (S.segal_pointDiagram _).1
  · exact fun x => ⟨x, ⟨DGCat.HCategory.toIso (Iso.refl _)⟩⟩

instance (a b : BoundaryColor h) : IsIso (MarkedDG.strict (S.separate a b)) :=
  ((MarkedDG.qff_strict _).mpr (S.dk_separate a b).1).isIso Function.bijective_id

lemma we_includePairFiber (a b : BoundaryColor h) :
    WeakEq (S.includePairFiber a b) := by
  erw [← WeakEq.left (S.segal_pointDiagram (splitPair a b).cuts), ← S.separate_include]
  exact WeakEq.comp (S.dk_separate a b) (WeakEq.tensor (S.we_includeClosedFiber a)
      (S.we_includeClosedFiber b))

private theorem classComparison_obj₂ (x : ClosedExpression a × ClosedExpression b) :
    (S.includePairFiber a b ≫ S.classComparison.app _).obj x =
      E.nullaryObject (inferInstanceAs (IsEmpty (Fin 0)))
        (classPair (a := a) (b := b) x.1.erase x.2.erase) :=
  (SplitDiagram.nullaryObject_natural S.classComparison (isEmpty_vacuum h)
      (geometricPair x.1 x.2)).trans
    (congrArg (E.nullaryObject _) (erase_geometricPair x.1 x.2))

/-- Strict functor into erasure on this pair of slots. -/
def toClassesPair (a b : BoundaryColor h) :
    (S.pairFiber a b).toCategory ⟶ E.obj ctx⟦a, b⟧ :=
  replaceObjectMap (S.includePairFiber a b ≫ S.classComparison.app _) _ S.classComparison_obj₂

lemma toClassesPair_eq (a b : BoundaryColor h) :
    S.toClassesPair a b = S.includePairFiber a b ≫ S.classComparison.app _ :=
  retitle_eq ..

theorem dk_toClassesPair (a b : BoundaryColor h) : DGCat.DKEquivalence (S.toClassesPair a b) := by
  rw [S.toClassesPair_eq]
  exact WeakEq.comp (S.we_includePairFiber a b) (S.we_classComparison _)

@[reassoc]
theorem separate_toClasses (a b : BoundaryColor h) :
    S.separate a b ≫ (S.toClasses a ⊗ₘ S.toClasses b) =
      S.toClassesPair a b ≫ E.splitPartition (ContextPartition.first a ctx⟦b⟧) := by
  rw [S.toClasses_eq, S.toClasses_eq, ← tensorHom_comp_tensorHom,
    S.separate_include_assoc, S.toClassesPair_eq, assoc]
  unfold SplitDiagram.splitPartition
  rw [← S.classComparison.split]
  change _ ≫ _ ≫ E.split ((erase h).preservesSlots_raw.cuts (splitPair a b).cuts) = _
  simp only [splitPair_fst, splitPair_snd]

variable (t : BinaryExpression a b c)

lemma doubleClosedLabel_act (x : ClosedExpression a × ClosedExpression b) :
    (S.pointDiagram.map t.active).obj (S.doubleClosedLabel x) =
      S.closedLabel (t.act x.1 x.2) := by
  unfold closedLabel doubleClosedLabel
  rw [BinaryExpression.geometricArrow_act, SplitDiagram.nullaryObject_comp _ _ _ t.active]

def binaryMap :
    (S.pairFiber a b).toCategory ⟶ (S.closedFiber c).toCategory :=
  DGCat.liftToInduced S.closedLabel
    (S.includePairFiber a b ≫ S.pointDiagram.map t.active)
    (fun x => t.act x.1 x.2)
    (S.doubleClosedLabel_act t)

@[reassoc]
lemma binaryMap_include :
    S.binaryMap t ≫ S.includeClosedFiber c = S.includePairFiber a b ≫ S.pointDiagram.map t.active :=
  DGCat.liftToInduced_point ..

@[reassoc]
theorem binaryMap_toClasses :
    S.binaryMap t ≫ S.toClasses c = S.toClassesPair a b ≫ E.map t.erased := by
  erw [S.toClasses_eq, S.toClassesPair_eq, S.binaryMap_include_assoc t,
    S.classComparison.natural t.active, assoc]
  change _ ≫ _ ≫ E.map ((erase h).preservesSlots_raw.active t.active) = _
  simp only [erase_geometricArrow]

def binaryAction :
    (S.closedFiber a).indexed ⊗ (S.closedFiber b).indexed ⟶ (S.closedFiber c).indexed :=
  pairedAction (S.separate a b) (S.binaryMap t)

@[reassoc]
lemma separate_binaryAction :
    MarkedDG.strict (S.separate a b) ≫ S.binaryAction t = MarkedDG.strict (S.binaryMap t) :=
  pairedAction_pre ..

end ComparisonSpan

end

end OAI.Geometry.Skein.Collar

namespace OAI.Geometry.Skein.Collar

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory Opposite
open OAI.CategoryTheory.DG SpatialAlgebra EnhancedSewing

attribute [local instance] DGCat.relativeDK

variable {h : PhaseMode}

namespace ComparisonSpan

open BinaryExpression SpatialAlgebra.Index SpatialAlgebra.BinaryArrow

variable {a b c : BoundaryColor h}

def representativePair (a b : BoundaryColor h) :
    (projectAtUnit h).obj (geometricContext ctx⟦a, b⟧) ⟶ binaryArrow (bool a b) :=
  event (𝟙 _)
    (includePair (Operation.var (fin a b) 0) (Operation.var (fin a b) 1)) (by
      intro i k j hj hk
      change Fin 2 at i k j
      fin_cases i <;> fin_cases k
      · rfl
      · exact absurd ((show j = 0 from hj).symm.trans (show j = 1 from hk)) (by decide)
      · exact absurd ((show j = 1 from hj).symm.trans (show j = 0 from hk)) (by decide)
      · rfl)

lemma representativePair_active (a b : BoundaryColor h) : Active (representativePair a b) := by
  rw [Index.active_iff]
  intro i
  change Fin 2 at i
  fin_cases i
  · exact ⟨(0 : Fin 2), rfl⟩
  · exact ⟨(1 : Fin 2), rfl⟩

lemma representativePair_lhs (a b : BoundaryColor h) :
    representativePair a b ≫ lhs _ = (projectAtUnit h).map (splitPair a b).fst ≫
      representative a := by
  unfold lhs representative
  refine Index.ext rfl fun i => ?_
  rw [operations_comp_projectComponent, operations_comp_projectComponent]
  exact (ExpressionFamily.operation_var Topology.Prism.unit (ctx⟦a, b⟧).color (0 : Fin 2)).symm

lemma representativePair_rhs (a b : BoundaryColor h) :
    representativePair a b ≫ rhs _ = (projectAtUnit h).map (splitPair a b).snd ≫
      representative b := by
  unfold rhs representative
  refine Index.ext rfl fun i => ?_
  rw [operations_comp_projectComponent, operations_comp_projectComponent]
  exact (ExpressionFamily.operation_var Topology.Prism.unit (ctx⟦a, b⟧).color (1 : Fin 2)).symm

lemma pin_representativePair (a b : BoundaryColor h) :
    (fun i => (inputVar (bool a b) i).sub _ (Index.disjointUses (representativePair a b))) =
      boolInputs a b := by
  funext i
  cases i
  · exact Operation.var_sub (0 : Fin 2) _ _
  · exact Operation.var_sub (1 : Fin 2) _ _

lemma projectAtUnit_double (t : BinaryExpression a b c) :
    (projectAtUnit h).map (geometricArrow t.expression) ≫ representative c =
      representativePair a b ≫ BinaryArrow.arrow t.operationFamily := by
  unfold representative
  refine Index.ext rfl fun i => ?_
  rw [operations_comp_projectComponent]
  change t.operation = (t.operationFamily.total.sub _ (BinaryArrow.disjointUses _)).sub _
    (Index.disjointUses (representativePair a b))
  erw [t.operationFamily.total.sub_sub _ (BinaryArrow.disjointUses _) _
      (Index.disjointUses (representativePair a b))
    (by rw [pin_representativePair]; exact in_disjointUses _ _)]
  simp only [pin_representativePair]
  exact t.operationFamily_operation.symm

variable {F : GlobalDiagram h} {E : SplitDiagram (TermContext (BoundaryColor h)) DGCat}
variable (S : ComparisonSpan F E)

def toSpatialPair (a b : BoundaryColor h) :
    (S.pairFiber a b).toCategory ⟶ (SpatialAlgebra.labelledDiagram F).obj (binaryArrow (BinaryExpression.bool a b)) :=
  S.includePairFiber a b ≫ S.spatialComparison.app _ ≫ (SpatialAlgebra.labelledDiagram F).map
    (representativePair_active a b)

@[reassoc]
lemma toGeometric_passage (a : BoundaryColor h) :
    S.toGeometric a ≫ includeGeometricFiber F a.site =
      S.includeClosedFiber a ≫ S.spatialComparison.app _ ≫ (SpatialAlgebra.labelledDiagram F).map
        (representative_active a) := by
  rw [S.toGeometric_eq, assoc, S.present_passage]

lemma representative_peel (F : GlobalDiagram h) (a b : BoundaryColor h) :
    (SpatialAlgebra.labelledDiagram F).map (representativePair_active a b) ≫ (SpatialAlgebra.labelledDiagram F).split (cuts _) =
      ((project_constantFamily_unit_preservesCuts h).pullObj (SpatialAlgebra.labelledDiagram F)).splitPartition (splitPair a b) ≫
        ((SpatialAlgebra.labelledDiagram F).map (representative_active a) ⊗ₘ (SpatialAlgebra.labelledDiagram F).map
            (representative_active b)) :=
  (SpatialAlgebra.labelledDiagram F).natural ((project_constantFamily_unit_preservesCuts h).cuts (splitPair a b).cuts)
    (cuts _) (representativePair_active a b) (representative_active a) (representative_active b)
    (representativePair_lhs a b) (representativePair_rhs a b)

lemma separate_toSpatialPair (a b : BoundaryColor h) :
    S.separate a b ≫ ((S.toGeometric a ≫ includeGeometricFiber F a.site) ⊗ₘ (S.toGeometric b ≫
          includeGeometricFiber F b.site)) =
      S.toSpatialPair a b ≫ (SpatialAlgebra.labelledDiagram F).split (cuts _) := by
  rw [S.toGeometric_passage, S.toGeometric_passage, ← tensorHom_comp_tensorHom,
    S.separate_include_assoc, ← tensorHom_comp_tensorHom]
  erw [← S.spatialComparison.split_assoc]
  rw [toSpatialPair, assoc, assoc, representative_peel]

lemma binaryMap_toSpatialPair (t : BinaryExpression a b c) :
    S.binaryMap t ≫ S.toGeometric c ≫ includeGeometricFiber F c.site =
      S.toSpatialPair a b ≫ (SpatialAlgebra.labelledDiagram F).map (BinaryArrow.active t.operationFamily) := by
  rw [S.toGeometric_passage, S.binaryMap_include_assoc, S.spatialComparison.natural_assoc t.active,
      toSpatialPair, assoc, assoc]
  congr 2
  change (SpatialAlgebra.labelledDiagram F).map ((project_constantFamily_unit_preservesCuts h).active t.active) ≫ _ = _
  rw [← SplitDiagram.map_comp, ← SplitDiagram.map_comp]
  simp only [projectAtUnit_double]

open OAI.CategoryTheory.DG.MarkedDG (strict strict_comp strict_tensor)

lemma binaryAction_passage (t : BinaryExpression a b c) :
    S.binaryAction t ≫ strict (S.toGeometric c ≫ includeGeometricFiber F c.site) =
      (strict (S.toGeometric a ≫ includeGeometricFiber F a.site) ⊗ₘ strict (S.toGeometric b ≫
            includeGeometricFiber F b.site)) ≫
      S.isLocal.labeledPair t.operationFamily :=
  have := S.isLocal.iso_split (cuts (BinaryExpression.bool a b))
  pairedAction_natural (S.separate a b) (S.binaryMap t)
    (s' := (SpatialAlgebra.labelledDiagram F).split (cuts (BinaryExpression.bool a b)))
    (t' := (SpatialAlgebra.labelledDiagram F).map (BinaryArrow.active t.operationFamily))
    (S.separate_toSpatialPair a b) (S.binaryMap_toSpatialPair t)

lemma stageTwo_passage (t : BinaryExpression a b c) :
    S.isLocal.phasedBinary t.two ≫ strict (includeGeometricFiber F c.site) =
      (strict (includeGeometricFiber F a.site) ⊗ₘ strict (includeGeometricFiber F b.site)) ≫
        S.isLocal.labeledPair t.operationFamily := by
  rw [← t.two_operationFamily]
  unfold includeGeometricFiber
  erw [strict_comp, strict_comp, IsLocal.phasedBinary_enter_assoc, IsLocal.pair_enter_assoc,
    IsLocal.fiberPair_enter]
  rw [← assoc, ← assoc, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
  simp only [strict_comp, assoc]
  rfl

@[reassoc]
theorem binaryAction_toGeometric (t : BinaryExpression a b c) :
    S.binaryAction t ≫ strict (S.toGeometric c) =
      (strict (S.toGeometric a) ⊗ₘ strict (S.toGeometric b)) ≫ S.isLocal.phasedBinary t.two := by
  erw [← cancel_mono (strict (includeGeometricFiber F c.site)), assoc, ← strict_comp,
    binaryAction_passage, assoc, S.stageTwo_passage]
  rw [← assoc, tensorHom_comp_tensorHom, strict_comp, strict_comp]

end ComparisonSpan

end

end OAI.Geometry.Skein.Collar

namespace OAI.Geometry.Skein.Collar.ComparisonSpan

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open _root_.CategoryTheory Category MonoidalCategory
open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.MarkedDG SpatialAlgebra EnhancedSewing

variable {h : PhaseMode}
variable {F : GlobalDiagram h} {E : SplitDiagram (TermContext (BoundaryColor h)) DGCat}
variable (S : ComparisonSpan F E) {a b c : BoundaryColor h}

theorem dk_toGeometric_strict (a) : DKEquivalence (strict (S.toGeometric a)) :=
  (dk_strict _).mpr (S.dk_toGeometric a)

open scoped Classical in

def liftConfiguration (s : ClosedExpression a) (x : EnhancedSewing.PhasedTangle a.site) :
    ClosedExpression a :=
  if x = s.wire then s else (ClosedExpression.wire_surj a x).choose

theorem liftConfiguration_wire (s : ClosedExpression a) (x : EnhancedSewing.PhasedTangle a.site) :
    (liftConfiguration s x).wire = x := by
  unfold liftConfiguration; split
  · exact Eq.symm ‹_›
  · exact (ClosedExpression.wire_surj a x).choose_spec

theorem liftConfiguration_at (s : ClosedExpression a) {x : EnhancedSewing.PhasedTangle a.site}
    (e : s.wire = x) :
    liftConfiguration s x = s := by
  rw [liftConfiguration, ite_eq_left e.symm]

def liftToClosed (s : ClosedExpression a) :
    (phasedFiber F a.site).indexed ⟶ (S.closedFiber a).indexed :=
  (S.dk_toGeometric_strict a).qff.lift (𝟙 _) (liftConfiguration s)
    (fun x => (liftConfiguration_wire s x).symm)

theorem liftToClosed_obj (s : ClosedExpression a) (x) :
    (S.liftToClosed s).obj x = liftConfiguration s x := rfl

@[reassoc]
theorem liftToClosed_toGeometric (s : ClosedExpression a) :
    S.liftToClosed s ≫ strict (S.toGeometric a) = 𝟙 _ :=
  QuasiFullyFaithful.lift_comp ..

theorem dk_liftToClosed (s : ClosedExpression a) : DKEquivalence (S.liftToClosed s) := by
  apply (S.dk_toGeometric_strict a).of_comp_left
  rw [liftToClosed_toGeometric]
  exact dk_of_iso _

def toClassFiber (s : ClosedExpression a) :
    (phasedFiber F a.site).indexed ⟶ (E.obj ctx⟦a⟧).marked :=
  S.liftToClosed s ≫ strict (S.toClasses a)

theorem dk_toClassFiber (s : ClosedExpression a) : DKEquivalence (S.toClassFiber s) :=
  (S.dk_liftToClosed s).comp ((dk_strict _).mpr (S.dk_toClasses a))

theorem toClassFiber_obj (s : ClosedExpression a) (x) :
    (S.toClassFiber s).obj x = E.closedTermValue (c := a) (liftConfiguration s x).erase := rfl

theorem via_toClassFiber {A : MarkedDG} {s : ClosedExpression a}
    {f : A ⟶ (E.obj ctx⟦a⟧).marked} {g : A ⟶ (phasedFiber F a.site).indexed}
    {x : A.Obj}
    (l : A ⟶ (S.closedFiber a).indexed)
    (lf : l ≫ strict (S.toClasses a) = f)
    (lg : l ≫ strict (S.toGeometric a) = g) (ls : l.obj x = s) :
    ∃ p, Comparison f (g ≫ S.toClassFiber s) p ∧ p x = 1 := by
  subst f g s
  rw [toClassFiber, ← assoc]
  have ff := (S.dk_toGeometric_strict a).qff
  obtain ⟨p, hp, n⟩ := ff.comparison_lift (a := l)
    (b := (l ≫ strict (S.toGeometric a)) ≫ S.liftToClosed (l.obj x))
    (comparison_one.mpr (by rw [assoc, liftToClosed_toGeometric, comp_id]))
  have hp1 : p x = 1 := by
    apply ff.arrowUnit_inj (hp.representsIso x) ?_ ?_
    · exact ArrowUnit.representsIso_one.mpr (liftConfiguration_at _ rfl).symm
    · rw [n x, map_one]; rfl

  exact ⟨_, hp.post _, by rw [hp1, map_one]⟩

theorem toClassFiber_role {s : ClosedExpression a} {t : ClosedExpression b}
    (u : UnaryExpression a b)
    {x} (hx : s.wire = x) (e : u.act s = t) :
    ∃ p, Comparison
      (S.toClassFiber s ≫ strict (E.map u.erased))
      (strict (phasedUnary F u.uno) ≫ S.toClassFiber t) p ∧ p x = 1 := by
  apply S.via_toClassFiber (S.liftToClosed s ≫ strict (S.unaryMap u))
  · rw [toClassFiber, assoc, assoc, ← strict_comp, unaryMap_toClasses, strict_comp]
  · rw [assoc, ← strict_comp, unaryMap_toGeometric, strict_comp, liftToClosed_toGeometric_assoc]
  · exact (congrArg u.act (liftConfiguration_at _ hx)).trans e

def pointDiagramTwo (s : ClosedExpression a) (t : ClosedExpression b) :
    (phasedFiber F a.site).indexed ⊗ (phasedFiber F b.site).indexed ⟶ (S.pairFiber a b).indexed :=
  (S.liftToClosed s ⊗ₘ S.liftToClosed t) ≫ inv (strict (S.separate a b))

@[reassoc]
theorem pointDiagramTwo_separate (s : ClosedExpression a) (t : ClosedExpression b) :
    S.pointDiagramTwo s t ≫ strict (S.separate a b) = S.liftToClosed s ⊗ₘ S.liftToClosed t := by
  rw [pointDiagramTwo, assoc, IsIso.inv_hom_id, comp_id]

theorem pointDiagramTwo_obj (s : ClosedExpression a) (t : ClosedExpression b) (x y) :
    (S.pointDiagramTwo s t).obj (x, y) = (liftConfiguration s x, liftConfiguration t y) :=
  congrFun (congrArg Hom.obj (S.pointDiagramTwo_separate s t)) (x, y)

def toClassPair (s : ClosedExpression a) (t : ClosedExpression b) :
    (phasedFiber F a.site).indexed ⊗ (phasedFiber F b.site).indexed ⟶ (E.obj ctx⟦a, b⟧).marked :=
  S.pointDiagramTwo s t ≫ strict (S.toClassesPair a b)

theorem toClassPair_split (s : ClosedExpression a) (t : ClosedExpression b) :
    S.toClassPair s t ≫ strict (E.splitPartition (ContextPartition.first a ctx⟦b⟧)) =
      S.toClassFiber s ⊗ₘ S.toClassFiber t := by
  rw [toClassPair, toClassFiber, toClassFiber, assoc, ← strict_comp, ← separate_toClasses,
      strict_comp, pointDiagramTwo_separate_assoc,
      strict_tensor, tensorHom_comp_tensorHom]

theorem toClassPair_obj {s : ClosedExpression a} {t : ClosedExpression b} {x y} (hx : s.wire = x)
    (hy : t.wire = y) :
    (S.toClassPair s t).obj (x, y) =
      E.nullaryObject (inferInstanceAs (IsEmpty (Fin 0))) (classPair s.erase t.erase) := by
  rw [toClassPair, comp_obj, Function.comp_apply, pointDiagramTwo_obj, liftConfiguration_at _ hx, liftConfiguration_at _ hy]; rfl

theorem toClassPair_role {s : ClosedExpression a} {t : ClosedExpression b} {o : ClosedExpression c}
    (u : BinaryExpression a b c)
    {x y} (hx : s.wire = x) (hy : t.wire = y) (e : u.act s t = o) :
    ∃ p, Comparison (S.toClassPair s t ≫ strict (E.map u.erased))
      (S.isLocal.phasedBinary u.two ≫ S.toClassFiber o) p ∧ p (x, y) = 1 := by
  apply S.via_toClassFiber (S.pointDiagramTwo s t ≫ strict (S.binaryMap u))
  · rw [assoc, ← strict_comp, binaryMap_toClasses, toClassPair, assoc, strict_comp]
  · rw [← separate_binaryAction, pointDiagramTwo_separate_assoc, assoc, binaryAction_toGeometric,
        ← assoc, tensorHom_comp_tensorHom,
        liftToClosed_toGeometric, liftToClosed_toGeometric, id_tensorHom_id, id_comp]
  · rw [comp_obj, Function.comp_apply, pointDiagramTwo_obj, liftConfiguration_at _ hx,
        liftConfiguration_at _ hy]
    exact e

end

end OAI.Geometry.Skein.Collar.ComparisonSpan

namespace OAI.Geometry.Skein.Collar

noncomputable section

set_option backward.isDefEq.respectTransparency false

open EnhancedSewing PhasedTangle Set OAI.CategoryTheory.DG

variable {h : PhaseMode} {ι κ Z : Type}

namespace Expression

variable {a : ι → BoundaryColor h} {b : BoundaryColor h}

def restrictionsAlong (p : Expression a b) (l : Input h ι) (f : b.region.chamber.inside.X → Z) :
    Set ((inputColor a l).region.chamber.inside.X → Z) :=
  {x | ∃ g, p.HasLeg l g ∧ f ∘ g.ambient.f = x}

theorem steps_mem_id (p : Expression a b) (l g) :
    g.ambient.f ∈ p.restrictionsAlong l id ↔ p.HasLeg l g :=
  ⟨fun ⟨_, h, e⟩ => Embedding.ext e ▸ h, fun h => ⟨_, h, rfl⟩⟩

theorem ext_steps {p q : Expression a b}
    (e : ∀ l, p.restrictionsAlong l id = q.restrictionsAlong l id) : p = q := by
  apply ext_has
  intro l g
  rw [← steps_mem_id, ← steps_mem_id, e]

variable [Finite ι]

theorem steps_empty (t : Placement a b) (h : t.used = ∅) (l) (f : _ → Z) :
    t.expression.restrictionsAlong l f = ∅ := by
  apply eq_empty_of_forall_notMem
  rintro _ ⟨g, hg, _⟩
  exact t.has_induction (P := fun _ _ => False) (fun i hi => (show i ∈ (∅ : Set ι) from h ▸ hi)) l g
    hg

theorem steps_sub {c : κ → BoundaryColor h}
    (t : Placement a b) (w : ∀ i, Expression c (a i)) (hw : disjointUses w)
    (l) (f : _ → Z) :
    (t.expression.sub w hw).restrictionsAlong l f =
    ⋃ i : t.used, (w i).restrictionsAlong l (f ∘ (t.leg i.prop).ambient.f) := by
  apply le_antisymm
  · rintro _ ⟨g, hg, rfl⟩
    obtain ⟨x, k, hk, g', hg', rfl⟩ := (has_sub ..).mp hg
    clear hg
    revert x
    refine t.has_induction ?_
    intro i hi v hv
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, _, hv, rfl⟩
  · refine iUnion_subset fun i => ?_
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨_, (has_sub ..).mpr ⟨_, _, t.has i.prop, v, hv, rfl⟩, rfl⟩

end Expression

variable {a b c : BoundaryColor h}

theorem UnaryExpression.steps (t : UnaryExpression a b) (x : ClosedExpression a)
    (p : Placement ctx⟦a⟧.color b)
    (e : t.expression = p.expression) (h₀ : (0 : Fin 1) ∈ p.used)
    (l) (f : _ → Z) :
    Expression.restrictionsAlong (t.act x) l f =
    Expression.restrictionsAlong x l (f ∘ (p.leg h₀).ambient.f) := by
  rw [act, e, Expression.steps_sub]
  apply le_antisymm
  · refine iUnion_subset ?_
    rintro ⟨i, hi⟩
    obtain rfl := Subsingleton.elim (α := Fin 1) i 0
    exact subset_rfl
  · exact fun _ h => mem_iUnion.mpr ⟨⟨(0 : Fin 1), h₀⟩, h⟩

theorem BinaryExpression.steps (t : BinaryExpression a b c) (x : ClosedExpression a)
    (y : ClosedExpression b)
    (p : Placement ctx⟦a, b⟧.color c)
    (e : t.expression = p.expression)
    (h₀ : (0 : Fin 2) ∈ p.used) (h₁ : (1 : Fin 2) ∈ p.used)
    (l) (f : _ → Z) :
    Expression.restrictionsAlong (t.act x y) l f =
    Expression.restrictionsAlong x l (f ∘ (p.leg h₀).ambient.f) ∪ Expression.restrictionsAlong y l
      (f ∘ (p.leg h₁).ambient.f) := by
  rw [act, e, Expression.steps_sub]
  apply le_antisymm
  · refine iUnion_subset ?_
    rintro ⟨i, hi⟩
    fin_cases i
    · exact subset_union_left
    · exact subset_union_right
  · exact union_subset
      (fun _ h => mem_iUnion.mpr ⟨⟨(0 : Fin 2), h₀⟩, h⟩)
      (fun _ h => mem_iUnion.mpr ⟨⟨(1 : Fin 2), h₁⟩, h⟩)

end

end OAI.Geometry.Skein.Collar
