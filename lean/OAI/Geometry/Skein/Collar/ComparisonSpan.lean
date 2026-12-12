import OAI.Geometry.ExoticSphere.Excision.PointedSquares
import OAI.Geometry.Skein.Collar.UnaryExpressions
import OAI.Geometry.Skein.SpatialAlgebra.PhasePair

/-!
The comparison span transports placements and their labels between the geometric and class diagrams.
-/

namespace OAI.Geometry.Skein.Collar

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory Opposite
open OAI.CategoryTheory.DG SpatialAlgebra EnhancedSewing

attribute [local instance] DGCat.relativeDK

variable {h : PhaseMode}

structure ComparisonSpan (F : GlobalDiagram h) (E : SplitDiagram (TermContext (BoundaryColor h))
      DGCat) where
  isLocal : IsLocal F
  familyDiagram : SplitDiagram (TotalContext (FamilyColor h)) DGCat
  spatialMap : familyDiagram ⟶ (tight_project h).toPreservesCuts.pullObj (SpatialAlgebra.labelledDiagram F)
  we_spatialMap : WeakEq spatialMap
  classMap : familyDiagram ⟶ (tight_forgetGeometry h).toPreservesCuts.pullObj E
  we_classMap : WeakEq classMap

abbrev ClosedExpression (a : BoundaryColor h) : Type :=
  Expression ctx⟦⟧.color a

variable {a b : BoundaryColor h}

def ClosedExpression.wire (s : ClosedExpression a) : EnhancedSewing.PhasedTangle a.site :=
  (PhasedTangle.basedTangleEquiv a.site).symm (Expression.configuration (ι := Fin 0) s)

lemma ClosedExpression.wire_surj (a : BoundaryColor h) :
    Function.Surjective (ClosedExpression.wire (a := a)) :=
  (PhasedTangle.basedTangleEquiv a.site).symm.surjective.comp
    (Expression.configuration_surj (ι := Fin 0))

variable {x y : TermContext (BoundaryColor h)}

/-- Literal `GeometricColor` lift of a `BoundaryColor` context. -/
abbrev geometricContext (x : TermContext (BoundaryColor h)) := x.post GeometricColor.mk

def geometricArrow (t : Expression x.color b) :
    geometricContext x ⟶ geometricContext ctx⟦b⟧ :=
  ⟨Fin.cases t (fun i => Fin.elim0 i),
    fun {_ _ _} _ _ => Subsingleton.elim (α := Fin 1) ..⟩

lemma geometricArrow_eq (t : Expression x.color b) (f : geometricContext x ⟶
      geometricContext ctx⟦b⟧) :
    geometricArrow t = f ↔ t = f.term (0 : Fin 1) :=
  ⟨fun h => congrArg (fun g => g.term (0 : Fin 1)) h,
    fun h => TermContext.hom_ext <| by
      intro i
      obtain rfl := Subsingleton.elim (α := Fin 1) i 0
      exact h⟩

lemma erase_geometricArrow (t : Expression x.color b) :
    (erase h).raw.map (geometricArrow t) = termArrow (x := x) (c := b) t.erase :=
  ((termArrow_eq ..).mpr rfl).symm

lemma active_geometricArrow (t : Expression x.color b) (ht : t.used = Set.univ) :
    Active (geometricArrow t) :=
  (TermContext.active_iff _).mpr (fun i => ⟨(0 : Fin 1), show i ∈ t.used from
    ht ▸ Set.mem_univ _⟩)

namespace ComparisonSpan

variable {F : GlobalDiagram h} {E : SplitDiagram (TermContext (BoundaryColor h)) DGCat}
  (S : ComparisonSpan F E)

abbrev atUnit (h : PhaseMode) := Collar.constantFamily h (op Topology.Prism.unit)

abbrev constantFamily_unit_preservesCuts (h : PhaseMode) :=
  (tight_constantFamily h (op Topology.Prism.unit)).toPreservesCuts

def pointDiagram : SplitDiagram (TermContext (GeometricColor h)) DGCat :=
  (constantFamily_unit_preservesCuts h).pullObj S.familyDiagram

def classComparison : S.pointDiagram ⟶
    (erase h).preservesSlots_raw.toPreservesCuts.pullObj E :=
  ((constantFamily_unit_preservesCuts h).pull DGCat).map S.classMap

lemma we_classComparison : WeakEq S.classComparison :=
  fun _ => S.we_classMap _

abbrev projectAtUnit (h : PhaseMode) := atUnit h ⋙ project h

abbrev project_constantFamily_unit_preservesCuts (h : PhaseMode) :=
  ((tight_constantFamily h (op Topology.Prism.unit)).comp (tight_project h)).toPreservesCuts

def spatialComparison : S.pointDiagram ⟶
    (project_constantFamily_unit_preservesCuts h).pullObj (SpatialAlgebra.labelledDiagram F) :=
  ((constantFamily_unit_preservesCuts h).pull DGCat).map S.spatialMap

lemma we_spatialComparison : WeakEq S.spatialComparison :=
  fun _ => S.we_spatialMap _

lemma isEmpty_vacuum (h : PhaseMode) :
    IsEmpty (Slot (geometricContext (h := h) ctx⟦⟧)) :=
  inferInstanceAs (IsEmpty (Fin 0))

def closedLabel (s : ClosedExpression a) : (S.pointDiagram.obj (geometricContext ctx⟦a⟧)).Obj :=
  S.pointDiagram.nullaryObject (isEmpty_vacuum h) (geometricArrow s)

def closedFiber (a : BoundaryColor h) :
    CategoryTheory.BigradedDG.Morita.IndexedCategory (ClosedExpression a) :=
  (CategoryTheory.BigradedDG.Morita.IndexedCategory.ofCategory (S.pointDiagram.obj
        (geometricContext ctx⟦a⟧))).restrict S.closedLabel

def includeClosedFiber (a : BoundaryColor h) :
    (S.closedFiber a).toCategory ⟶ S.pointDiagram.obj (geometricContext ctx⟦a⟧) :=
  DGCat.inducedInclusion S.closedLabel

private theorem classComparison_obj (s : ClosedExpression a) :
    (S.includeClosedFiber a ≫ S.classComparison.app _).obj s = E.closedTermValue (c := a) s.erase :=
  (SplitDiagram.nullaryObject_natural S.classComparison (isEmpty_vacuum h) (geometricArrow s)).trans
    (congrArg (E.nullaryObject _) (erase_geometricArrow s))

def replaceObjectMap {A C : DGCat} (f : A ⟶ C) (g : A.Obj → C.Obj)
    (h : ∀ x, f.obj x = g x) : A ⟶ C :=
  DGCat.liftToInduced (A := C) id f g h

lemma retitle_eq {A C : DGCat} (f : A ⟶ C) (g : A.Obj → C.Obj)
    (h : ∀ x, f.obj x = g x) :
    replaceObjectMap f g h = f :=
  (comp_id (replaceObjectMap f g h)).symm.trans (DGCat.liftToInduced_point ..)

/-- Strict functor into the erasure on this singleton. -/
def toClasses (a : BoundaryColor h) :
    (S.closedFiber a).toCategory ⟶ E.obj ctx⟦a⟧ :=
  replaceObjectMap (S.includeClosedFiber a ≫ S.classComparison.app _)
    (fun (s : ClosedExpression a) => E.closedTermValue (c := a) s.erase) S.classComparison_obj

lemma toClasses_eq (a : BoundaryColor h) :
    S.toClasses a = S.includeClosedFiber a ≫ S.classComparison.app _ :=
  retitle_eq ..

end ComparisonSpan

end

end OAI.Geometry.Skein.Collar

/-! A strict span on actual labels. -/

namespace OAI.Geometry.Skein.Collar

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory Opposite
open OAI.CategoryTheory.DG SpatialAlgebra EnhancedSewing

attribute [local instance] DGCat.relativeDK

variable {h : PhaseMode}

namespace ComparisonSpan

lemma lit_active {J : Type*} [Category* J] [HasProjections J] {x y : J}
    {f : x ⟶ y} (e : live f = Set.univ) : Active f :=
  fun i => show i ∈ live f from e ▸ Set.mem_univ i

lemma map_projects {J : Type*} [Category* J] [HasProjections J]
    (P : SplitDiagram J DGCat) {x y : J} {f : x ⟶ y}
    (h : Active f) (p : Projects f) : IsIso (P.map h) := by
  obtain ⟨rfl, e⟩ := HasProjections.proj_unique p (proj_id x)
    (Set.ext fun i => iff_of_true (h i) (Active.id x i))
  rw [eqToHom_refl, comp_id] at e
  subst f
  rw [P.map_id]
  infer_instance

/-- Go to the literal `SpatialAlgebra` singleton at vertex. -/
def representative (a : BoundaryColor h) :
    (projectAtUnit h).obj (geometricContext ctx⟦a⟧) ⟶ singleton (vertex a.background) :=
  projectComponent ((projectAtUnit h).obj (geometricContext ctx⟦a⟧)) (0 : Fin 1)

lemma representative_projects (a : BoundaryColor h) : Projects (representative a) :=
  projects_projectComponent ..

lemma representative_active (a : BoundaryColor h) : Active (representative a) := by
  apply lit_active
  rw [representative, hasField_projectComponent]
  exact Set.eq_univ_of_forall fun i => Subsingleton.elim (α := Fin 1) i 0

variable {F : GlobalDiagram h} {E : SplitDiagram (TermContext (BoundaryColor h)) DGCat}
variable (S : ComparisonSpan F E) {a : BoundaryColor h}

lemma projected_closedExpression (s : ClosedExpression a)
    (n : ObjectTuple ((projectAtUnit h).obj (geometricContext ctx⟦⟧))) :
    actOnObjects (representative a) (actOnObjects ((projectAtUnit h).map (geometricArrow s)) n) =
      (ofObject (Expression.configuration (ι := Fin 0) s)).singleton := by
  rw [representative, actOnObjects_projectComponent]
  refine congrArg ObjectFamily.singleton (ObjectFamily.ext (fun p => ?_))
  exact Expression.operation_act (ι := Fin 0) s p _

lemma spatialComparison_obj (s : ClosedExpression a) :
    (S.spatialComparison.app (geometricContext ctx⟦a⟧) ≫
      (SpatialAlgebra.labelledDiagram F).map (representative_active a)).obj (S.closedLabel s) =
      (ofObject (Expression.configuration (ι := Fin 0) s)).singleton :=
  (congrArg ((SpatialAlgebra.labelledDiagram F).map (representative_active a)).obj
    (SplitDiagram.nullaryObject_natural S.spatialComparison (isEmpty_vacuum h) (geometricArrow s))).trans
    (projected_closedExpression s _)

def includeGeometricFiber (F : GlobalDiagram h) (s : PhasedSite h) :
    (phasedFiber F s).toCategory ⟶ (SpatialAlgebra.labelledDiagram F).obj (singleton (vertex (PhasedTangle.site s))) :=
  enterPhasedFiber F s ≫ toVertexFiber F _ ≫ enterFiber F _

instance (F : GlobalDiagram h) (s : PhasedSite h) : IsIso (includeGeometricFiber F s) := by
  unfold includeGeometricFiber; infer_instance

lemma passage_obj (s : ClosedExpression a) :
    (includeGeometricFiber F a.site).obj s.wire =
      (ofObject (Expression.configuration (ι := Fin 0) s)).singleton :=
  congrArg (fun x => (ofObject x).singleton)
    ((PhasedTangle.basedTangleEquiv a.site).apply_symm_apply (Expression.configuration
          (ι := Fin 0) s))

def toGeometricFiber (a : BoundaryColor h) :
    S.pointDiagram.obj (geometricContext ctx⟦a⟧) ⟶ (phasedFiber F a.site).toCategory :=
  S.spatialComparison.app _ ≫ (SpatialAlgebra.labelledDiagram F).map (representative_active a) ≫
    inv (includeGeometricFiber F a.site)

@[reassoc]
lemma present_passage (a : BoundaryColor h) :
    S.toGeometricFiber a ≫ includeGeometricFiber F a.site =
      S.spatialComparison.app _ ≫ (SpatialAlgebra.labelledDiagram F).map (representative_active a) := by
  rw [toGeometricFiber, assoc, assoc, IsIso.inv_hom_id, comp_id]

lemma we_present (a : BoundaryColor h) : WeakEq (S.toGeometricFiber a) :=
  have := map_projects (SpatialAlgebra.labelledDiagram F) (representative_active a) (representative_projects a)
  WeakEq.comp (S.we_spatialComparison _) (WeakEq.iso _)

lemma present_obj (s : ClosedExpression a) :
    (S.toGeometricFiber a).obj (S.closedLabel s) = s.wire :=
  (DGCat.obj_bijective (includeGeometricFiber F a.site)).1 <|
    (DGCat.obj_congr (S.present_passage a) (S.closedLabel s)).trans
      ((S.spatialComparison_obj s).trans (passage_obj s).symm)

/-- Strict functor into raw slots. -/
def toGeometric (a : BoundaryColor h) :
    (S.closedFiber a).toCategory ⟶ (phasedFiber F a.site).toCategory :=
  replaceObjectMap (S.includeClosedFiber a ≫ S.toGeometricFiber a) ClosedExpression.wire
    S.present_obj

lemma toGeometric_eq (a : BoundaryColor h) :
    S.toGeometric a = S.includeClosedFiber a ≫ S.toGeometricFiber a :=
  retitle_eq ..

theorem dk_toGeometric (a : BoundaryColor h) : DGCat.DKEquivalence (S.toGeometric a) := by
  constructor
  · rw [S.toGeometric_eq]
    refine (MarkedDG.qff_strict _).mp ?_
    rw [MarkedDG.strict_comp]
    exact MarkedDG.QuasiFullyFaithful.comp ((MarkedDG.qff_strict _).mpr
        (DGCat.qff_inducedInclusion _))
      ((MarkedDG.qff_strict _).mpr (S.we_present a).1)
  · intro y
    obtain ⟨x, rfl⟩ := ClosedExpression.wire_surj a y
    exact ⟨x, ⟨DGCat.HCategory.toIso (Iso.refl _)⟩⟩

theorem we_includeClosedFiber (a : BoundaryColor h) : WeakEq (S.includeClosedFiber a) := by
  rw [← WeakEq.left (S.we_present a), ← S.toGeometric_eq]
  exact S.dk_toGeometric a

theorem dk_toClasses (a : BoundaryColor h) : DGCat.DKEquivalence (S.toClasses a) := by
  rw [S.toClasses_eq]
  exact WeakEq.comp (S.we_includeClosedFiber a) (S.we_classComparison _)

end ComparisonSpan

end

end OAI.Geometry.Skein.Collar

/-! Unary transport, strictly. -/

namespace OAI.Geometry.Skein.Collar

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory Opposite
open OAI.CategoryTheory.DG SpatialAlgebra EnhancedSewing

attribute [local instance] DGCat.relativeDK

variable {h : PhaseMode}

variable {a b c : BoundaryColor h}

namespace UnaryExpression
variable (t : UnaryExpression a b)

def act (x : ClosedExpression a) : ClosedExpression b :=
  t.expression.sub (Fin.cases x (fun i => Fin.elim0 i))
    (fun {_ _ i} => Fin.elim0 i)

lemma geometricArrow_act (x : ClosedExpression a) :
    geometricArrow (t.act x) = geometricArrow x ≫ geometricArrow t.expression :=
  (geometricArrow_eq ..).mpr rfl

lemma active : Active (geometricArrow t.expression) :=
  active_geometricArrow _ t.uses

lemma erased :
    Active (termArrow (x := ctx⟦a⟧) (c := b) t.expression.erase) :=
  active_termArrow _ t.uses

lemma act_wire (x : ClosedExpression a) :
    (t.act x).wire = t.uno.obj x.wire := by
  apply (PhasedTangle.basedTangleEquiv _).injective
  apply PhasedTangle.DecoratedTangle.ext
  change (Expression.configuration (ι := Fin 0) (t.act x)).field =
    (PhasedTangle.decoratedTangle _).field
  unfold act
  rw [Expression.configuration_field, Expression.sub_actOnField]
  exact (t.uno_act x.wire _ (Expression.configuration_field (ι := Fin 0) x).symm).symm

end UnaryExpression

namespace ComparisonSpan

variable {F : GlobalDiagram h} {E : SplitDiagram (TermContext (BoundaryColor h)) DGCat}
variable (S : ComparisonSpan F E) (t : UnaryExpression a b)

lemma closedLabel_act (x : ClosedExpression a) :
    (S.pointDiagram.map t.active).obj (S.closedLabel x) = S.closedLabel (t.act x) := by
  unfold closedLabel
  rw [t.geometricArrow_act, SplitDiagram.nullaryObject_comp _ _ _ t.active]

def unaryMap : (S.closedFiber a).toCategory ⟶ (S.closedFiber b).toCategory :=
  DGCat.liftToInduced S.closedLabel
    (S.includeClosedFiber a ≫ S.pointDiagram.map t.active) t.act (S.closedLabel_act t)

lemma unaryMap_obj (x : ClosedExpression a) : (S.unaryMap t).obj x = t.act x := rfl

@[reassoc]
lemma unaryMap_include :
    S.unaryMap t ≫ S.includeClosedFiber b = S.includeClosedFiber a ≫ S.pointDiagram.map t.active :=
  DGCat.liftToInduced_point ..

@[reassoc]
theorem unaryMap_toClasses :
    S.unaryMap t ≫ S.toClasses b = S.toClasses a ≫ E.map t.erased := by
  erw [S.toClasses_eq, S.toClasses_eq, S.unaryMap_include_assoc t,
    S.classComparison.natural t.active, assoc]
  change _ ≫ _ ≫ E.map ((erase h).preservesSlots_raw.active t.active) = _
  simp only [erase_geometricArrow]

section ComponentProjections

variable {P : Topology.Prism} {U : Signatures h} {T : Decorations U}
variable {x y : Index T}

lemma operations_comp_projectComponent (f : x ⟶ y) (i) (k) :
    Index.operations (f ≫ projectComponent y i) k = Index.operations f i :=
  Operation.var_sub i (Index.operations f) (Index.disjointUses f)

lemma operations_projectComponent_comp_unary (i) {b : Color T x.cell} (g : Unary (x.colors i) b)
    (k : Fin 1) :
    Index.operations (projectComponent x i ≫ g.toArrow) k = g.atInput x.colors i := by
  obtain rfl := Subsingleton.elim k 0
  refine (Unary.sub_atInput (u := fun _ : Fin 1 => x.colors i) (0 : Fin 1) g
    (Index.operations (projectComponent x i)) (Index.disjointUses _)).trans ?_
  change g.post (Operation.var x.colors i) = _
  rw [← Unary.atInput_id, Unary.post_atInput, Unary.id_seq]

end ComponentProjections

lemma projectAtUnit_unaryExpression :
    (projectAtUnit h).map (geometricArrow t.expression) ≫ representative b =
      representative a ≫ (vertexUnary (PhasedTangle.phasedUnary t.uno)).toArrow := by
  rw [t.uno_unary]
  unfold representative
  refine Index.ext rfl fun i => ?_
  rw [operations_comp_projectComponent, operations_projectComponent_comp_unary]
  exact t.load_unary.symm

@[reassoc]
lemma stageUno_passage (F : GlobalDiagram h) {u v} (p : UnaryOp u v) :
    phasedUnary F p ≫ includeGeometricFiber F v =
      includeGeometricFiber F u ≫ (SpatialAlgebra.labelledDiagram F).map (Unary.active_toArrow
          (vertexUnary (PhasedTangle.phasedUnary p))) := by
  unfold includeGeometricFiber
  erw [phasedUnary_enter_assoc, push_enter_assoc, fiberUnary_enter]

@[reassoc]
lemma unaryExpression_present :
    S.pointDiagram.map t.active ≫ S.toGeometricFiber b =
      S.toGeometricFiber a ≫ phasedUnary F t.uno := by
  erw [← cancel_mono (includeGeometricFiber F b.site),
    assoc, S.present_passage b, assoc (S.toGeometricFiber a), stageUno_passage, S.present_passage_assoc,
    S.spatialComparison.natural_assoc t.active]
  congr 1
  change (SpatialAlgebra.labelledDiagram F).map ((project_constantFamily_unit_preservesCuts h).active t.active) ≫ _ = _
  rw [← SplitDiagram.map_comp, ← SplitDiagram.map_comp]
  simp only [projectAtUnit_unaryExpression]

@[reassoc]
theorem unaryMap_toGeometric :
    S.unaryMap t ≫ S.toGeometric b = S.toGeometric a ≫ phasedUnary F t.uno := by
  rw [S.toGeometric_eq, S.toGeometric_eq, S.unaryMap_include_assoc, assoc,
      S.unaryExpression_present]

end ComparisonSpan

end

end OAI.Geometry.Skein.Collar

namespace OAI.Geometry.Skein.Collar.ComparisonSpan

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open _root_.CategoryTheory Category MonoidalCategory
open OAI.CategoryTheory.DG

open EnhancedSewing SpatialAlgebra ExoticSphere.Excision.ChamberSquare

variable {h : PhaseMode} {F : GlobalDiagram h} {E D : SplitDiagram (TermContext (BoundaryColor h))
    DGCat}
variable (S : ComparisonSpan F E) {a : BoundaryColor h} (s : ClosedExpression a)

abbrev pointedFiber : PointedCategory := pointedCategory (S.closedFiber a).toCategory s

abbrev coreToGeometric (x : EnhancedSewing.PhasedTangle a.site) (hx : s.wire = x) :
    S.pointedFiber s ⟶ pointedCategory (phasedFiber F a.site).toCategory x :=
  pointedMap _ _ (S.toGeometric a) hx

abbrev coreToClasses (y : (E.obj ctx⟦a⟧).Obj) (hy : E.closedTermValue (c := a) s.erase = y) :
    S.pointedFiber s ⟶ pointedCategory (E.obj ctx⟦a⟧) y :=
  pointedMap _ _ (S.toClasses a) hy

abbrev coreToGeometricCert (x) (hx : s.wire = x) :=
  certify (f := S.coreToGeometric s x hx) (S.dk_toGeometric a).1

def pointedSpan (x y) (hx : s.wire = x) (hy : E.closedTermValue (c := a) s.erase = y) :
    DerivedIso (pointedCategory (phasedFiber F a.site).toCategory x)
      (pointedCategory (E.obj ctx⟦a⟧) y) :=
  (S.coreToGeometricCert s x hx).symm ≪≫ certify (f := S.coreToClasses s y hy) (S.dk_toClasses a).1

@[reassoc] lemma glazed (x y hx hy) :
    mapEnd (S.coreToGeometric s x hx) ≫ (S.pointedSpan s x y hx hy).hom =
      mapEnd (S.coreToClasses s y hy) :=
  (S.coreToGeometricCert s x hx).hom_inv_id_assoc _

variable (k : E ⟶ D) (hk : WeakEq k)

abbrev coreClassExtension (y) (hy : D.closedTermValue (c := a) s.erase = y) :
    S.pointedFiber s ⟶ pointedCategory (D.obj ctx⟦a⟧) y :=
  pointedMap _ _ (S.toClasses a ≫ k.app _) ((SplitDiagram.nullaryObject_natural k _ _).trans hy)

include hk in
lemma classExtensionFF (y hy) : DGCat.QuasiFullyFaithful (S.coreClassExtension s k y hy).right :=
  (WeakEq.comp (f := S.toClasses a) (g := k.app ctx⟦a⟧) (S.dk_toClasses a).morita (hk _)).1

include hk

def extendedSpan (x y) (hx : s.wire = x) (hy : D.closedTermValue (c := a) s.erase = y) :
    DerivedIso (pointedCategory (phasedFiber F a.site).toCategory x)
      (pointedCategory (D.obj ctx⟦a⟧) y) :=
  (S.coreToGeometricCert s x hx).symm ≪≫ certify (f := S.coreClassExtension s k y hy)
    (classExtensionFF S s k hk y hy)

@[reassoc] lemma coated (x y hx hy) :
    mapEnd (S.coreToGeometric s x hx) ≫ (S.extendedSpan s k hk x y hx hy).hom =
      mapEnd (S.coreClassExtension s k y hy) :=
  (S.coreToGeometricCert s x hx).hom_inv_id_assoc _

omit hk in
lemma extendedSpan_id (x y hx hy w) :
    S.extendedSpan s (𝟙 E) w x y hx hy = S.pointedSpan s x y hx hy := by
  have e : S.coreClassExtension s (𝟙 E) y hy = S.coreToClasses s y hy :=
    Under.UnderMorphism.ext (comp_id _)
  have hi : IsIso (mapEnd (S.coreToGeometric s x hx)) := (S.coreToGeometricCert s x hx).isIso_hom
  ext
  rw [←cancel_epi (mapEnd (S.coreToGeometric s x hx)), coated, glazed, e]

end

end OAI.Geometry.Skein.Collar.ComparisonSpan

namespace OAI.Geometry.Skein.Collar

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Function Filter _root_.Topology
open EnhancedSewing PhasedTangle FramedFamily
namespace CompatibleEmbeddings

variable {h : PhaseMode}
variable {ι : Type} {S : ι → CollaredRegion} {W : CollaredRegion}
  {a : ∀ i, BoundaryData h (S i)} {b : BoundaryData h W}
variable (r : CompatibleEmbeddings a b)

lemma closed_leg (total : r.covered = univ) (i : ι) :
    IsClosedEmbedding (r.embeddings i).ambient.f := by
  refine ⟨(r.embeddings i).ambient.embedding.isEmbedding, isOpen_compl_iff.mp
      (isOpen_iff_mem_nhds.mpr ?_)⟩
  intro x hx
  have : x ∈ r.covered := total ▸ mem_univ _
  obtain ⟨j, hj⟩ := mem_iUnion.mp this
  have h : i ≠ j := by rintro rfl; exact hx hj
  exact mem_of_superset ((r.embeddings j).ambient.embedding.isOpen_range.mem_nhds hj)
    (disjoint_right.mp (r.disjoint_ranges h))

variable [Finite ι]

lemma pullLeg (i : ι) (closed : IsClosedEmbedding (r.embeddings i).ambient.f)
    (x : DecoratedTangle b.background) :
    ∃ y : DecoratedTangle (a i).background, y.field = gaugePull _ (r.embeddings i).ambient.f 1
      x.field := by
  let e := r.embeddings i
  have he (z) := e.e_localDiffeo z
  have hw := SmoothPlacements.const (P := openBand) (s := {0}) r
  have eq : ∀ᶠ z in cocompact (Inner (S i).chamber).X,
      gaugePull (Inner (S i).chamber) e.ambient.f 1 x.field z =
        (S i).baseline (a i).sideLabels z := by
    filter_upwards [closed.tendsto_cocompact.eventually (hw.cod.agree (.const x)),
      closed.tendsto_cocompact.eventually (hw.outer isCompact_singleton)] with z eu eo
    rw [look_apply, eu 0 rfl, ← eo 0 rfl, r.gapField_in, pullFiber_send]
  refine ⟨realize (a := gaugePull _ e.ambient.f 1 x.field) ?_ ?_ ?_, rfl⟩
  ·
    exact fun z => (x.compatible _).pull (he z).smoothAt (.of_forall fun _ => trivial) .refl
      (fun y => ((x.compatible _).regularFrame.surjective y).comp (he z).bij.2)
  · exact ((eq.filter_mono (atInfinity_le _)).and (a i).small).mono fun _ h => h.1.trans h.2
  · exact (((nearBoundary_tends _).eventually eq).and (a i).collar).mono fun _ h =>
      (gaugePull_mono h.1).trans h.2

lemma occupied (total : r.covered = univ) (x : DecoratedTangle b.background) (i : ι) :
    Nonempty (DecoratedTangle (a i).background) :=
  (r.pullLeg i (r.closed_leg total i) x).nonempty

end CompatibleEmbeddings

open _root_.CategoryTheory OAI.CategoryTheory.DG SpatialAlgebra OAI.CategoryTheory.DG.DGCat
attribute [local instance] DGCat.relativeDK

variable {h : PhaseMode} {x : TermContext (BoundaryColor h)} {b : BoundaryColor h}
  (t : Placement x.color b)

lemma Placement.active_termArrow_erase (u : t.used = univ) :
    Active (termArrow (x := x) (c := b) t.erase) :=
  active_termArrow _ (t.used_erase.trans u)

namespace ComparisonSpan

private lemma covers_placement (u : t.used = univ)
    (total : t.active.covered = univ) (w : DecoratedTangle b.background) :
    Covers ((projectAtUnit h).map (geometricArrow (x := x) t.expression))
      Topology.Prism.unit.point where
  occupied i := t.active.occupied total w ⟨i, u.symm ▸ mem_univ i⟩
  total i z := by
    obtain rfl := Subsingleton.elim (α := Fin 1) i 0
    change ∃ j, z ∈ range ((((t.expression.operation Topology.Prism.unit).op
            Topology.Prism.unit.point).placements j).f)
    rw [t.expression_operation]
    exact mem_iUnion.mp (show z ∈ t.active.covered from total.symm ▸ mem_univ z)

variable {F : GlobalDiagram h} {E : SplitDiagram (TermContext (BoundaryColor h)) DGCat}
  (S : ComparisonSpan F E)

private lemma dk_stage {a b : Index (allSignatures h)} (g : CoverGeneratedLocal (SpatialAlgebra.labelledDiagram F))
    {f : a ⟶ b} (hf : Active f)
    (c : ((SpatialAlgebra.labelledDiagram F).obj b).Obj → Covers f b.cell.point) :
    DKEquivalence ((SpatialAlgebra.labelledDiagram F).map hf) := by
  by_cases w : Nonempty ((SpatialAlgebra.labelledDiagram F).obj b).Obj
  · exact g hf (c w.some)
  · exact ⟨fun i => (w ⟨((SpatialAlgebra.labelledDiagram F).map hf).obj i⟩).elim, fun i => (w ⟨i⟩).elim⟩

include S

/-- Totally covering active `Placement` gives `DKEquivalence` equivalence in the erased `SplitDiagram`. -/
lemma dk_placement (t : Placement x.color b) (g : CoverGeneratedLocal F) (u : t.used = univ)
    (total : t.active.covered = univ) :
    DKEquivalence (E.map (t.active_termArrow_erase u)) := by
  have hrec := active_geometricArrow (x := x) t.expression (t.used_expression.trans u)
  have htitle :=
    dk_stage (g.labelledDiagram S.isLocal) ((project_constantFamily_unit_preservesCuts h).active hrec) (fun n => by
    let a : ObjectTuple ((projectAtUnit h).obj (geometricContext ctx⟦b⟧)) := n
    exact covers_placement t u total ((a (0 : Fin 1)).get Topology.Prism.unit.point))
  have hbook : WeakEq (S.pointDiagram.map hrec) := by
    rw [← WeakEq.left (S.we_spatialComparison _), S.spatialComparison.natural,
        WeakEq.right (S.we_spatialComparison _)]
    exact (weakEq_dk _).mpr htitle
  have hE : WeakEq (E.map ((erase h).preservesSlots_raw.toPreservesCuts.active hrec)) := by
    change WeakEq (((erase h).preservesSlots_raw.toPreservesCuts.pullObj E).map hrec)
    rw [← WeakEq.right (S.we_classComparison _), ← S.classComparison.natural,
        WeakEq.left (S.we_classComparison _)]
    exact hbook
  have shift {f f' : x ⟶ ctx⟦b⟧} (e : f = f') {hf hf'} :
      WeakEq (E.map (f := f) hf) → DKEquivalence (E.map (f := f') hf') := by
    cases e
    exact (weakEq_dk _).mp
  exact shift (erase_geometricArrow t.expression) hE

end ComparisonSpan

end

end OAI.Geometry.Skein.Collar
