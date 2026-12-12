import OAI.Geometry.ExoticSphere.SlotAction.AmbientIdentification
import OAI.Geometry.ExoticSphere.SlotAction.BaseChange
import OAI.Geometry.ExoticSphere.SlotAction.VertexFamilies
import OAI.Geometry.Skein.Collar.MarkedEvaluation

/-!
Localization compares the two evaluations of a marked placement and identifies their values on the
vacuum.
-/

namespace OAI.Geometry.Skein.Collar.EquivariantModel

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 50000

open OAI.CategoryTheory.DG _root_.CategoryTheory Category Limits ExoticSphere.SlotAction
  ExoticSphere.SlotAction.GluingSquare
open ExoticSphere.Decomposition EnhancedSewing ExoticSphere.CollarSlots ExoticSphere.Sweep

variable {r : HeightSplitting} {q : SeamDecomposition r} {O : WestComplement q}
variable {S : SpatialAlgebra.PhasePair} {R : S.Reflection}
variable (M : EquivariantModel R)
variable (W : SlotGeometry O) (b : Bool)

abbrev localizedMark (y : SlotAtlas.VertexWires b q) :=
  (assembleVertices (M.restrictedDiagram W.toSlotAtlas .lifted) b).obj
    (M.selectedObject W.toSlotAtlas y)

abbrev localizeClasses :
    M.classFiber W b ⟶ (expandedDiagram (M.restrictedDiagram W.toSlotAtlas .lifted)).obj
      (Ambient b).ctx :=
  DGCat.inducedInclusion (M.localizedMark W b)

lemma localization_square :
    M.toClassFromInput W b ≫ M.localizeClasses W b =
      M.includeInputs W b ≫ assembleVertices (M.restrictedDiagram W.toSlotAtlas .lifted) b := rfl

variable [HasSegalReplacements]

lemma dk_includeInputs : DGCat.DKEquivalence (M.includeInputs W b) where
  left := DGCat.qff_inducedInclusion _
  right x := let ⟨y, h⟩ := M.selectedObject_like W b x; ⟨y, h.symm⟩

lemma dk_localizeClasses : DGCat.DKEquivalence (M.localizeClasses W b) where
  left := DGCat.qff_inducedInclusion _
  right z := by
    obtain ⟨x, rfl⟩ := surj_assembleVertices _ _ z
    obtain ⟨y, h⟩ := (M.dk_includeInputs W b).right x
    exact ⟨y, h.map (DGCat.quasiFunctor (assembleVertices _ _))⟩

variable {pin : CategoryTheory.BigradedDG.Morita.DegreeZeroClass
    (ExoticSphere.AnnularWords.vacuumEnd ExoticSphere.AnnularWords.models R.diskAction) ()}
variable {D : CylinderOps}
variable (rho : SweepCompatibility D pin)
variable {s : VacuumCharge (signedColor (M.restrictedDiagram W.toSlotAtlas .lifted)) bandContext}
variable (p : DiagramLocalization (M.restrictedDiagram W.toSlotAtlas .lifted) s.denominators)
variable (pow : s.LocalizationConditions) (d : CategoryTheory.BigradedDG.Morita.FractionCalculus)
variable (st : s.TurnInvariant)
variable (cell : (markedClass R pin).mapMarked ((M.realization W.toSlotAtlas .lifted).k .band) =
    s.cell)

abbrev extendInputs :=
  M.includeInputs W b ≫ p.localizeVertices.app (Vertices b).ctx

abbrev extendClasses :=
  M.localizeClasses W b ≫ p.f.app (Ambient b).ctx

omit [HasSegalReplacements] in
lemma extension_square :
    M.toClassFromInput W b ≫ M.extendClasses W b p = M.extendInputs W b p ≫ fromVertices p.V b := by
  rw [extendClasses, ← assoc, localization_square, assoc, assembleVertices_fromRaw, ← assoc]

lemma inverts_iff {Y : DGCat} (g : _ ⟶ Y) :
    InvertsClasses (((M.inputEvaluation W b s).denominators (Incidence.vertexDenominators b)).image
        (M.includeInputs W b)) g ↔
      InvertsClasses ((s.vertexAction b).denominators (Incidence.vertexDenominators b)) g :=
  (PolynomialAction.preservedBy_pick (s.vertexAction b)
      (M.selectedObject W.toSlotAtlas)).inverts_image
    (M.dk_includeInputs W b).2 (s.exactL b) _ g

variable [HasCofFactorization DGCat] [HasColimitsOfSize.{0, 0} DGCat] [CofCategory DGCat]
  [LeftProper DGCat] [HasDGLocalization]

include pow d

lemma localizes_inputs :
    Localizes ((M.inputEvaluation W b s).denominators (Incidence.vertexDenominators b))
      (ho (M.extendInputs W b p)) := by
  have : IsIso (ho (M.includeInputs W b)) := WeakEq.isIso (M.dk_includeInputs W b).morita
  rw [extendInputs, ho_comp, localizes_comp_of_iso]
  exact (localizes_of_tests (fun _ => M.inverts_iff W b)).mpr (p.locL pow d b)

include st cell

lemma localizes_classes :
    Localizes ((M.classEvaluation W b rho).denominators (Incidence.vertexDenominators b))
      (ho (M.extendClasses W b p)) := by
  have : IsIso (ho (M.localizeClasses W b)) := WeakEq.isIso (M.dk_localizeClasses W b).morita
  rw [extendClasses, ho_comp, localizes_comp_of_iso]
  have h :
      ((M.inputEvaluation W b s).denominators (Incidence.vertexDenominators b)).image
        (M.toClassFromInput W b) =
      (M.classEvaluation W b rho).denominators (Incidence.vertexDenominators b) :=
    (M.preserves_inputEvaluation W b rho s st cell).image_denominators Function.surjective_id _
  rw [← h, ← Denominators.image_comp, localization_square, Denominators.image_comp]
  refine (localizes_of_tests ?_).mpr (p.locZ pow d b)
  intro _ g
  rw [← invertsClasses_comp]
  conv_rhs => rw [← invertsClasses_comp]
  exact M.inverts_iff W b _

variable [HasOreLocalization] [BarBaseChange]
include rho

lemma exact_classSquare :
    TwoSidedBeckChevalley (M.toClassFromInput W b) (M.extendInputs W b p) (M.extendClasses W b p)
      (fromVertices p.V b) :=
  PolynomialAction.biBC (M.extension_square W b p)
    (show (M.inputEvaluation W b s).AlmostCentral from ((s.exactL b).sub _).almostCentral)
    (M.classEvaluation_compatible W b rho) (M.preserves_inputEvaluation W b rho s st cell) _
    (M.localizes_inputs W b p pow d) (M.localizes_classes W b rho p pow d st cell)

lemma exact_quotientSquare :
    TwoSidedBeckChevalley (assembleVertices (M.restrictedDiagram W.toSlotAtlas .lifted) b)
      (p.localizeVertices.app (Vertices b).ctx)
      (p.f.app (Ambient b).ctx) (fromVertices p.V b) := by
  have bc := M.exact_classSquare W b rho p pow d st cell
  have w := CommSq.mk (assembleVertices_fromRaw _ p.f b)
  have mi (Y : DGCat) : DGCat.MoritaEquivalence (𝟙 Y) := WeakEq.id Y
  constructor
  · exact (BeckChevalley.morita_iff bc.sq w (M.dk_includeInputs W b).morita
        (M.dk_localizeClasses W b).morita
      (a := M.includeInputs W b) (x := M.localizeClasses W b) (y := 𝟙 _) (z := 𝟙 _)
      (mi _) (mi _) (M.localization_square W b) rfl rfl rfl).mp bc.fst
  · exact (BeckChevalley.morita_iff bc.sq.flip w.flip (M.dk_includeInputs W b).morita (mi _)
      (a := M.includeInputs W b) (y := M.localizeClasses W b) (x := 𝟙 _) (z := 𝟙 _)
      (M.dk_localizeClasses W b).morita (mi _) rfl (M.localization_square W b) rfl rfl).mp bc.snd

lemma exact_localizedSquare [BarGluing.HasBarGluing]
    (raw : let X := M.restrictedDiagram W.toSlotAtlas .lifted
           TwoSidedBeckChevalley (toSlots X b) (toVertices X b) (fromSlots X b) (fromVertices X b)) :
    TwoSidedBeckChevalley (toSlots p.V b) (toVertices p.V b) (fromSlots p.V b)
      (fromVertices p.V b) :=
  p.bc_of_cube b raw (p.bc_north b pow st d) (M.exact_quotientSquare W b rho p pow d st cell)

end

end OAI.Geometry.Skein.Collar.EquivariantModel

namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 50000
set_option genInjectivity false

open OAI.CategoryTheory.DG _root_.CategoryTheory Category Limits
  OAI.Geometry.ExoticSphere.SlotAction OAI.Geometry.ExoticSphere.SlotAction.GluingSquare
open OAI.Geometry.ExoticSphere.Decomposition OAI.Geometry.Skein.EnhancedSewing
  OAI.Geometry.ExoticSphere.CollarSlots OAI.Geometry.ExoticSphere.Sweep
  OAI.Geometry.ExoticSphere.Charge.Collar

namespace Geometry.ExoticSphere.SlotAction.SlotGeometry

variable {r : HeightSplitting} {q : SeamDecomposition r} {O : WestComplement q}
variable {R : PhasedCategories} (W : SlotGeometry O)
variable {pin : CategoryTheory.BigradedDG.Morita.DegreeZeroClass
    (AnnularWords.vacuumEnd AnnularWords.models R) ()} {D : CylinderOps}
variable (rho : SweepCompatibility D pin) (b : Bool)

abbrev incidenceAction := (W.slotAction rho b).rename (Incidence.s (b := b))

lemma incidenceAction_almost : (W.incidenceAction rho b).AlmostCentral :=
  (W.slotAction_almost rho b).precomp _

lemma incidenceAction_denominatorImage :
    (W.incidenceAction rho b).denominatorImage (Incidence.vertexDenominators b) =
      (W.slotAction rho b).denominatorImage (Charge.Collar.denominators (SlotAction.live b)) := by
  rw [incidenceAction, PolynomialAction.rename, PolynomialAction.denominatorImage_precomp,
      Incidence.vertexDenominators_image]

abbrev incidenceLocalization :=
  (W.incidenceAction rho b).localization (Incidence.vertexDenominators b)

abbrev localizeIncidence := (W.incidenceLocalization rho b).fixed.map

variable [HasCofFactorization DGCat] [HasColimitsOfSize.{0, 0} DGCat] [CofCategory DGCat]
  [LeftProper DGCat] [HasDGLocalization]
   [HasOreLocalization]

def VertexCharge :
    CategoryTheory.BigradedDG.Morita.PolynomialLocalization (ZeroWidthSubcategory R D (W.site b))
      (Charge.Collar.denominators (SlotAction.live b)) where
  eval := (W.slotAction rho b).action
  degree p i := (W.slotAction rho b).grade i p
  target := (W.incidenceLocalization rho b).dg
  map := CategoryTheory.BigradedDG.Morita.toQuasiFunctor (W.localizeIncidence rho b)
  isLocalization := by
    change CategoryTheory.BigradedDG.Morita.IsLocalization ((W.slotAction rho b).denominatorImage _)
      _
    rw [← W.incidenceAction_denominatorImage]
    exact (W.incidenceAction_almost rho b).localization_loc _ _

def localizedAmbient {H : CategoryTheory.BigradedDG.Morita.PerfectHulls}
    (F : CollarData H D pin q) :
    LocalizedAmbient F W where
  localization b := W.VertexCharge rho b
  action := W.slotAction_beach rho

end Geometry.ExoticSphere.SlotAction.SlotGeometry

namespace CategoryTheory.DG

variable {A B : DG.DGCat}
variable [HasCofFactorization DG.DGCat] [HasColimitsOfSize.{0, 0} DG.DGCat] [CofCategory DG.DGCat]
  [LeftProper DG.DGCat] [HasDGLocalization]

lemma Localizes.of_labels [HasOreLocalization] {P : Type} {T : PolynomialAction P (UnderlyingDG A)}
    (t : T.AlmostCentral) (S : Submonoid (BigradedDG.Morita.PolynomialRing P)) {f : A ⟶ B}
    (loc : Localizes (T.denominators S) (ho f))
    {I : Type} (x : I → A.Obj) (h : DGCat.SplitGenerates (DGCat.inducedInclusion x)) :
    Localizes ((T.sub x).denominators S) (ho (DGCat.inducedInclusion x ≫ f)) := by
  have ⟨g, l⟩ := (t.localizes_iff S _).mp loc
  refine ((t.sub x).localizes_iff S _).mpr ⟨h.comp g, ?_⟩
  exact PolynomialAction.sub_loc l x _ (fun _ => rfl)

lemma Localizes.of_weightedLocalization {C : DG.DGCat} {P : Type}
    {T : PolynomialAction P (UnderlyingDG A)} {U : PolynomialAction P (UnderlyingDG B)}
      {S : Set (BigradedDG.Morita.PolynomialRing P)}
    {f : A ⟶ B} (p : T.PreservedBy U (BigradedDG.Morita.toQuasiFunctor f))
    (ff : DGCat.QuasiFullyFaithful f) (sur : Function.Surjective f.obj)
    {g : B ⟶ C} (l : Localizes (U.denominators S) (ho g)) :
    Localizes (T.denominators S) (ho (f ≫ g)) := by
  have dk : DGCat.DKEquivalence f := ⟨ff, fun y => by obtain ⟨x, rfl⟩ := sur y; exact ⟨x, .refl _ _⟩⟩
  have : IsIso (ho f) := WeakEq.isIso dk.morita
  rw [ho_comp, localizes_comp_of_iso]
  erw [p.image_denominators sur]
  exact l

structure ExtensionOver {A B C : DG.DGCat} (f : A ⟶ B) (g : A ⟶ C) where
  map : B ⟶ C
  comm : f ≫ map = g
  weakEq : WeakEq map

lemma Localizes.extensionOver {C : DG.DGCat} {S : DG.Denominators A} {f : A ⟶ B}
    (c : LocalizingCell S f)
    {g : A ⟶ C} (l : Localizes S (ho g)) : Nonempty (ExtensionOver f g) := by
  obtain ⟨h, k⟩ := c.extend g (invertsDerived_ho.mp l.inverts)
  exact ⟨h, k, CofCategory.sat h
    (c.localizes.isIso_of_fac l (by rw [← ho_comp,k]))⟩

end CategoryTheory.DG

namespace Geometry.Skein.Collar.EquivariantModel

variable {r : HeightSplitting} {q : SeamDecomposition r} {O : WestComplement q}
variable {S : SpatialAlgebra.PhasePair} {R : S.Reflection}
variable (M : EquivariantModel R) (W : SlotGeometry O) (b : Bool)
variable {pin : CategoryTheory.BigradedDG.Morita.DegreeZeroClass
    (ExoticSphere.AnnularWords.vacuumEnd ExoticSphere.AnnularWords.models R.diskAction) ()}
variable {D : CylinderOps} (rho : SweepCompatibility D pin)

abbrev toLocalFiber :
    M.sourceFiber W b ⟶ (ZeroWidthSubcategory R.diskAction D (W.site b)).toCategory :=
  M.toGeometricFiber W b ≫ DGCat.inducedInclusion (A := (ZeroWidthSubcategory R.diskAction D
        (W.site b)).toCategory) (W.zeroWidthWire b D)

abbrev extendedLocalMap :=
  M.toLocalFiber W b ≫ W.localizeIncidence rho b

abbrev localClassMap :=
  M.toClassFiber W b ≫ M.localizeClasses W b

abbrev evaluationComparison :=
  (M.sourceEvaluation W b rho).localization (Incidence.vertexDenominators b)

abbrev fixedEvaluation := (M.evaluationComparison W b rho).fixed.map

variable {T : GluingSquare.Denominators (M.restrictedDiagram W.toSlotAtlas .lifted)}
variable (p : DiagramLocalization (M.restrictedDiagram W.toSlotAtlas .lifted) T)

abbrev extendedClassMap := M.localClassMap W b ≫ p.f.app (Ambient b).ctx

structure EvaluationSpan where
  sourceLeg : ExtensionOver (M.fixedEvaluation W b rho) (M.extendedLocalMap W b rho)
  targetLeg : ExtensionOver (M.fixedEvaluation W b rho) (M.extendedClassMap W b p)

variable [HasCofFactorization DGCat] [HasColimitsOfSize.{0, 0} DGCat]
  [CofCategory DGCat] [LeftProper DGCat] [HasDGLocalization] [HasOreLocalization]
variable (g : ExoticSphere.Charge.PhasedTangles.GeneratedByRetracts R.diskAction D W.toSlotAtlas)

include g in
lemma extendedLocalMap_loc :
    Localizes ((M.sourceEvaluation W b rho).denominators (Incidence.vertexDenominators b))
      (ho (M.extendedLocalMap W b rho)) := by
  rw [extendedLocalMap, toLocalFiber, assoc]
  apply Localizes.of_weightedLocalization (M.preserves_geometricEvaluation W b rho)
    (M.ff_toGeometricFiber W b) Function.surjective_id
  exact Localizes.of_labels (A := (ZeroWidthSubcategory R.diskAction D (W.site b)).toCategory)
    (T := W.incidenceAction rho b) (W.incidenceAction_almost rho b) (Incidence.vertexDenominators b) (W.incidenceLocalization rho b).localizes
    (W.zeroWidthWire b D) (W.generates b D g)

section
variable [HasSegalReplacements]
variable {s : VacuumCharge (signedColor (M.restrictedDiagram W.toSlotAtlas .lifted)) bandContext}
variable (p : DiagramLocalization (M.restrictedDiagram W.toSlotAtlas .lifted) s.denominators)
variable (pow : s.LocalizationConditions) (d : CategoryTheory.BigradedDG.Morita.FractionCalculus)
variable (st : s.TurnInvariant)
variable (cell : (markedClass R pin).mapMarked ((M.realization W.toSlotAtlas .lifted).k .band) =
    s.cell)
include pow d st cell

omit [HasOreLocalization] in
lemma extendedClassMap_loc :
    Localizes ((M.sourceEvaluation W b rho).denominators (Incidence.vertexDenominators b))
      (ho (M.extendedClassMap W b p)) := by
  rw [extendedClassMap, localClassMap, assoc]
  exact Localizes.of_weightedLocalization (M.preserves_classEvaluation W b rho)
    (M.ff_toClassFiber W b) Function.surjective_id
    (M.localizes_classes W b rho p pow d st cell)

include g

lemma EvaluationSpan.nonempty : Nonempty (EvaluationSpan M W b rho p) :=
  ⟨((M.extendedLocalMap_loc W b rho g).extensionOver (M.evaluationComparison W b rho).cell).some,
    ((M.extendedClassMap_loc W b rho p pow d st cell).extensionOver (M.evaluationComparison W b rho).cell).some⟩

end

variable {M W b rho p}

def EvaluationSpan.hinge (k : M.EvaluationSpan W b rho p)
    {H : CategoryTheory.BigradedDG.Morita.PerfectHulls} (F : CollarData H D pin q) :
    VertexFamilyLift p (M.realization W.toSlotAtlas .lifted) (W.localizedAmbient rho F) b where
  vertexTuple := M.selectedObject W.toSlotAtlas
  project_vertexTuple := M.selectedObject_ear W.toSlotAtlas
  zero := M.selectedObject_vacuum W.toSlotAtlas b

  z := (M.evaluationComparison W b rho).dg
  ambientMap := k.sourceLeg.map
  actionMap := k.targetLeg.map
  ambientMap_weakEq := k.sourceLeg.weakEq
  fill := k.targetLeg.weakEq
  ambientMap_obj := DGCat.obj_congr k.sourceLeg.comm
  actionMap_obj x := (DGCat.obj_congr k.targetLeg.comm x).trans
    (DGCat.obj_congr (assembleVertices_fromRaw _ p.f b) (M.selectedObject W.toSlotAtlas x))

end Geometry.Skein.Collar.EquivariantModel

end

end OAI

/-! Use the span `EvaluationSpan`, at the vacuum marks. -/

namespace OAI.Geometry.Skein.Collar.EquivariantModel

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 50000

open OAI.CategoryTheory.DG _root_.CategoryTheory Category ExoticSphere.SlotAction
  ExoticSphere.SlotAction.GluingSquare
open ExoticSphere.Decomposition EnhancedSewing ExoticSphere.CollarSlots ExoticSphere.Sweep
  ExoticSphere.Charge.Collar ExoticSphere.SlotAction.EndomorphismIso
open _root_.CategoryTheory.MonoidalCategory

private lemma bridge {A B C D : Under (𝟙_ DGCat)}
    (f : A ⟶ B) (g : B ⟶ D) (i : A ⟶ C) (j : C ⟶ D)
    (w : f.right ≫ g.right = i.right ≫ j.right) :
    inducedEndMap f ≫ inducedEndMap g = inducedEndMap i ≫ inducedEndMap j := by
  have w' : f ≫ g = i ≫ j := Under.UnderMorphism.ext w
  unfold inducedEndMap
  rw [← ho_comp, ← ho_comp, ← CategoryTheory.BigradedDG.Morita.DGAlgebra.endAlg.map_comp,
      ← CategoryTheory.BigradedDG.Morita.DGAlgebra.endAlg.map_comp, w']

private lemma iso {A B : Under (𝟙_ DGCat)} (f : A ⟶ B) (h : DGCat.QuasiFullyFaithful f.right) :
    IsIso (inducedEndMap f) := (CategoryTheory.BigradedDG.Morita.DGAlgebra.endAlg_we h).isIso

variable {r : HeightSplitting} {q : SeamDecomposition r} {O : WestComplement q}
variable {S : SpatialAlgebra.PhasePair} {R : S.Reflection}
variable (M : EquivariantModel R) (W : SlotGeometry O) (b : Bool)
variable (D : CylinderOps)

abbrev vacuumSelection : SlotAtlas.VertexWires b q := fun _ => emptyTangle

abbrev restrictClosedFiber :=
  pointedMap (M.includeSource W b) (vacuumSelection b) (vacuumExpr W.toSlotAtlas .lifted
      (.ambient b))
    (realization_vacuum W.toSlotAtlas b)

abbrev restrictRaw :=
  pointedMap ((M.comparisonSpan .lifted).toGeometric _) (vacuumExpr W.toSlotAtlas .lifted
      (.ambient b)) emptyTangle
    (vacuumExpr_wire W.toSlotAtlas .lifted (.ambient b))

abbrev restrictToClasses :=
  pointedMap ((M.comparisonSpan .lifted).toClasses _) (vacuumExpr W.toSlotAtlas .lifted
      (.ambient b))
    ((M.restrictedDiagram W.toSlotAtlas .lifted).distinguishedObj (Ambient b).ctx)
    (M.vacuumExpr_atom _)

abbrev restrictToLocalFiber :=
  pointedMap (M.toLocalFiber W b (D := D)) (vacuumSelection b) (emptyThinWire R.diskAction D
      (W.site b))
    (W.zeroWidthWire_vacuum b D R.diskAction)

abbrev localizedToLocalFiber (R : S.Reflection) (W : SlotGeometry O) (b : Bool) (D : CylinderOps) :=
  pointedMap
    (DGCat.inducedInclusion (A := (R.diskAction.C (nil .lifted (ambientPiece O b))).toCategory)
        (underlyingWire D (W.site b)))
    (emptyThinWire R.diskAction D (W.site b)) emptyTangle rfl

attribute [local instance] LinearGrammar.hasInitialNullary

abbrev localizedUnaryExpression (X : SplitDiagram (TermContext Color) DGCat) (b : Bool) :=
  ((expandedDiagram X).contextPoints.map X.contextPoints (showExpandedDiagram X)).app
    (Ambient b).ctx

lemma square_raw :
    (M.restrictClosedFiber W b).right ≫ (M.restrictRaw W b).right =
      (M.restrictToLocalFiber W b D).right ≫ (localizedToLocalFiber R W b D).right := by
  change _ = M.toLocalFiber W b ≫ _
  rw [toLocalFiber, assoc]
  exact (M.toGeometricFiber_mark W b).symm

lemma square_unaryExpression :
    (M.restrictClosedFiber W b).right ≫ (M.restrictToClasses W b).right =
      M.localClassMap W b ≫ (localizedUnaryExpression (M.restrictedDiagram W.toSlotAtlas .lifted)
          b).right := by

  rw [localClassMap, assoc]
  exact (M.toClassFiber_mark W b).symm

lemma classes_vacuum :
    (M.localClassMap W b).obj (vacuumSelection b) =
      (expandedDiagram (M.restrictedDiagram W.toSlotAtlas .lifted)).distinguishedObj
        (Ambient b).ctx := by
  apply Subtype.ext
  let f := localizedUnaryExpression (M.restrictedDiagram W.toSlotAtlas .lifted) b
  exact (DGCat.obj_congr (M.square_unaryExpression W b).symm (vacuumSelection b)).trans
    ((CategoryTheory.BigradedDG.Morita.DGAlgebra.maps_marker (M.restrictClosedFiber W b ≫ M.restrictToClasses W b)).trans
      (CategoryTheory.BigradedDG.Morita.DGAlgebra.maps_marker f).symm)

abbrev restrictUnaryExpression := pointedMap (M.localClassMap W b) _ _ (M.classes_vacuum W b)

private lemma localized_identity (R : S.Reflection) :
    inducedEndMap (localizedToLocalFiber R W b D) = 𝟙 _ :=
  ho_id (ambientAlgebras O R.diskAction b)

lemma localize_geometric :
    inducedEndMap (M.restrictClosedFiber W b) ≫ inducedEndMap (M.restrictRaw W b) =
      inducedEndMap (M.restrictToLocalFiber W b D) := by
  rw [EquivariantModel.bridge _ _ (M.restrictToLocalFiber W b D) _ (M.square_raw W b D),
    localized_identity, comp_id]

lemma vacuumSelection_label :
    inducedEndMap (M.restrictRaw W b) ≫ (M.realization W.toSlotAtlas .lifted).ambientMap b =
      inducedEndMap (M.restrictToClasses W b) :=
  (M.comparisonSpan .lifted).toClassFiberRibbon_climb _ _ _ _
    ((M.realization W.toSlotAtlas .lifted).vac _) (M.vacuumExpr_atom _)

lemma pairing :
    inducedEndMap (M.restrictToLocalFiber W b D) ≫ (M.realization W.toSlotAtlas .lifted).ambientMap
      b =
      inducedEndMap (M.restrictUnaryExpression W b) ≫ inducedEndMap
        (localizedUnaryExpression (M.restrictedDiagram W.toSlotAtlas .lifted) b) := by
  rw [← M.localize_geometric W b D, assoc, vacuumSelection_label]
  exact EquivariantModel.bridge _ _ _ _ (M.square_unaryExpression W b)

private lemma iso_toLocalFiber :
    IsIso (inducedEndMap (M.restrictToLocalFiber W b D)) :=
  iso _ ((M.ff_toGeometricFiber W b).comp (DGCat.qff_inducedInclusion _))

variable {pin : CategoryTheory.BigradedDG.Morita.DegreeZeroClass
    (ExoticSphere.AnnularWords.vacuumEnd ExoticSphere.AnnularWords.models R.diskAction) ()}
variable {D} (rho : SweepCompatibility D pin)
variable {T : GluingSquare.Denominators (M.restrictedDiagram W.toSlotAtlas .lifted)}
variable (p : DiagramLocalization (M.restrictedDiagram W.toSlotAtlas .lifted) T)

abbrev restrictFixedEvaluation :=
  pointedMap (M.fixedEvaluation W b rho) (vacuumSelection b) (vacuumSelection b) rfl

abbrev toHullFiber :=
  pointedMap (W.localizeIncidence rho b) (emptyThinWire R.diskAction D (W.site b)) _ rfl

variable {M W}

abbrev restrictLocalization :=
  ((expandedDiagram _).contextPoints.map p.V.contextPoints p.f).app (Ambient b).ctx

lemma localize_class :
    inducedEndMap (localizedUnaryExpression (M.restrictedDiagram W.toSlotAtlas .lifted) b) ≫
      ho (p.localizeVacuum.app (Ambient b).ctx) =
      inducedEndMap (restrictLocalization b p) :=
  (ho_comp _ _).symm.trans
    (congrArg ho (p.faint_localizeVacuum (Ambient b).ctx))

namespace EvaluationSpan
variable {p rho b}
variable (k : M.EvaluationSpan W b rho p)

abbrev left :=
  pointedMap k.sourceLeg.map (vacuumSelection b) _ ((DGCat.obj_congr k.sourceLeg.comm
        (vacuumSelection b)).trans
    (CategoryTheory.BigradedDG.Morita.DGAlgebra.maps_marker (M.restrictToLocalFiber W b D ≫ toHullFiber W b rho)))

abbrev right :=
  pointedMap k.targetLeg.map (vacuumSelection b) _ ((DGCat.obj_congr k.targetLeg.comm
        (vacuumSelection b)).trans
    (CategoryTheory.BigradedDG.Morita.DGAlgebra.maps_marker (M.restrictUnaryExpression W b ≫ restrictLocalization b p)))

instance : IsIso (inducedEndMap k.left) :=
  iso _ k.sourceLeg.weakEq.1

instance : IsIso (inducedEndMap k.right) :=
  iso _ k.targetLeg.weakEq.1

lemma left_triangle :
    inducedEndMap (M.restrictToLocalFiber W b D) ≫ inducedEndMap (toHullFiber W b rho) =
      inducedEndMap (M.restrictFixedEvaluation W b rho) ≫ inducedEndMap k.left :=
  EquivariantModel.bridge _ _ _ _ k.sourceLeg.comm.symm

lemma right_triangle :
    inducedEndMap (M.restrictUnaryExpression W b) ≫ inducedEndMap (restrictLocalization b p) =
      inducedEndMap (M.restrictFixedEvaluation W b rho) ≫ inducedEndMap k.right :=
  EquivariantModel.bridge _ _ _ _ k.targetLeg.comm.symm

abbrev comparison := inv (inducedEndMap k.left) ≫ inducedEndMap k.right

lemma comparison_factors :
    (M.realization W.toSlotAtlas .lifted).ambientMap b ≫ ho (p.localizeVacuum.app (Ambient b).ctx) =
      inducedEndMap (toHullFiber W b rho) ≫ k.comparison := by
  have := M.iso_toLocalFiber W b D
  rw [← cancel_epi (inducedEndMap (M.restrictToLocalFiber W b D)),
    ← assoc, pairing, assoc, localize_class, k.right_triangle]
  rw [← assoc, k.left_triangle, assoc, comparison, IsIso.hom_inv_id_assoc]

end EvaluationSpan

open _root_.CategoryTheory.Limits
variable [HasCofFactorization DGCat] [HasColimitsOfSize.{0, 0} DGCat]
  [CofCategory DGCat] [LeftProper DGCat] [HasDGLocalization] [HasOreLocalization]
variable {H : CategoryTheory.BigradedDG.Morita.PerfectHulls} (F : CollarData H D pin q)

lemma transport_toHull :
    DerivedBimodule.quasiFunctorClass (inducedEndMap (toHullFiber W b rho)) =
      ((W.localizedAmbient rho F).localizeAmbient b).algebraClass :=
  (CategoryTheory.BigradedDG.Morita.Pointed.PointedFunctor.algebraClass_endAlg _).trans
    (CategoryTheory.BigradedDG.Morita.Pointed.PointedFunctor.onBasepointEnd_pointedFunctor
        (CategoryTheory.BigradedDG.Morita.toQuasiFunctor (W.localizeIncidence rho b)) _)

variable {p rho}

def localLabel (k : ∀ b, M.EvaluationSpan W b rho p) :
    AmbientIdentification (M.realization W.toSlotAtlas .lifted) p (W.localizedAmbient rho F) where
  ambientMap b := (k b).comparison
  iso b := by unfold EvaluationSpan.comparison; infer_instance
  rinse b := by rw [(k b).comparison_factors,DerivedBimodule.quasiFunctorClass_comp,transport_toHull _ _ F]

end

end OAI.Geometry.Skein.Collar.EquivariantModel
