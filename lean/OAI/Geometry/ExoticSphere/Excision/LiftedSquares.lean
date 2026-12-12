import OAI.Geometry.ExoticSphere.CollarSlots.PlacementSquares
import OAI.Geometry.Skein.Collar.ComparisonSpan

/-!
Lifting the distinguished objects through a comparison of diagrams gives an equivalent pointed
square.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Excision.ChamberSquare
open _root_.CategoryTheory Category MonoidalCategory
open OAI.CategoryTheory.DG

open Skein.EnhancedSewing Skein.Collar CollarSlots

variable {h : PhaseMode}

abbrev PulledDiagram (h : PhaseMode) := SplitDiagram (TermContext (GeometricColor h)) DGCat

abbrev pulledDiagram (D : SplitDiagram (TermContext (BoundaryColor h)) DGCat) : PulledDiagram h :=
  (erase h).preservesSlots_raw.toPreservesCuts.pullObj D

abbrev contextDiagram (F : Skein.SpatialAlgebra.GlobalDiagram h) : PulledDiagram h :=
  (ComparisonSpan.project_constantFamily_unit_preservesCuts h).pullObj (HasObjectLabels.labelledDiagram F)

def index (B : PulledDiagram h) (x : VacuumContext h) : (B.obj x.placement).Obj :=
  B.nullaryObject (ComparisonSpan.isEmpty_vacuum h) x.vacuumPlacement

lemma index_pulledDiagram (D : SplitDiagram (TermContext (BoundaryColor h)) DGCat)
    (x : VacuumContext h) :
    index (pulledDiagram D) x = D.nullaryObject (inferInstanceAs (IsEmpty (Fin 0))) x.vacuum := rfl

structure PointLift (B : PulledDiagram h) (x : VacuumContext h) where
  mark : 𝟙_ DGCat ⟶ B.obj x.placement
  indexEq : index B x = mark.obj ()

namespace PointLift

variable {B C : PulledDiagram h} {x y : VacuumContext h}

abbrev atPointedCategory (s : PointLift B x) : PointedCategory := Under.mk s.mark

abbrev marker (s : PointLift B x) := s.mark.obj ()

abbrev arrow (s : PointLift B x) (t : PointLift B y) (f : RealizedMap x y) :
    s.atPointedCategory ⟶ t.atPointedCategory :=
  pointedMap _ _ (B.map f.act)
    (show (B.map f.act).obj (s.mark.obj ()) = t.mark.obj () from by
      rw [←s.indexEq, ←t.indexEq, index, ←SplitDiagram.nullaryObject_comp, f.vacuumPlacement]; rfl)

abbrev inducedMap (s : PointLift B x) (t : PointLift C x) (k : B ⟶ C) :
    s.atPointedCategory ⟶ t.atPointedCategory :=
  pointedMap _ _ (k.app x.placement)
    (show (k.app x.placement).obj (s.mark.obj ()) = t.mark.obj () from by
      rw [←s.indexEq, ←t.indexEq, index, SplitDiagram.nullaryObject_natural]; rfl)

abbrev inducedIso (s : PointLift B x) (t : PointLift C x) (k : B ⟶ C) (w : WeakEq k) :
    DerivedIso s.atPointedCategory t.atPointedCategory :=
  certify (f := s.inducedMap t k) (w _).1

@[reassoc] lemma commute {s : PointLift B x} {t : PointLift B y} {u : PointLift C x}
    {v : PointLift C y}
    (k : B ⟶ C) (f : RealizedMap x y) :
    s.arrow t f ≫ t.inducedMap v k = s.inducedMap u k ≫ u.arrow v f :=
  Under.UnderMorphism.ext (k.natural f.act)

abbrev canonicalLift (B : PulledDiagram h) (x : VacuumContext h) : PointLift B x :=
  ⟨DGCat.point (index B x), rfl⟩

end PointLift

structure LiftedSquare (B : PulledDiagram h) (p : GeometricSquare h) where
  A : PointLift B p.arms
  T : PointLift B p.slots
  L : PointLift B p.vertices
  Z : PointLift B p.whole
  north : A.atPointedCategory ⟶ T.atPointedCategory
  east : T.atPointedCategory ⟶ Z.atPointedCategory

  west : A.atPointedCategory ⟶ L.atPointedCategory
  south : L.atPointedCategory ⟶ Z.atPointedCategory
  commutesWith_north : north = A.arrow T p.north
  commutesWith_east : east = T.arrow Z p.east
  commutesWith_west : west = A.arrow L p.west
  commutesWith_south : south = L.arrow Z p.south

namespace LiftedSquare

abbrev canonicalLift (B : PulledDiagram h) (p : GeometricSquare h) : LiftedSquare B p :=
  ⟨.canonicalLift .., .canonicalLift .., .canonicalLift .., .canonicalLift .., _, _, _, _, rfl, rfl,
      rfl, rfl⟩

variable {p : GeometricSquare h} {B C : PulledDiagram h}
variable (s : LiftedSquare B p) (t : LiftedSquare C p)

lemma comm : s.north ≫ s.east = s.west ≫ s.south := by
  rw [commutesWith_north, commutesWith_west, commutesWith_east, commutesWith_south]
  apply Under.UnderMorphism.ext
  change B.map _ ≫ B.map _ = B.map _ ≫ B.map _
  rw [←SplitDiagram.map_comp, ←SplitDiagram.map_comp]
  congr 1
  exact p.comm_placement

abbrev pointedSquare : PointedSquare :=
  ⟨_, _, _, _, _, _, _, _, s.comm⟩

abbrev inducedMap (k : B ⟶ C) : SquareMap s.pointedSquare t.pointedSquare where
  A := s.A.inducedMap t.A k
  T := s.T.inducedMap t.T k
  L := s.L.inducedMap t.L k
  Z := s.Z.inducedMap t.Z k
  north := by
    change s.north ≫ _ = _ ≫ t.north
    rw [commutesWith_north, commutesWith_north]
    exact PointLift.commute ..
  east := by
    change s.east ≫ _ = _ ≫ t.east
    rw [commutesWith_east, commutesWith_east]
    exact PointLift.commute ..

  west := by
    change s.west ≫ _ = _ ≫ t.west
    rw [commutesWith_west, commutesWith_west]
    exact PointLift.commute ..
  south := by
    change s.south ≫ _ = _ ≫ t.south
    rw [commutesWith_south, commutesWith_south]
    exact PointLift.commute ..

lemma inducedIso (k : B ⟶ C) (w : WeakEq k) :
    SquareEquivalence s.pointedSquare t.pointedSquare (s.T.inducedIso t.T k w)
      (s.Z.inducedIso t.Z k w) :=
  .step ⟨s.inducedMap t k, w _, w _, w _, w _⟩

end LiftedSquare

abbrev chosenLift (F : Skein.SpatialAlgebra.GlobalDiagram h) (x : VacuumContext h) :=
  PointLift.canonicalLift (contextDiagram F) x

abbrev canonicalPointedSquare (F : Skein.SpatialAlgebra.GlobalDiagram h) (p : GeometricSquare h) :=
  (LiftedSquare.canonicalLift (contextDiagram F) p).pointedSquare

/-- Comparing erasure D with stage, via a `ComparisonSpan` followed by Morita extension. -/
structure Comparison (F : Skein.SpatialAlgebra.GlobalDiagram h)
    (D : SplitDiagram (TermContext (BoundaryColor h)) DGCat) where
  E : SplitDiagram (TermContext (BoundaryColor h)) DGCat
  comparisonData : ComparisonSpan F E
  weakEquivalence : E ⟶ D
  we : WeakEq weakEquivalence

namespace Comparison

variable {F : Skein.SpatialAlgebra.GlobalDiagram h}
  {D : SplitDiagram (TermContext (BoundaryColor h)) DGCat}
variable {x y : VacuumContext h} (P : Comparison F D)

abbrev direct (S : ComparisonSpan F D) : Comparison F D :=
  ⟨D, S, 𝟙 _, WeakEq.id _⟩

abbrev projection : P.comparisonData.pointDiagram ⟶ pulledDiagram D :=
  P.comparisonData.classComparison ≫ ((erase h).preservesSlots_raw.toPreservesCuts.pull DGCat).map
    P.weakEquivalence

lemma projection_we : WeakEq P.projection :=
  fun x => WeakEq.comp (f := P.comparisonData.classComparison.app x)
    (g := P.weakEquivalence.app _) (DGCat.DKEquivalence.morita
        (P.comparisonData.we_classComparison x)) (P.we _)

lemma up_we : WeakEq P.comparisonData.spatialComparison :=
  fun x => DGCat.DKEquivalence.morita (P.comparisonData.we_spatialComparison x)

abbrev intermediateLift (x : VacuumContext h) :=
  PointLift.canonicalLift P.comparisonData.pointDiagram x

abbrev sourceIso (x : VacuumContext h) :=
  (P.intermediateLift x).inducedIso (chosenLift F x) _ P.up_we

abbrev targetIso (s : PointLift (pulledDiagram D) x) :=
  (P.intermediateLift x).inducedIso s _ P.projection_we

def comparisonIso (s : PointLift (pulledDiagram D) x) :
    DerivedIso (chosenLift F x).atPointedCategory s.atPointedCategory :=
  (P.sourceIso x).symm ≪≫ P.targetIso s

@[reassoc] lemma step (s : PointLift (pulledDiagram D) x) :
    (P.sourceIso x).hom ≫ (P.comparisonIso s).hom = (P.targetIso s).hom :=
  (P.sourceIso x).hom_inv_id_assoc _

theorem squareEquivalence {p} (s : LiftedSquare (pulledDiagram D) p) :
    SquareEquivalence (canonicalPointedSquare F p) s.pointedSquare (P.comparisonIso s.T)
      (P.comparisonIso s.Z) :=
  (LiftedSquare.inducedIso (.canonicalLift ..) (.canonicalLift ..) _ P.up_we).symm.trans
    (LiftedSquare.inducedIso _ s _ P.projection_we)

@[reassoc] lemma natural (s : PointLift (pulledDiagram D) x) (t : PointLift (pulledDiagram D) y)
    (f : RealizedMap x y) :
    (P.comparisonIso s).hom ≫ mapEnd (s.arrow t f) =
      mapEnd ((chosenLift F x).arrow (chosenLift F y) f) ≫ (P.comparisonIso t).hom := by
  have u :
      (P.sourceIso x).hom ≫ mapEnd ((chosenLift F x).arrow (chosenLift F y) f) =
      mapEnd ((P.intermediateLift x).arrow (P.intermediateLift y) f) ≫ (P.sourceIso y).hom := by
    change mapEnd _ ≫ _ = _ ≫ mapEnd _
    rw [←mapEnd_comp, ←mapEnd_comp]
    exact congrArg mapEnd (PointLift.commute ..).symm

  rw [← cancel_epi (P.sourceIso x).hom, step_assoc, ← assoc (P.sourceIso x).hom, u, assoc, step]
  change mapEnd _ ≫ _ = _ ≫ mapEnd _
  rw [←mapEnd_comp, ←mapEnd_comp]
  exact congrArg mapEnd (PointLift.commute ..).symm

end Comparison
end Excision.ChamberSquare

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Excision.ChamberSquare
open _root_.CategoryTheory Category MonoidalCategory
open OAI.CategoryTheory.DG

open Skein.EnhancedSewing Skein.Collar CollarSlots

variable {h : PhaseMode}

structure EmptySite (h : PhaseMode) where
  a : BoundaryColor h
  zero : a.boundaryData = 0

namespace EmptySite

variable (q : EmptySite h)

abbrev emptyContext : VacuumContext h :=
  ⟨ctx⟦q.a⟧, fun i => by
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) ..
    exact q.zero⟩

abbrev nullaryTerm : Placement ctx⟦⟧.color q.a :=
  q.emptyContext.emptyPlacements.term (0 : Fin 1)

abbrev inducedLabel : ClosedExpression q.a := q.nullaryTerm.expression

lemma inducedLabel_unique (t : Placement ctx⟦⟧.color q.a) : t.expression = q.inducedLabel :=
  congrArg Placement.expression (Placement.ext
    (Set.ext fun i => Fin.elim0 i)
    (fun i => Fin.elim0 i))

lemma recording_eq_empty : geometricArrow q.inducedLabel = q.emptyContext.vacuumPlacement :=
  (geometricArrow_eq ..).mpr rfl

lemma nullary_eq {D} (s : PointLift (pulledDiagram D) q.emptyContext) :
    D.closedTermValue (c := q.a) q.inducedLabel.erase = s.marker := by
  rw [PointLift.marker, ←s.indexEq, index_pulledDiagram, SplitDiagram.closedTermValue,
      ←erase_geometricArrow, recording_eq_empty]
  rfl

variable (F : Skein.SpatialAlgebra.GlobalDiagram h)

abbrev pointedChamber (x : PhasedTangle q.a.site) : PointedCategory :=
  pointedCategory (Skein.SpatialAlgebra.phasedFiber F q.a.site).toCategory x

abbrev pointedRow := (chosenLift F q.emptyContext).atPointedCategory

private abbrev singletonInclusion :=
  (HasObjectLabels.labelledDiagram F).map (ComparisonSpan.representative_active q.a)

private lemma iso : IsIso (q.singletonInclusion F) :=
  ComparisonSpan.map_projects (HasObjectLabels.labelledDiagram F) (ComparisonSpan.representative_active q.a)
    (ComparisonSpan.representative_projects q.a)

attribute [local instance] iso

lemma pointedCategory_inducedLabel :
    (q.singletonInclusion F).obj (CategoryTheory.BigradedDG.Morita.DGAlgebra.marker
        (q.pointedRow F)) =
      (ComparisonSpan.includeGeometricFiber F q.a.site).obj q.inducedLabel.wire := by
  rw [ComparisonSpan.passage_obj]
  change (q.singletonInclusion F).obj (index (contextDiagram F) q.emptyContext) = _
  rw [index, ←q.recording_eq_empty]
  exact ComparisonSpan.projected_closedExpression q.inducedLabel _

def includeSingleton (x) (hx : q.inducedLabel.wire = x) :
    q.pointedChamber F x ⟶ q.pointedRow F :=
  pointedMap _ _ (ComparisonSpan.includeGeometricFiber F q.a.site ≫ inv (q.singletonInclusion F))
    (by
    subst x
    change (inv (q.singletonInclusion F)).obj ((ComparisonSpan.includeGeometricFiber F q.a.site).obj
        q.inducedLabel.wire) = _
    rw [← q.pointedCategory_inducedLabel]
    exact DGCat.obj_congr (IsIso.hom_inv_id (q.singletonInclusion F)) _)

@[reassoc] lemma includeSingleton_pointedCategory (x hx) :
    (q.includeSingleton F x hx).right ≫ (HasObjectLabels.labelledDiagram F).map
      (ComparisonSpan.representative_active q.a) =
      ComparisonSpan.includeGeometricFiber F q.a.site := by
  change (_ ≫ inv (q.singletonInclusion F)) ≫ q.singletonInclusion F = _
  rw [assoc, IsIso.inv_hom_id, comp_id]

end EmptySite

lemma mapEnd_eq_of_right_eq {s t : PointedCategory} (f : s ⟶ t)
    (g : s ⟶ pointedCategory t.right (CategoryTheory.BigradedDG.Morita.DGAlgebra.marker t))
      (h : f.right = g.right) :
    mapEnd f = mapEnd g :=
  congrArg ho (CategoryTheory.BigradedDG.Morita.DGAlgebra.asChain.map_injective <|
    DGCat.on_congr h (CategoryTheory.BigradedDG.Morita.DGAlgebra.maps_marker f)
      (CategoryTheory.BigradedDG.Morita.DGAlgebra.maps_marker f)
      (CategoryTheory.BigradedDG.Morita.DGAlgebra.maps_marker g) (CategoryTheory.BigradedDG.Morita.DGAlgebra.maps_marker g))

namespace Comparison

variable {F : Skein.SpatialAlgebra.GlobalDiagram h} {D} (P : Comparison F D) (q : EmptySite h)

private def project :
    P.comparisonData.pointedFiber q.inducedLabel ⟶
      (P.intermediateLift q.emptyContext).atPointedCategory :=
  pointedMap _ _ (P.comparisonData.includeClosedFiber q.a) (by
    change P.comparisonData.closedLabel q.inducedLabel = index P.comparisonData.pointDiagram
      q.emptyContext
    rw [index, ←q.recording_eq_empty]
    rfl)

private lemma lifts (x) (hx : q.inducedLabel.wire = x) :
    mapEnd (P.comparisonData.coreToGeometric q.inducedLabel x hx) ≫
      mapEnd (q.includeSingleton F x hx) =
      mapEnd (P.project q) ≫ (P.sourceIso q.emptyContext).hom := by
  change _ = _ ≫ mapEnd _
  rw [← mapEnd_comp, ← mapEnd_comp]
  apply congrArg mapEnd
  apply Under.UnderMorphism.ext
  change P.comparisonData.toGeometric q.a ≫ (q.includeSingleton F x hx).right =
    P.comparisonData.includeClosedFiber q.a ≫ P.comparisonData.spatialComparison.app _
  have := ComparisonSpan.map_projects (HasObjectLabels.labelledDiagram F)
    (ComparisonSpan.representative_active q.a) (ComparisonSpan.representative_projects q.a)
  rw [← cancel_mono ((HasObjectLabels.labelledDiagram F).map (ComparisonSpan.representative_active q.a)),
    assoc, q.includeSingleton_pointedCategory, P.comparisonData.toGeometric_eq, assoc, P.comparisonData.present_passage, assoc]

abbrev label (s : PointLift (pulledDiagram D) q.emptyContext) (x) (hx : q.inducedLabel.wire = x) :
    DerivedIso (q.pointedChamber F x) s.atPointedCategory :=
  P.comparisonData.extendedSpan q.inducedLabel P.weakEquivalence P.we x s.marker hx (q.nullary_eq s)

@[reassoc] theorem singleton_commutes (s : PointLift (pulledDiagram D) q.emptyContext) (x hx) :
    mapEnd (q.includeSingleton F x hx) ≫ (P.comparisonIso s).hom = (P.label q s x hx).hom := by
  have e : IsIso (mapEnd (P.comparisonData.coreToGeometric q.inducedLabel x hx)) :=
    (P.comparisonData.coreToGeometricCert q.inducedLabel x hx).isIso_hom
  rw [← cancel_epi (mapEnd (P.comparisonData.coreToGeometric q.inducedLabel x hx)), ←assoc, P.lifts,
      assoc, step, label, P.comparisonData.coated]
  change _ ≫ mapEnd _ = _
  rw [← mapEnd_comp]
  apply mapEnd_eq_of_right_eq
  change P.comparisonData.includeClosedFiber q.a ≫ P.projection.app _ =
    P.comparisonData.toClasses q.a ≫ P.weakEquivalence.app _
  rw [P.comparisonData.toClasses_eq, assoc]
  rfl

end Comparison
end Excision.ChamberSquare

end

end OAI.Geometry.ExoticSphere
