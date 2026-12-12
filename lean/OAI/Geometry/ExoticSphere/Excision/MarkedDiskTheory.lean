import OAI.Geometry.ExoticSphere.Excision.ShiftedGenerators
import OAI.Geometry.Skein.DiskEnhancement.GeometricLayouts
import OAI.Geometry.Skein.DiskEnhancement.HorizontalGeneration
import OAI.Geometry.Skein.DiskEnhancement.Interchange
import OAI.Geometry.Skein.DiskEnhancement.Realization
import OAI.Geometry.Skein.SignedDisk.Bending
import OAI.Geometry.Skein.SignedDisk.Observation
import OAI.Geometry.Skein.SignedDisk.StateIso
import OAI.Geometry.Skein.SpatialAlgebra.StationaryTransport

/-!
Coherent horizontal and vertical composition lifts point evaluation to a marked disk theory.
-/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Excision.DiskAction
open OAI.CategoryTheory.DG
open _root_.CategoryTheory Category MonoidalCategory

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open Skein.CylinderMovie Skein.PhasedTangle Skein.CylinderReparam Skein.TangleCategory
  Skein.SignedDisk

open Skein.SignedDisk.TangleCategory Skein.SignedDisk.ResolutionCube Skein.DiskEnhancement

variable [HasMovieOperations] {E : DiskModel}
attribute [local irreducible] Morita.IndexedCategory.tensor CategoryTheory.TwistedComplex.twisted

abbrev SectorEvaluation (E : DiskModel) := TangleComparison E.cylinders E.placements E.cubes
local notation "Bay" => ZeroSector
abbrev targetCategory (p q : OrderedConfig) := (ZeroSector p q).underlying.indexed

variable {p q r s i j : OrderedConfig} {x y : TanglePresentation p q}

def sectorMap (M : SectorEvaluation E) (p q : OrderedConfig) :
    keyCell E.ordinary p q ⟶ (targetCategory p q).cohomologyObj :=
  comparison E.cylinderIso M p q

lemma sectorMap_label (M : SectorEvaluation E) (x : TanglePresentation p q) :
    (sectorMap M p q).obj x.unframed = E.framedComplex x :=
  congrArg (framedComplex E.cubes) x.unframed_eq

lemma sectorMap_tangle (M : SectorEvaluation E) {a b : DiskTangle p q}
    (f : Skein.TangleCategory.Hom E.coefficients a b) :
    (sectorMap M p q).map (i := toLabel a) (j := toLabel b) (E.cylinderIso.read f) =
      toCubeHom E.cubes a b (M.equiv f) :=
  comparison_read E.cylinderIso M f

open OAI.CategoryTheory.DG.ArrowMonoid OAI.CategoryTheory.DG.ArrowUnit

lemma sectorMap_square (M : SectorEvaluation E) {a : E.Hom x y}
    (h : E.categories.RepresentedByMovie a) :
    (sectorMap M p q).monoidMap (ArrowMonoid.tag (E.ordinaryMap a)) = ArrowMonoid.tag
      (E.cubeHom a) := by
  induction x using TanglePresentation.viaWay
  induction y using TanglePresentation.viaWay
  obtain ⟨w, rfl⟩ := h
  rw [CohomologyCat.Hom.monoidMap_tag]
  exact congrArg ArrowMonoid.tag ((sectorMap_tangle M (mkClass w.val)).trans
    (congrArg (toCubeHom E.cubes _ _) (M.clear w)))

lemma sectorMap_pairing (M : SectorEvaluation E) (t : E.Pairing x y)
    {X : Morita.CohomologyIso (keyCell E.ordinary p q).dg x.unframed y.unframed}
    {Y : (ZeroSector p q).Iso (E.framedComplex x) (E.framedComplex y)}
    (u : E.ordinaryMap (E.forward t) = X.val)
    (v : E.cubeHom (E.forward t) = Y.val) :
    (sectorMap M p q).arrowUnit (ofIso X) = ofIso Y := by
  have eq := sectorMap_square M (a := E.forward t) t.representedByMovie
  apply Units.ext
  rw [CohomologyCat.Hom.val_arrowUnit, val_ofIso, val_ofIso]
  rwa [u, v] at eq

lemma sectorMap_leftUnit [IntervalOperations] [E.HasTraces] (M : SectorEvaluation E)
    (x : TanglePresentation p q) :
    (sectorMap M p q).arrowUnit (leftTag E.ordinary x.unframed) = ofIso (E.framedLeftUnit x) :=
  sectorMap_pairing M (E.leftUnitPath x) (E.c_leftUnitPath x) (E.cubeHom_leftUnitPath x)

lemma sectorMap_rightUnit [IntervalOperations] [E.HasTraces] (M : SectorEvaluation E)
    (x : TanglePresentation p q) :
    (sectorMap M p q).arrowUnit (rightTag E.ordinary x.unframed) = ofIso (E.framedRightUnit x) :=
  sectorMap_pairing M (E.rightUnitPath x) (E.c_rightUnitPath x) (E.cubeHom_rightUnitPath x)

attribute [local instance] DiskModel.laws

lemma sectorMap_assoc [IntervalOperations] [E.HasTraces] [E.RespectsLayouts]
    (M : SectorEvaluation E)
    (x : TanglePresentation p q) (y : TanglePresentation q r) (z : TanglePresentation r s) :
    (sectorMap M p s).arrowUnit (assocTag E.ordinary x.unframed y.unframed z.unframed) =
      ofIso (E.framedAssoc x y z) :=
  sectorMap_pairing M (E.assocPath x y z) (E.c_assocPath x y z) (E.cubeHom_assocPath x y z)

omit [HasMovieOperations] in
private lemma iso_retag {A B C : Morita.BundledCategory} {F G : A.tensorProduct B ⥤₀ C}
    (e : F = G) (a : A) (b : B) (c : C) (t : C.Iso (F.obj (a, b)) c) :
    ofIso t = ofIso (layoutIsoRetag e a b c t) := by
  subst e
  rfl

variable (E)

section
attribute [local irreducible] orient

lemma move_eq_iso (m : Composition E.cubes.juxtaposition p q r s i j)
    (x : TanglePresentation p q) (y : TanglePresentation r s) :
    comparisonTag E.cubes m x.unframed y.unframed = ofIso (layoutIso E.cubes m x.way y.way) := by
  induction x using TanglePresentation.viaWay
  induction y using TanglePresentation.viaWay
  rename_i a d
  exact iso_retag (functor_eq_orient m)
    (E.cubes.obj a) (E.cubes.obj d) (E.cubes.obj (m.act a d)) (E.cubes.chainIso m a d)

omit [HasMovieOperations] in
private lemma evaluation_eq_inducedMap {T : TangleOperations} {J : Juxtaposition T}
    (S : Sector) (m : Composition J p q r s i j) :
    modelOperation S m = IndexedFamily.onLabels (m.functor S) := rfl

lemma evaluation_eq_orientedMap (m : Composition E.cubes.juxtaposition p q r s i j) :
    modelOperation webSector m = IndexedFamily.onLabels (orient m) :=
  (evaluation_eq_inducedMap webSector m).trans (congrArg IndexedFamily.onLabels
      (functor_eq_orient m))

end

variable [IntervalOperations] {E} {M : SectorEvaluation E} {B : (orderedSystem E.ordinary).Lift}
variable (b : OrderedEnhancement E.cylinderIso M B)

def liftedSectorMap (p q : OrderedConfig) : B.cat p q ⟶ targetCategory p q :=
  b.gradedComparison.compareCell p q

lemma liftedSectorMap_over (p q : OrderedConfig) :
    DGModel.Over (B.cell p q) (DGModel.canonical _) (liftedSectorMap b p q) (sectorMap M p q) :=
  b.gradedComparison.over p q

lemma liftedSectorMap_label (x : TanglePresentation p q) :
    (liftedSectorMap b p q).obj x.unframed = E.framedComplex x :=
  (congrFun (liftedSectorMap_over b p q).obj x.unframed).trans (sectorMap_label M x)

structure LabeledTangle (T : LabelFamily) (B : (orderedSystem E.ordinary).Lift)
    (p q : OrderedConfig) where
  obj : T.obj (B.cat p q)
  tangle : T.Parameters → TanglePresentation p q
  obj_eq_label (i : T.Parameters) : T.valueAt obj i = (tangle i).unframed

variable {T : LabelFamily}

def labelObject (E : DiskModel) (T : LabelFamily) (B : (orderedSystem E.ordinary).Lift)
    (p q : OrderedConfig)
    (x : T.obj (B.cat p q)) : LabeledTangle T B p q :=
  ⟨x, fun i => TanglePresentation.ofUnframed (T.valueAt x i), fun _ => rfl⟩

def unitTangle (E : DiskModel) (T : LabelFamily) (B : (orderedSystem E.ordinary).Lift)
    (p : OrderedConfig) :
    LabeledTangle T B p p where
  obj := B.modelObject T.toLaxLabels (Skein.DiskEnhancement.idle p.config)
  tangle _ := E.unitTangle p
  obj_eq_label _ := B.valueAt_modelObject ..

def stack (a : LabeledTangle T B p q) (c : LabeledTangle T B q r) :
    LabeledTangle T B p r where
  obj := B.stack T.toLaxLabels a.obj c.obj
  tangle i := E.stack (a.tangle i) (c.tangle i)
  obj_eq_label i := by rw [B.valueAt_stack,a.obj_eq_label,c.obj_eq_label]; rfl

def juxtapose (e : Skein.SignedDisk.OrderedPair) (a : LabeledTangle T B p q)
    (c : LabeledTangle T B r s) :
    LabeledTangle T B (E.cubes.juxtaposition.cat e p r) (E.cubes.juxtaposition.cat e q s) where
  obj := T.map (b.gradedComparison.act (.beside e p q r s)) (T.pair a.obj c.obj)
  tangle i := (E.path e p q r s).join (a.tangle i) (c.tangle i)
  obj_eq_label i := by
    rw [T.valueAt_map, T.valueAt_pair, a.obj_eq_label, c.obj_eq_label,
        (b.gradedComparison.correct _).over.obj]
    exact DecoratedTangle.unphased_ext rfl

def evaluate (a : LabeledTangle T B p q) : IndexedFamily T (ZeroSector p q) where
  family := T.map (liftedSectorMap b p q) a.obj
  label i := E.framedComplex (a.tangle i)
  comparisonTag i := by rw [T.valueAt_map,a.obj_eq_label]; exact liftedSectorMap_label b _

lemma evaluate_move (m : Composition E.cubes.juxtaposition p q r s i j)
    (a : LabeledTangle T B p q) (c : LabeledTangle T B r s) :
    T.RelatedBy (IndexedFamily.both (orient m) (evaluate b a) (evaluate b c)).family
      (T.map (liftedSectorMap b i j) (T.map (b.gradedComparison.act m) (T.pair a.obj c.obj)))
      (fun k => ofIso (layoutIso E.cubes m (a.tangle k).way (c.tangle k).way)) := by
  have v := T.eval (b.gradedComparison.correct m).via (T.pair a.obj c.obj)
  rw [LaxLabels.map_comp, LaxLabels.map_comp, LaxLabels.map_tensor,
      evaluation_eq_orientedMap E m] at v
  refine v.congr (fun k => ?_)
  rw [T.valueAt_pair, a.obj_eq_label, c.obj_eq_label]
  exact move_eq_iso E m _ _

open Skein.DiskEnhancement.IndexedFamily
local notation "Step" => IndexedFamily.Step

omit [IntervalOperations] in
section

abbrev unitObject (p : OrderedConfig) : ZeroSector p p :=
  unitComplex .special (boundaryDegree p)

abbrev unitLabel (T : LabelFamily) (p : OrderedConfig) :=
  IndexedFamily.constantLabel T (ZeroSector p p) (unitObject p)

abbrev verticalFunctor (p q r : OrderedConfig) :
    (ZeroSector p q).tensorProduct (ZeroSector q r) ⥤₀ (ZeroSector p r) :=
  stackFunctor .special

abbrev horizontalFunctor (E : DiskModel) (e : Skein.SignedDisk.OrderedPair)
    (p q r s : OrderedConfig) :
    (ZeroSector p q).tensorProduct (ZeroSector r s) ⥤₀ ZeroSector (E.cubes.juxtaposition.cat e p r)
      (E.cubes.juxtaposition.cat e q s) :=
  sideFunctor (boundaryDegree_cat E.cubes.juxtaposition e p r)
    (boundaryDegree_cat E.cubes.juxtaposition e q s) .special

abbrev verticalLabels (a : IndexedFamily T (ZeroSector p q))
    (c : IndexedFamily T (ZeroSector q r)) :
    IndexedFamily T (ZeroSector p r) :=
  IndexedFamily.both (verticalFunctor p q r) a c

abbrev horizontalLabels (E : DiskModel) (e : Skein.SignedDisk.OrderedPair)
    (a : IndexedFamily T (ZeroSector p q)) (c : IndexedFamily T (ZeroSector r s)) :
    IndexedFamily T (ZeroSector (E.cubes.juxtaposition.cat e p r)
        (E.cubes.juxtaposition.cat e q s)) :=
  IndexedFamily.both (horizontalFunctor E e p q r s) a c

end

lemma evaluate_stack (a : LabeledTangle T B p q) (c : LabeledTangle T B q r) :
    Step (verticalLabels (evaluate b a) (evaluate b c)) (evaluate b (DiskAction.stack a c))
      (fun i => E.stackLayout (a.tangle i) (c.tangle i)) := by
  have v := evaluate_move b (.stack p q r) a c
  rw [← b.x] at v
  exact v

lemma evaluate_juxtapose (e : Skein.SignedDisk.OrderedPair) (a : LabeledTangle T B p q)
    (c : LabeledTangle T B r s) :
    Step (horizontalLabels E e (evaluate b a) (evaluate b c))
      (evaluate b (DiskAction.juxtapose b e a c))
      (fun i => E.sideLayout e (a.tangle i) (c.tangle i)) :=
  evaluate_move b (.beside e p q r s) a c

lemma evaluate_unit (T : LabelFamily) (p : OrderedConfig) :
    Step (unitLabel T p) (evaluate b (unitTangle E T B p)) (fun _ => E.unitLayout p) := by
  change T.RelatedBy _ (T.map (liftedSectorMap b p p) (T.labelOfObj (E.unitTangle p).unframed)) _
  rw [LaxLabels.map_labelOfObj, liftedSectorMap_label]
  exact IndexedFamily.Step.at_here (A := ZeroSector p p) T (E.unitLayout p)

open Skein.SignedDisk.MovieMap (stackLeftUnitIso stackRightUnitIso stackAssocIso interchangeIso)

structure CompositionCoherence (E : DiskModel) : Prop where
  left {T : LabelFamily} {p q : OrderedConfig} (a : IndexedFamily T (ZeroSector p q)) :
    Step (verticalLabels (unitLabel T p) a) a (fun i => stackLeftUnitIso (a.label i))
  right {T : LabelFamily} {p q : OrderedConfig} (a : IndexedFamily T (ZeroSector p q)) :
    Step (verticalLabels a (unitLabel T q)) a (fun i => stackRightUnitIso (a.label i))
  assoc {T : LabelFamily} {p q r s : OrderedConfig} (a : IndexedFamily T (ZeroSector p q)) (c : IndexedFamily T (ZeroSector q r)) (d : IndexedFamily T (ZeroSector r s)) :
    Step (verticalLabels (verticalLabels a c) d) (verticalLabels a (verticalLabels c d))
      (fun i => stackAssocIso (a.label i) (c.label i) (d.label i))
  interchange {T : LabelFamily} {p q r i j k : OrderedConfig} (W : Interchange E.cubes.juxtaposition p q r i j k)
      (a : IndexedFamily T (ZeroSector p q)) (c : IndexedFamily T (ZeroSector q r))
      (u : IndexedFamily T (ZeroSector i j)) (v : IndexedFamily T (ZeroSector j k)) :
    Step (horizontalLabels E W.axis (verticalLabels a c) (verticalLabels u v))
      (verticalLabels (horizontalLabels E W.axis a u) (horizontalLabels E W.axis c v))
      (fun t => interchangeIso W.l W.m W.rgt (a.label t) (c.label t) (u.label t) (v.label t))

namespace CompositionCoherence

variable (h : CompositionCoherence E)
include h

lemma leftTag (a : LabeledTangle T B p q) :
    Step (evaluate b (DiskAction.stack (unitTangle E T B p) a)) (evaluate b a)
      (fun i => E.framedLeftUnit (a.tangle i)) :=
  (((evaluate_unit b T p).both (verticalFunctor p p q) (.refl (evaluate b a))).trans
    (evaluate_stack b _ a)).symm.trans (h.left (evaluate b a))

lemma rightTag (a : LabeledTangle T B p q) :
    Step (evaluate b (DiskAction.stack a (unitTangle E T B q))) (evaluate b a)
      (fun i => E.framedRightUnit (a.tangle i)) :=
  (((IndexedFamily.Step.refl (evaluate b a)).both (verticalFunctor p q q)
        (evaluate_unit b T q)).trans
    (evaluate_stack b a _)).symm.trans (h.right (evaluate b a))

lemma assoc_labels (a : LabeledTangle T B p q) (c : LabeledTangle T B q r)
    (d : LabeledTangle T B r s) :
    Step (evaluate b (DiskAction.stack (DiskAction.stack a c) d))
      (evaluate b (DiskAction.stack a (DiskAction.stack c d)))
      (fun i => E.framedAssoc (a.tangle i) (c.tangle i) (d.tangle i)) := by
  have l :=
    ((evaluate_stack b a c).both (verticalFunctor p r s) (.refl (evaluate b d))).trans
      (evaluate_stack b _ _)
  have r :=
    ((IndexedFamily.Step.refl (evaluate b a)).both (verticalFunctor p q s)
        (evaluate_stack b c d)).trans (evaluate_stack b _ _)
  exact l.symm.trans ((h.assoc _ _ _).trans r)

lemma interchange_labels [E.RespectsSide] {k : OrderedConfig}
    (W : Interchange E.cubes.juxtaposition p q r i j k)
    (a : LabeledTangle T B p q) (c : LabeledTangle T B q r)
    (u : LabeledTangle T B i j) (v : LabeledTangle T B j k) :
    Step (evaluate b (DiskAction.juxtapose b W.axis (DiskAction.stack a c) (DiskAction.stack u v)))
      (evaluate b (DiskAction.stack (DiskAction.juxtapose b W.axis a u)
            (DiskAction.juxtapose b W.axis c v)))
      (fun t => E.cubeHomAlign (W.meet E.stackPlacement (a.tangle t) (c.tangle t) (u.tangle t)
            (v.tangle t))) := by
  have l := ((evaluate_stack b a c).both (horizontalFunctor E W.axis p r i k)
      (evaluate_stack b u v)).trans (evaluate_juxtapose b W.axis _ _)
  have r :=
    ((evaluate_juxtapose b W.axis a u).both (verticalFunctor _ _ _)
        (evaluate_juxtapose b W.axis c v)).trans
    (evaluate_stack b _ _)
  refine (l.symm.trans ((h.interchange W _ _ _ _).trans r)).congr ?_
  exact fun t => (E.cubeHomCross W (a.tangle t) (c.tangle t) (u.tangle t) (v.tangle t)).symm

omit h in
private lemma obj_eq_of_evaluate (a c : LabeledTangle T B p q)
    (e : ∀ t, a.tangle t = c.tangle t)
    (v : Step (evaluate b a) (evaluate b c) (fun t => E.cubeHomAlign (e t))) :
    a.obj = c.obj := by
  apply T.reflect (b.gradedComparison.ff p q)
  · intro t; rw [a.obj_eq_label, c.obj_eq_label, e]
  apply T.one.mp
  exact LabelFamily.RelatedBy.congr v (fun t => align_eq_one (e t))
where
  align_eq_one {x y : TanglePresentation p q} (e : x = y) : ofIso (E.cubeHomAlign e) = 1 := by
    cases e; exact ofIso_refl _

lemma interchange_obj [E.RespectsSide] {k : OrderedConfig}
    (W : Interchange E.cubes.juxtaposition p q r i j k)
    (a : LabeledTangle T B p q) (c : LabeledTangle T B q r)
    (u : LabeledTangle T B i j) (v : LabeledTangle T B j k) :
    (DiskAction.juxtapose b W.axis (DiskAction.stack a c) (DiskAction.stack u v)).obj =
      (DiskAction.stack (DiskAction.juxtapose b W.axis a u)
          (DiskAction.juxtapose b W.axis c v)).obj :=
  obj_eq_of_evaluate b _ _ (fun _ => W.meet E.stackPlacement _ _ _ _)
    (h.interchange_labels b W a c u v)

theorem compatible [E.HasTraces] [E.RespectsSide] : CoherenceLaws b := by
  let : E.RespectsLayouts := E.stackIso
  refine ⟨CompositionSystem.Lift.test_coherent (liftedSectorMap_over b)
      (comparison_ff E.cylinderIso M)
    ?_ ?_ ?_, ?_⟩
  · intro p q T a
    exact LabelFamily.RelatedBy.congr (h.leftTag b (labelObject E T B p q a))
      (fun i => (sectorMap_leftUnit M ((labelObject E T B p q a).tangle i)).symm)
  · intro p q T a
    exact LabelFamily.RelatedBy.congr (h.rightTag b (labelObject E T B p q a))
      (fun i => (sectorMap_rightUnit M ((labelObject E T B p q a).tangle i)).symm)
  · intro p q r s T a c d
    exact LabelFamily.RelatedBy.congr
      (h.assoc_labels b (labelObject E T B p q a) (labelObject E T B q r c) (labelObject E T B r s d))
      (fun _ => (sectorMap_assoc M _ _ _).symm)
  rintro e ⟨p, i⟩ ⟨q, j⟩ ⟨r, k⟩
  apply LabelFamily.four_ext
  intro T a u c v
  rw [LaxLabels.map_comp, pairComposition, map_tensorCompose, LaxLabels.map_comp,
      LaxLabels.map_tensor]
  exact h.interchange_obj b ⟨e⟩ (labelObject E T B p q a) (labelObject E T B q r c)
    (labelObject E T B i j u) (labelObject E T B j k v)

end CompositionCoherence

end Excision.DiskAction

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Excision.DiskAction
open OAI.CategoryTheory.DG
open _root_.CategoryTheory Category MonoidalCategory

open Skein.DiskEnhancement OAI.CategoryTheory.DG.MarkedDG Skein.SignedDisk
  Skein.SignedDisk.WebSector Skein.SignedDisk.TangleCategory
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open Skein.CylinderMovie Skein.PhasedTangle Skein.CylinderReparam Skein.TangleCategory

section

open Skein.Projection
open Skein.SignedDisk.MovieMap

local notation "Belt" => Manifold.Gluing.Band

variable {p q : OrderedConfig}

private lemma exists_interior_slice (r : BasedTangle p.orderedDiagram q.orderedDiagram) (x : ℝ) :
    ∃ u : Belt, ∀ y, r.field (x, y) = r.field (u.val, y) := by
  obtain ⟨d, k, l, w⟩ := r.tangleFamily.productEnds
  obtain ⟨u, h, i⟩ := exists_between (max_lt k zero_lt_one)
  obtain ⟨a, b⟩ := max_lt_iff.mp h
  rcases lt_or_ge d x with m | m
  · exact ⟨⟨u, show -1 < u ∧ u < 1 from ⟨by linarith, i⟩⟩,
      fun y => (w 0 x m y).trans (w 0 u a y).symm⟩
  rcases lt_or_ge x (-d) with n | n
  · exact ⟨⟨-u, show -1 < -u ∧ -u < 1 from ⟨neg_lt_neg i, by linarith⟩⟩,
      fun y => (l 0 x n y).trans (l 0 _ (neg_lt_neg a) y).symm⟩
  exact ⟨⟨x, show -1 < x ∧ x < 1 from ⟨(neg_lt_neg k).trans_le n, m.trans_lt k⟩⟩,
    fun _ => rfl⟩

private lemma mem_support_of_ne_zero (r : TanglePresentation p q) {x : ℝ} {z : TransversePlane}
    (m : r.basedTangle.field (x, z) ≠ 0)
    (u : Belt) (h : ∀ y, r.basedTangle.field (x, y) = r.basedTangle.field (u.val, y)) :
    ∃ a, plateCoords a = z ∧ (a, u) ∈ Skein.TangleCategory.support r.unframed.tangle.w := by

  obtain ⟨a, rfl⟩ :=
    show z ∈ Set.range plateCoords from plateCoords_range.symm ▸ r.basedTangle.inDisk m
  refine ⟨a, rfl, ?_⟩
  rw [r.crop]
  rw [h] at m
  exact (boxChart.crop_mark ..).mpr m

lemma planar_of_uncreased (r : TanglePresentation p q)
    (h : Skein.CouponArray.DistinctProjections r.unframed) :
    Generators.InjectiveProjection r.basedTangle.toTangle := by
  constructor
  · rintro ⟨x, y⟩ m ⟨x', y'⟩ n e
    obtain ⟨rfl, k⟩ := Prod.mk.inj e
    obtain ⟨u, f⟩ := exists_interior_slice r.basedTangle x
    obtain ⟨a, rfl, t⟩ := mem_support_of_ne_zero r m u f
    obtain ⟨b, rfl, s⟩ := mem_support_of_ne_zero r n u f
    cases congrArg Prod.fst (h.1 t s (Prod.ext rfl k))
    rfl
  rintro ⟨x, y⟩ m
  obtain ⟨u, f⟩ := exists_interior_slice r.basedTangle x
  obtain ⟨a, rfl, t⟩ := mem_support_of_ne_zero r m u f
  rw [f, ← planeEquiv_vertical, ← r.based_eq, strand_frame, ← r.unframed_eq]
  exact fun e => h.2 _ t (TangleCategory.planeEquiv.injective (e.trans (map_zero _).symm))

lemma tangle_induction (d : Generators.GeneratorData)
    (P : ∀ {p q}, TanglePresentation p q → Prop)
    (pearl : ∀ {p q} (x : TanglePresentation p q), Generators.BrickAtBothBases x.basedTangle → P x)
    (linked : ∀ {p q} (x y : TanglePresentation p q), Isotopic x.basedTangle y.basedTangle → P y →
        P x)
    (stack : ∀ {p q r} (x : TanglePresentation p q) (y : TanglePresentation q r)
        (z : TanglePresentation p r),
      z.basedTangle = x.basedTangle.stack y.basedTangle .mid → P x → P y → P z)
    (x : TanglePresentation p q) : P x := by
  refine d.all (fun {i j} w =>
    ∀ (p q : OrderedConfig), i = p.orderedDiagram → j = q.orderedDiagram →
    ∀ x : TanglePresentation p q, w.field = x.basedTangle.field → P x) ?_ ?_ ?_ x.basedTangle p q rfl rfl x rfl
  · rintro _ _ X Y h k p q rfl rfl x e
    cases BasedTangle.ext e
    exact linked x (.ofBasedTangle Y) h (k p q rfl rfl (.ofBasedTangle Y) rfl)
  · rintro _ j _ X Y Z e h k p q rfl rfl x f
    cases BasedTangle.ext f
    obtain ⟨r, rfl⟩ := orderedDiagram_surjective j
    exact stack (.ofBasedTangle X) (.ofBasedTangle Y) x (BasedTangle.ext (congrArg Tangle.field e))
      (h p r rfl rfl _ rfl) (k r q rfl rfl _ rfl)

  rintro _ _ X h p q rfl rfl x e
  cases BasedTangle.ext e
  exact pearl x h

end

def ScalarUnits : Prop :=
  ∀ a : BoundaryDegree, Generators.GradedBrick (S := sector a a) ((unitPoint a).obj ())

variable [HasMovieOperations] [IntervalOperations] {E : DiskModel} {M : SectorEvaluation E}
  {B : (orderedSystem E.ordinary).Lift}
variable (b : OrderedEnhancement E.cylinderIso M B)
variable {p q r s i j : OrderedConfig}

attribute [local irreducible] CategoryTheory.TwistedComplex.twisted

lemma shift_liftedSectorMap (x : TanglePresentation p q) :
    ∃ k : ℤ, Nonempty ((ZeroSector p q).ShiftedIso x.reducedComplex
        ((liftedSectorMap b p q).obj x.unframed) (0, k)) := by
  rw [liftedSectorMap_label]
  obtain ⟨k, h⟩ := E.shiftMap_centered x
  obtain ⟨_, t⟩ := E.shiftMap_inv x
  exact ⟨k, ⟨_, _, h, inverse_gr t h, t⟩⟩

lemma liftedSectorMap_ff (p q : OrderedConfig) : QuasiFullyFaithful (liftedSectorMap b p q) :=
  b.gradedComparison.ff p q

lemma morita_liftedSectorMap (d : Generators.GeneratorData) (p q : OrderedConfig) :
    HasPureGenerators (B.cat p q) ∧ MarkedDG.Morita (liftedSectorMap b p q) := by
  let a := d.array p.orderedDiagram q.orderedDiagram
  refine morita_of_shiftedGenerators (A := ZeroSector p q) (liftedSectorMap_ff b p q) _ _
    (fun i => shift_liftedSectorMap b (.ofBasedTangle (a.tangle i))) (Generators.GeneratedByCones.generates a.gen_special)
    (fun i j => ?_)
  exact fun _ _ h n => (a.special i j _ _ h n).1

include b in
lemma scalarEnd_of_scalarRod (x : TanglePresentation p q)
    (h : Generators.BrickAtBothBases x.basedTangle) :
    PositiveSimple (B.cat p q) x.unframed := by
  obtain ⟨_, ⟨k⟩⟩ := shift_liftedSectorMap b x
  exact ((liftedSectorMap_ff b p q).positiveSimple _).mp (shift_scalarEnd k ⟨h.2.2.1, h.2.2.2⟩)

lemma adjacent_of_linked (x y : TanglePresentation p q)
    (h : MovieMap.Isotopic x.basedTangle y.basedTangle) :
    IsoObj (X := B.cat p q) x.unframed y.unframed :=
  ((B.cell p q).equivalentObject ..).mpr
    ⟨_, ArrowUnit.representsIso_ofIso (E.ordinary.iso ((nonempty_objectPath_iff_isotopic x y).mpr h).some)⟩

include b in
lemma complete (d : Generators.GeneratorData) : (orderedComposition B).GeneratedBySimple := by
  intro P lit neighbor join p q i
  refine tangle_induction d (fun x => P _ _ x.unframed)
    (fun x h => lit _ _ _ (scalarEnd_of_scalarRod b x h))
    (fun x y h => neighbor _ _ _ _ (adjacent_of_linked x y h).symm) ?_ (.ofUnframed i)
  intro u v w x y z h a c
  obtain rfl : z = E.stack x y := TanglePresentation.basedTangle_injective h
  have s := join u v w x.unframed y.unframed a c
  change P u w ((B.mul u v w).obj (x.unframed, y.unframed)) at s
  rw [B.mul_obj] at s
  exact s

lemma unitPoint_match (p : OrderedConfig) :
    IsoObj (X := targetCategory p p) ((unitPoint (TangleCategory.boundaryDegree p)).obj ())
      ((liftedSectorMap b p p).obj ((E.unitTangle p).unframed)) := by
  rw [liftedSectorMap_label]
  exact ⟨_, ArrowUnit.representsIso_ofIso (E.unitLayout p)⟩

lemma unitPoint_akin (p : OrderedConfig) :
    EquivalentArrows (unitPoint (TangleCategory.boundaryDegree p))
      ((B.cat p p).point ((orderedComposition B).unit p) ≫ liftedSectorMap b p p) := by
  obtain ⟨t, h⟩ := unitPoint_match b p
  exact ⟨fun _ => t, comparison_ground h⟩

include b in
lemma scalarEnd_unit (c : ScalarUnits) (p : OrderedConfig) :
    PositiveSimple (B.cat p p) ((orderedComposition B).unit p) :=
  ((liftedSectorMap_ff b p p).positiveSimple _).mp
    ((unitPoint_match b p).positiveSimple ⟨(c _).2.1, (c _).2.2⟩)

include b in
lemma fullyFaithful_emptyPoint (d : FullyFaithfulEmptyUnit) :
    QuasiFullyFaithful ((B.cat .nil .nil).point ((orderedComposition B).unit .nil)) :=
  (liftedSectorMap_ff b .nil .nil).of_comp ((unitPoint_akin b .nil).qff d)

omit [IntervalOperations] in
lemma vertical_eq_stack (p q r : OrderedConfig) :
    modelOperation webSector (.stack (J := E.cubes.juxtaposition) p q r) =
      sectorBinary (WebSector.stack (TangleCategory.boundaryDegree p)
        (TangleCategory.boundaryDegree q) (TangleCategory.boundaryDegree r)) :=
  evaluation_eq_orientedMap E _

omit [IntervalOperations] in
lemma fullyFaithful_horizontal (e : Skein.SignedDisk.OrderedPair) (p q r s : OrderedConfig) :
    QuasiFullyFaithful (modelOperation webSector (.beside (J := E.cubes.juxtaposition) e p q r
          s)) := by
  rw [evaluation_eq_orientedMap E]
  exact fullyFaithful_juxtaposition (boundaryDegree_cat E.cubes.juxtaposition e p r)
    (boundaryDegree_cat E.cubes.juxtaposition e q s)

attribute [local irreducible] Morita.IndexedCategory.tensor

include b in
lemma strong (c : ScalarUnits) (d : Generators.GeneratorData) (m : FullyFaithfulEmptyUnit) :
    (orderedComposition B).Strong (sectorClass m) := by
  refine ⟨fun p q => (morita_liftedSectorMap b d p q).1, scalarEnd_unit b c, complete b d,
    ⟨cellClasses _ m TangleCategory.boundaryDegree (fun p q => (morita_liftedSectorMap b d p q).2)
      (unitPoint_akin b) ?_⟩⟩
  intro p q r
  rw [← vertical_eq_stack (E := E)]
  change EquivalentArrows _ (B.mul p q r ≫ liftedSectorMap b p r)
  rw [b.x]
  exact (b.gradedComparison.correct _).via.equivalentArrows

lemma fullyFaithful_horizontalLift (e : Skein.SignedDisk.OrderedPair) (x y : BoundaryPair) :
    QuasiFullyFaithful (horizontalMap b e x y) :=
  (liftedSectorMap_ff b _ _).of_comp <|
    (b.gradedComparison.correct _).via.qff (((liftedSectorMap_ff b _ _).tensor
          (liftedSectorMap_ff b _ _)).comp
      (fullyFaithful_horizontal (E := E) e _ _ _ _))

omit [HasMovieOperations] [IntervalOperations] in
lemma concentrated_of_iso {A : Morita.BundledCategory} {x y : A} (t : A.Iso x y)
    (b : CoherentScalar.PureDegreeZero (A.homComplex x x)) :
    CoherentScalar.PureDegreeZero (A.homComplex y y) :=
  (pureDegreeZero_equiv _ (t.transportHom_bijective t)).mp b

include b in
lemma concentrated_planarEnd (d : Generators.GeneratorData) (x : TanglePresentation p q)
    (h : Skein.CouponArray.DistinctProjections x.unframed) :
    CoherentScalar.PureDegreeZero ((B.cat p q).dg.homComplex x.unframed x.unframed) := by
  obtain ⟨⟨w, m, _⟩, u⟩ := d.planar _ (planar_of_uncreased x h)
  let e : (ZeroSector p q).Iso (ResolutionCube.webObject .special w) x.reducedComplex :=
    (CategoryTheory.TwistedComplex.componentIso ResolutionCube.reduceBase w).iso.trans (MovieMap.reduceIso (u w m).some.symm)
  have v :=
    concentrated_of_iso e (concentrated_of_vanishing (concentrated_web (S := webModel _ _)
          (r := .special) w w))
  obtain ⟨_, ⟨k⟩⟩ := shift_liftedSectorMap b x
  exact ((liftedSectorMap_ff b p q).pureDegreeZero _ _).mp (shift_concentrated k k rfl v)

theorem lift_properties (c : ScalarUnits) (d : Generators.GeneratorData)
    (m : FullyFaithfulEmptyUnit) :
    GenerationLaws b (sectorClass m) :=
  ⟨strong b c d m, fullyFaithful_horizontalLift b, fullyFaithful_emptyPoint b m,
      fun _ _ i => concentrated_planarEnd b d (.ofUnframed i)⟩

theorem liftCoherence_of_units [E.HasTraces] [E.RespectsSide]
    (s : CompositionCoherence E) (c : ScalarUnits) (d : Generators.GeneratorData)
      (m : FullyFaithfulEmptyUnit) :
    OrderedCriterion E.cylinderIso M (sectorClass m) :=
  ⟨fun a => s.compatible a, fun a => lift_properties a c d m⟩

end Excision.DiskAction

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Excision.DiskAction
open OAI.CategoryTheory.DG
open _root_.CategoryTheory Category MonoidalCategory

open Skein.DiskEnhancement Skein.DiskEnhancement.IndexedFamily
  OAI.CategoryTheory.BigradedDG.Morita.StrictTensor

section

variable {T : LabelFamily}
variable {A B C D : CategoryTheory.BigradedDG.Morita.BundledCategory}

def MapsLabels (F : A ⥤₀ B) (a : IndexedFamily T A) (b : IndexedFamily T B) : Prop :=
  T.map F.toMarked a.family = b.family

lemma mapsLabels (F : A ⥤₀ B) (a : IndexedFamily T A) : MapsLabels F a (mapFamily F a) := rfl

namespace MapsLabels

open OAI.CategoryTheory.DG.HasEnhancedIso

variable {a : IndexedFamily T A} {b : IndexedFamily T B} {c : IndexedFamily T C}
  {d : IndexedFamily T D}

lemma congr_iso {F G : A ⥤₀ B} {p} {b' : IndexedFamily T B}
    (h : HasEnhancedIso F G p)
    (v : MapsLabels F a b) (w : MapsLabels G a b') :
    T.RelatedBy b.family b'.family (fun i => ArrowUnit.ofIso (p (a.label i))) :=
  IndexedFamily.path p h.via a b b' (Eq.symm v) (Eq.symm w)

lemma id (a : IndexedFamily T A) : MapsLabels (idFunctor A) a a := by
  rw [MapsLabels, named_self]
  exact T.map_id _

lemma comp {F : A ⥤₀ B} {G : B ⥤₀ C}
    (v : MapsLabels F a b) (w : MapsLabels G b c) : MapsLabels (F ≫₀ G) a c := by
  rw [MapsLabels, named_comp, LaxLabels.map_comp, v]; exact w

lemma pair {F : A ⥤₀ B} {G : C ⥤₀ D} (v : MapsLabels F a b) (w : MapsLabels G c d) :
    MapsLabels (CategoryTheory.TwistedComplex.tensorFunctor F G) (a.pair c) (b.pair d) := by
  rw [MapsLabels, named_times]
  exact (T.map_tensor _ _ a.family c.family).trans (congrArg₂ T.pair v w)

lemma postcomp (F : B ⥤₀ C) {G : A ⥤₀ B} (v : MapsLabels G a b) :
    MapsLabels (G ≫₀ F) a (mapFamily F b) :=
  v.comp (mapsLabels _ _)

lemma pair_left (x : A) (b : IndexedFamily T B) :
    MapsLabels (tensorLeft x) b ((constantLabel T A x).pair b) := by
  rw [MapsLabels, named_addL]
  exact MarkedDG.map_factorR ..

lemma pair_right (a : IndexedFamily T A) (y : B) :
    MapsLabels (tensorRight y) a (a.pair (constantLabel T B y)) := by
  rw [MapsLabels, named_addR]
  exact MarkedDG.map_factorL ..

variable (a b c d)

lemma assoc : MapsLabels associatorHom ((a.pair b).pair c) (a.pair (b.pair c)) :=
  T.assoc a.family b.family c.family

lemma assoc_inv : MapsLabels associatorInv (a.pair (b.pair c)) ((a.pair b).pair c) :=
  T.assoc_inv a.family b.family c.family

lemma swap : MapsLabels braiding (a.pair b) (b.pair a) :=
  T.flip a.family b.family

lemma interchange :
    MapsLabels CategoryTheory.BigradedDG.Morita.StrictTensor.interchange
      ((a.pair b).pair (c.pair d)) ((a.pair c).pair (b.pair d)) :=
  (assoc ..).comp (((id a).pair ((assoc_inv b c d).comp
    (((swap b c).pair (id d)).comp (assoc c b d)))).comp (assoc_inv ..))

end MapsLabels
end

open Skein.SignedDisk.TangleCategory

section
attribute [local irreducible] CategoryTheory.BigradedDG.Morita.IndexedCategory.tensor
  CategoryTheory.TwistedComplex.twisted

lemma compositionCoherence [Skein.CylinderMovie.HasMovieOperations] (E : DiskModel) :
    CompositionCoherence E where
  left {T p q} a := by
    have h := MapsLabels.congr_iso HasEnhancedIso.horizontalLeft
      ((MapsLabels.pair_left (unitObject p) a).postcomp (verticalFunctor p p q))
      (MapsLabels.id a)
    exact h
  right {T p q} a := by
    have h := MapsLabels.congr_iso HasEnhancedIso.horizontalRight
      ((MapsLabels.pair_right a (unitObject q)).postcomp (verticalFunctor p q q))
      (MapsLabels.id a)
    exact h
  assoc {T p q r s} a b c := by
    have h := MapsLabels.congr_iso HasEnhancedIso.horizontalAssoc
      (((mapsLabels (verticalFunctor p q r) (a.pair b)).pair (MapsLabels.id c)).postcomp (verticalFunctor p r s))
      ((MapsLabels.assoc a b c).comp
        (((MapsLabels.id a).pair (mapsLabels (verticalFunctor q r s) (b.pair c))).postcomp (verticalFunctor p q s)))
    exact h
  interchange {T p q r i j k} W a b c d := by
    have h := MapsLabels.congr_iso (HasEnhancedIso.interchange W.l W.m W.rgt)
      (((mapsLabels (verticalFunctor p q r) (a.pair b)).pair
        (mapsLabels (verticalFunctor i j k) (c.pair d))).postcomp (horizontalFunctor E W.axis p r i k))
      ((MapsLabels.interchange a b c d).comp
        (((mapsLabels (horizontalFunctor E W.axis p q i j) (a.pair c)).pair
          (mapsLabels (horizontalFunctor E W.axis q r j k) (b.pair d))).postcomp (verticalFunctor _ _ _)))

    exact h

end

open OAI.CategoryTheory.DG.MarkedDG

lemma leftUnit_of_iso {A B : CategoryTheory.BigradedDG.Morita.BundledCategory}
    {f : A.tensorProduct B ⥤₀ B} {x : A}
    {p} (v : HasEnhancedIso (tensorLeft x ≫₀ f) (idFunctor B) p) :
    EquivalentArrows ((A.toMarked.point x ⊗ₘ 𝟙 B.toMarked) ≫ DiskAction.binaryMap f)
      (λ_ B.toMarked).hom := by
  have e := v.via.equivalentArrows.pre (λ_ B.toMarked).hom
  rw [HasEnhancedIso.named_self, HasEnhancedIso.named_comp, HasEnhancedIso.named_addL,
    Category.assoc, Iso.hom_inv_id_assoc, comp_id] at e
  exact e

attribute [local irreducible] CategoryTheory.BigradedDG.Morita.IndexedCategory.tensor
  CategoryTheory.TwistedComplex.twisted

lemma fullyFaithfulEmptyUnit_of_scalarUnits (h : ScalarUnits) : FullyFaithfulEmptyUnit :=
  fullyFaithfulEmptyUnit (zero_add _).symm
    (leftUnit_of_iso (HasEnhancedIso.verticalLeft (t := .special) (a := 0) (b := 0))) (h 0).1

def sectorClassOfScalarUnits (h : ScalarUnits) : MapClass :=
  sectorClass (fullyFaithfulEmptyUnit_of_scalarUnits h)

theorem liftCoherence_of_generators [Skein.CylinderMovie.HasMovieOperations]
    [Skein.CylinderReparam.IntervalOperations] (E : DiskModel) [E.HasTraces] [E.RespectsSide]
    (c : ScalarUnits) (d : Skein.SignedDisk.Generators.GeneratorData) (M : SectorEvaluation E) :
    OrderedCriterion E.cylinderIso M (sectorClassOfScalarUnits c) :=
  liftCoherence_of_units (compositionCoherence E) c d (fullyFaithfulEmptyUnit_of_scalarUnits c)

end Excision.DiskAction

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Excision.DiskAction
open OAI.CategoryTheory.DG
open _root_.CategoryTheory Category MonoidalCategory

open Skein.SignedDisk.TangleCategory Skein.DiskEnhancement Skein.SpatialAlgebra

attribute [local instance] Skein.BallGerm.isotopyAndCompression Skein.BallGerm.ballRealization
  Skein.CylinderMovie.hasMovieOperations Skein.CylinderReparam.intervalActions
  DiskModel.model_respectsSide DiskModel.hasTraces

lemma scalarUnits : ScalarUnits :=
  fun a => Skein.SignedDisk.Generators.gradedBrick_thin _
    (Skein.SignedDisk.WebSector.through_circleFree a)

lemma exists_axialPath :
    ConnectsTo Topology.Prism.interval 0 1 Skein.SignedDisk.OrderedConfig.config := by
  intro x
  obtain ⟨_, _, p, q, _⟩ := Skein.CouponArray.Diagram.exists_axial_isotopy x
  exact ⟨_, _, p, q⟩

lemma axiallyConnected : ConnectsToOrdered :=
  ⟨_, _, _, exists_axialPath⟩

def pointEvaluation : PrismExtension (Skein.SignedDisk.Cylinder.movieRealization.obj .bare) :=
  PrismExtension.standard _

def distinguishedMaps : OAI.CategoryTheory.DG.MarkedDG.MapClass := sectorClassOfScalarUnits scalarUnits

theorem liftCoherence (M : SectorEvaluation DiskModel.model) :
    OrderedCriterion Skein.SignedDisk.Placement.cylinderComparison M distinguishedMaps :=
  liftCoherence_of_generators DiskModel.model scalarUnits Skein.SignedDisk.Generators.generatorData
    M

def stableLiftOfEvaluation (M : SectorEvaluation DiskModel.model) :
    RigidEnhancement Skein.SignedDisk.Placement.cylinderComparison M :=
  ((liftCoherence M).rigidEnhancement pointEvaluation axiallyConnected).some

end Excision.DiskAction

end

end OAI.Geometry.ExoticSphere

/-! Here is the signature-level datum, via the vertical tower at a point. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Excision

attribute [local instance] Skein.CylinderMovie.hasMovieOperations
  Skein.BallGerm.isotopyAndCompression Skein.BallGerm.ballRealization
  Skein.CylinderReparam.intervalActions

namespace DiskAction

def stablePointLift :
    Skein.DiskEnhancement.RigidEnhancement Skein.SignedDisk.Placement.cylinderComparison
      (Skein.SignedDisk.extendComparison Skein.SignedDisk.closedStateIso
        Skein.SignedDisk.closureEquivalences Skein.SignedDisk.can_extract_closed_slot) :=
  stableLiftOfEvaluation _

end DiskAction

def markedDiskTheory :
    Skein.EnhancedSewing.WebComparison (Skein.SignedDisk.extendComparison
        Skein.SignedDisk.closedStateIso Skein.SignedDisk.closureEquivalences
        Skein.SignedDisk.can_extract_closed_slot) :=
  DiskAction.stablePointLift.history

end Excision

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Excision.DiskAction
open Skein.DiskEnhancement

attribute [local instance] Skein.CylinderMovie.hasMovieOperations
  Skein.BallGerm.isotopyAndCompression Skein.BallGerm.ballRealization
  Skein.CylinderReparam.intervalActions

def diskModel :
    Model Skein.CouponArray.Diagram.gridOperations pointEvaluation stablePointLift.lift
      Skein.CouponArray.separatedEnds :=
  ((liftCoherence _).model axiallyConnected stablePointLift pointEvaluation verticalGeneratorLaws
      horizontalBoundaryLaws (realizesStack _) generatedByBinary
    (interchangeCriterion generatedByBinary connectedSubdivisions)
    (fun _ h k => horizontal_program connectedDiskPlacements surjectiveEvaluation k h)).some

end Excision.DiskAction

end

end OAI.Geometry.ExoticSphere
