import OAI.Geometry.ExoticSphere.Holonomy.PlacementComparison
import OAI.Geometry.ExoticSphere.Holonomy.ReflectionMatrices
import OAI.Geometry.ExoticSphere.Holonomy.SignedDiskEvaluation

/-!
Evaluating the geometric diagram on singleton surfaces respects unary and binary placements and
gives the two disk comparisons.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Holonomy.cylinderDiagram

open _root_.CategoryTheory Category OAI.CategoryTheory.DG Skein.EnhancedSewing Skein.PhasedTangle
  Skein.SpatialAlgebra
open SurfaceContexts Excision.Monodromy
open OAI.CategoryTheory.DG.MarkedDG (Comparison strict strict_comp)

variable (S : PhasePair) (h : PhaseMode)
variable {F : ProductChart} (s : F.Decomposable) {P Q : Topology.Prism}

abbrev parametrized (P : Topology.Prism) := changeParameter (singleContext s) P

abbrev pointEvaluation (p : P) :
    (cylinderDiagram S h).obj (parametrized s P) ⟶ (emptyBoundaryFiber S h F.cylinder).toCategory :=
  (cylinderDiagram S h).map (active_reparametrize (parametrized s P)
      (Topology.Prism.const Topology.Prism.unit p)) ≫
  evaluate S h s

def identifyCylinderFiber (P : Topology.Prism) :
    (cylinderDiagram S h).obj (parametrized s P) ⟶ (fiber (S.globalDiagram h)
        (F.color h P)).toCategory :=
  DGCat.liftToInduced (A := (cylinderDiagram S h).obj (parametrized s P))
    (ObjectFamily.singleton (c := F.color h P)) (𝟙 _)
    (fun n => n (0 : Fin 1))
    (fun _ => funext fun i => by cases show i = (0 : Fin 1) from Subsingleton.elim (α := Fin 1) ..; rfl)

@[reassoc] lemma identifyCylinderFiber_enterFiber (P : Topology.Prism) :
    identifyCylinderFiber S h s P ≫ enterFiber _ _ = 𝟙 _ :=
  DGCat.liftToInduced_point (A := (cylinderDiagram S h).obj (parametrized s P)) _ _ _ _

lemma pointEvaluation_sample (p : P) :
    identifyCylinderFiber S h s P ≫
      sample (S.globalDiagram h) (F.color h P) p ≫ inv (enterPhasedFiber _ _) =
    pointEvaluation S h s p := by
  erw [← cancel_mono (sectionAt S h s)]
  unfold pointEvaluation
  erw [assoc _ (evaluate S h s), evaluate_sectionAt, comp_id, sectionAt_eq, assoc, assoc,
    IsIso.inv_hom_id_assoc, sample_enter_assoc, fiberPull_enter, identifyCylinderFiber_enterFiber_assoc]
  change _ = (labelledDiagram (S.globalDiagram h)).map
    ((cylinder_preservesCuts h).active (active_reparametrize (parametrized s P) (Topology.Prism.const Topology.Prism.unit p)))
  simp only [cylinderMap_reparametrize]

abbrev readWire (n : SectionLabels (parametrized s P) h) (p : P) :
    PhasedTangle (nil h F.cylinder) :=
  SurfaceContexts.readWire F p (n (0 : Fin 1))

lemma readWire_pp (n : SectionLabels (parametrized s P) h) :
    DecoratedTanglePlot (fun p => decoratedTangle (cylinderDiagram.readWire h s n p)) :=
  (n (0 : Fin 1)).pp

lemma pointEvaluation_obj (p : P) (n : SectionLabels (parametrized s P) h) :
    (pointEvaluation S h s p).obj n = cylinderDiagram.readWire h s n p := by
  change extractWire _ (pushLabels _ n) = _
  rw [pushLabels_reparametrize]
  rfl

lemma pointEvaluation_via (e : Bool → Q) (r : Q ⟶ P) :
    MarkedDG.Comparison (strict (pointEvaluation S h s (r (e false))))
      (strict (pointEvaluation S h s (r (e true))))
      (fun n => familyTransport (S.isLocal h) e (fun q => cylinderDiagram.readWire h s n (r q))
        ((readWire_pp h s n).reindex (Topology.Prism.piecewiseLinear r))) := by
  let d := identifyCylinderFiber S h s P ≫ fiberPull (S.globalDiagram h) (F.color h P) r
  let A := chamberCylinder (S.isLocal h) e (nil h F.cylinder)
  have m i : strict (pointEvaluation S h s (r (e i))) =
      strict d ≫ strict (A.eval i) := by
    rw [← strict_comp]
    congr 1
    change _ = (identifyCylinderFiber S h s P ≫ fiberPull (S.globalDiagram h) (F.color h P) r) ≫
      sample (S.globalDiagram h) ((F.color h P).pull r) (e i) ≫
      inv (enterPhasedFiber (S.globalDiagram h) (nil h F.cylinder))
    erw [assoc, sample_pull_assoc]
    exact (pointEvaluation_sample ..).symm
  rw [m, m]
  exact A.transport_via.pre (strict d)

lemma steady_forgetPaths (e : Bool → P) (x : PhasedSite h) (w : P → PhasedTangle x)
    (pp : DecoratedTanglePlot (decoratedTangle ∘ w))
    (c : PhasedTangle x) (k : ∀ p, w p = c) :
    familyTransport (S.isLocal _) e w pp = 1 := by
  cases funext k
  exact (chamberCylinder (S.isLocal _) e x).transport_constantPath c

end Holonomy.cylinderDiagram

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Holonomy.cylinderDiagram

open _root_.CategoryTheory Category OAI.CategoryTheory.DG Skein.EnhancedSewing Skein.PhasedTangle
  Skein.SpatialAlgebra
open AtlasContexts Skein.SpatialAlgebra.BinaryArrow Skein.SpatialAlgebra.Index

variable (S : PhasePair) (h : PhaseMode)

variable {A : Atlas} (l : Fin 2 → A.Label) (k : A.Label)
  (q : SplitDirectEmbedding (A.productChart (l 0)) (A.productChart (l 1)) (A.productChart k))

abbrev parts : Bool → Color (allSignatures h) Topology.Prism.unit :=
  fun i => vertex (paired (nil h (A.productChart (l 0)).cylinder)
    (nil h (A.productChart (l 1)).cylinder) i)

def reassemble : (surfaceDiagram A h).obj (pairContext l) ⟶ binaryArrow (parts h l) :=
  event (𝟙 _)
    (Fin.cases (Operation.var _ (0 : Fin 2))
      (Fin.cases (Operation.var _ (1 : Fin 2)) (fun i => i.elim0))) (by
      intro i k j hj hk
      change Fin 2 at i k j
      fin_cases i <;> fin_cases k
      · rfl
      · exact absurd ((show j = 0 from hj).symm.trans (show j = 1 from hk)) (by decide)
      · exact absurd ((show j = 1 from hj).symm.trans (show j = 0 from hk)) (by decide)
      · rfl)

lemma active_reassemble : Active (reassemble h l) := by
  rw [Index.active_iff]
  intro i
  change Fin 2 at i
  use i
  fin_cases i <;> rfl

lemma reassemble_lhs :
    reassemble h l ≫ lhs _ = (surfaceDiagram A h).map (pairProjection l 0) := by
  refine Index.ext rfl fun i => ?_
  exact (Operation.var_sub (0 : Fin 2) _ (Index.disjointUses (reassemble h l))).trans
    (DisjointFamily.inducedOperation_var (fun i => A.productChart (l i)) (0 : Fin 2)).symm

lemma reassemble_rhs :
    reassemble h l ≫ rhs _ = (surfaceDiagram A h).map (pairProjection l 1) := by
  refine Index.ext rfl fun i => ?_
  exact (Operation.var_sub (1 : Fin 2) _ (Index.disjointUses (reassemble h l))).trans
    (DisjointFamily.inducedOperation_var (fun i => A.productChart (l i)) (1 : Fin 2)).symm

abbrev binaryStage :
    OperationFamily (parts h l) ((A.productChart k).color h Topology.Prism.unit) :=
  binaryAtVertex (phasedBinary (emptyInsertions.binaryOp h _ _ _ q.toCylinderPlacement))

lemma surfaceDiagram_binaryPlacement :
    (surfaceDiagram A h).map (binaryPlacement l k q) =
      reassemble h l ≫ BinaryArrow.arrow (binaryStage h l k q) := by
  symm
  let w := binaryStage h l k q
  have u (j : Fin 1) (i : Fin 2) :
      i ∈ (operations (reassemble h l ≫ BinaryArrow.arrow w) j).used ↔ hits (binaryPlacement l k q) i j := by
    obtain ⟨y, hy⟩ :=
      (Index.active_iff _).mp ((active_reassemble h l).comp (BinaryArrow.active w)) i
    cases show y = j from Subsingleton.elim (α := Fin 1) ..
    exact iff_of_true hy trivial

  refine AtlasContexts.eq_map_of_restrictions (h := h) (binaryPlacement l k q) _ rfl u ?_ ?_
  · intro j z i hi
    change Fin 2 at i
    have ci : i ∈ (binaryOp w).used := by rw [BinaryArrow.used]; exact Set.mem_univ i
    have ri : i ∈ (operations (reassemble h l) i).used := by fin_cases i <;> rfl
    refine (congrArg Leg.embedding ((binaryOp w).leg_sub _ (Index.disjointUses (reassemble h l)) z
          ci ri)).trans ?_
    have ui : (i == 1) ∈ w.total.used := by rw [OperationFamily.used_total]; exact Set.mem_univ _
    have pi : i ∈ (inputVar (parts h l) (i == 1)).used := by fin_cases i <;> rfl
    erw [w.total.leg_sub _ (BinaryArrow.disjointUses _) z ui pi, w.leg_total z (i == 1)]
    fin_cases i <;> rfl
  · exact funext fun _ => ObjectFamily.ext fun _ => congrArg decoratedTangle
      (emptyInsertions.binary_empty h _ _ _ q.toCylinderPlacement)

variable (a : A.Decomposable)

open MonoidalCategory
open OAI.CategoryTheory.DG.MarkedDG (strict strict_comp strict_id)

lemma reassemble_split :
    (labelledDiagram (S.globalDiagram h)).map (active_reassemble h l) ≫
      (labelledDiagram (S.globalDiagram h)).split (cuts _) =
      (restrictToAtlas a (cylinderDiagram S h)).split (tie l) := by
  refine ((labelledDiagram (S.globalDiagram h)).natural (cylinder_strictOnSlots.preservesSlots.cuts
        (tie l)) (cuts _)
    (active_reassemble h l) (.id _) (.id _)
    ((reassemble_lhs h l).trans (comp_id _).symm)
    ((reassemble_rhs h l).trans (comp_id _).symm)).trans ?_
  erw [SplitDiagram.map_id, SplitDiagram.map_id, id_tensorHom_id, comp_id]
  rfl

lemma onset_knot :
    strict ((restrictToAtlas a (cylinderDiagram S h)).split (tie l)) ≫
      (S.isLocal h).labeledPair (binaryStage h l k q) =
      strict ((restrictToAtlas a (cylinderDiagram S h)).map (binaryPlacement_active l k q)) := by
  erw [← reassemble_split, strict_comp, assoc, IsLocal.labeledPair_pre,
    ← strict_comp, ← SplitDiagram.map_comp]
  simp only [← surfaceDiagram_binaryPlacement]
  rfl

@[reassoc] lemma phasedBinary_sectionAt :
    (S.isLocal h).phasedBinary (emptyInsertions.binaryOp h _ _ _ q.toCylinderPlacement) ≫
      strict (sectionAt S h (a k)) =
      (strict (sectionAt S h (a (l 0))) ⊗ₘ strict (sectionAt S h (a (l 1)))) ≫
      (S.isLocal h).labeledPair (binaryStage h l k q) := by
  simp only [sectionAt_eq, strict_comp]
  erw [IsLocal.phasedBinary_enter_assoc, IsLocal.pair_enter_assoc, IsLocal.fiberPair_enter,
    ← assoc, ← assoc, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
  simp only [assoc]
  rfl

private lemma reverse_square {A B C X Y Z : DGCat}
    (i : A ⟶ X) (j : B ⟶ Y) (k : C ⟶ Z) [IsIso k]
    (i' : X ⟶ A) (j' : Y ⟶ B) (k' : Z ⟶ C)
    (hi : i' ≫ i = 𝟙 _) (hj : j' ≫ j = 𝟙 _) (hk : k' ≫ k = 𝟙 _)
    {m : A.marked ⊗ B.marked ⟶ C.marked} {n : X.marked ⊗ Y.marked ⟶ Z.marked}
    (e : m ≫ strict k = (strict i ⊗ₘ strict j) ≫ n) :
    n ≫ strict k' = (strict i' ⊗ₘ strict j') ≫ m := by
  rw [← cancel_mono (strict k), assoc, assoc,
    e, ← strict_comp, hk, strict_id, comp_id,
    ← assoc, tensorHom_comp_tensorHom, ← strict_comp, ← strict_comp,
    hi, hj, strict_id, strict_id, id_tensorHom_id, id_comp]

@[reassoc] lemma labeledPair_evaluate :
    (S.isLocal h).labeledPair (binaryStage h l k q) ≫ strict (evaluate S h (a k)) =
      (strict (evaluate S h (a (l 0))) ⊗ₘ strict (evaluate S h (a (l 1)))) ≫
      (S.isLocal h).phasedBinary (emptyInsertions.binaryOp h _ _ _ q.toCylinderPlacement) :=
  reverse_square _ _ _ _ _ _
    (evaluate_sectionAt ..) (evaluate_sectionAt ..) (evaluate_sectionAt ..)
      (phasedBinary_sectionAt S h l k q a)

variable {S}

@[reassoc] lemma binaryPlacement_comp_evaluate (R : S.Reflection) :
    strict ((restrictToAtlas a (cylinderDiagram S h)).map (binaryPlacement_active l k q)) ≫
      strict (evaluate S h (a k)) =
      strict ((restrictToAtlas a (cylinderDiagram S h)).split (tie l)) ≫
      (strict (evaluate S h (a (l 0))) ⊗ₘ strict (evaluate S h (a (l 1)))) ≫
      (R.diskAction.binaryOp (q.two R.diskAction h)).markedMap := by
  erw [← onset_knot, assoc, labeledPair_evaluate, R.diskAction_binary_markedMap]
  rfl

end Holonomy.cylinderDiagram

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Holonomy.cylinderDiagram

open _root_.CategoryTheory Category MonoidalCategory
open OAI.CategoryTheory.DG Skein.EnhancedSewing AnnularWords Skein.SpatialAlgebra
open SurfaceContexts PlacementComparison Excision.Monodromy
open OAI.CategoryTheory.DG.MarkedDG (strict strict_comp strict_tensor)

variable {S : PhasePair} (R : S.Reflection) {h : PhaseMode}
variable {F G : ProductChart}

section

variable {X : SplitDiagram SurfaceContexts DGCat} (m : X ⟶ cylinderDiagram S h) (s : F.Decomposable)

/-- Strict-at-ball comparison. -/
abbrev comparisonAt := strict (m.app (singleContext s) ≫ evaluate S h s)

lemma comparisonAt_ff (w : MarkedDG.QuasiFullyFaithful (strict (m.app (singleContext s)))) :
    MarkedDG.QuasiFullyFaithful (comparisonAt m s) := by
  rw [comparisonAt, strict_comp]
  exact w.comp (MarkedDG.qff_of_iso _)

lemma comparisonAt_natural_of_active {x : SurfaceContexts} {p : x ⟶ singleContext s} (hp : Active p) :
    strict (X.map hp) ≫ comparisonAt m s =
      strict (m.app x) ≫ strict ((cylinderDiagram S h).map hp) ≫ strict (evaluate S h s) := by
  simp only [comparisonAt, ← strict_comp, m.natural_assoc]

lemma comparisonAt_toe (t : G.Decomposable) (f : FiberEmbedding F.surface G.surface) :
    strict (X.map (active_placement s t f)) ≫ comparisonAt m t =
      comparisonAt m s ≫ (R.diskAction.unaryPlacementAction h _ _ (into F G f)).markedMap := by
  rw [comparisonAt_natural_of_active, placement_comp_evaluate h s t f R, comparisonAt, strict_comp, assoc]

lemma comparisonAt_knot {A : Atlas} (a : A.Decomposable)
    (i : Fin 2 → A.Label) (k : A.Label)
    (p : SplitDirectEmbedding (A.productChart (i 0)) (A.productChart (i 1)) (A.productChart k)) :
    strict (X.map ((atlasInclusion a).active (AtlasContexts.binaryPlacement_active i k p))) ≫
      comparisonAt m (a k) =
      strict (X.split ((atlasInclusion a).cuts (AtlasContexts.tie i))) ≫
        (comparisonAt m (a (i 0)) ⊗ₘ comparisonAt m (a (i 1))) ≫
        (R.diskAction.binaryOp (p.two R.diskAction h)).markedMap := by
  erw [comparisonAt_natural_of_active, binaryPlacement_comp_evaluate h i k p a R,
    ← assoc, ← strict_comp, m.split ((atlasInclusion a).cuts (AtlasContexts.tie i)),
    strict_comp, strict_tensor, assoc, ← assoc (_ ⊗ₘ _), tensorHom_comp_tensorHom,
    ← strict_comp, ← strict_comp]
  rfl

abbrev comparisonAtTime (t : unitInterval) :=
    strict (X.map (active_endAt s t)) ≫ comparisonAt m s

abbrev objectValues (a : (X.obj (pathContext s)).Obj) (t : unitInterval) :
    PhasedTangle (nil h F.cylinder) :=
  (comparisonAtTime m s t).obj a

lemma comparisonAtTime_pointEvaluation (t : unitInterval) :
    comparisonAtTime m s t =
      strict (m.app (pathContext s)) ≫ strict (pointEvaluation S h s (P := Topology.Prism.interval)
          t) := by
  rw [comparisonAtTime, comparisonAt_natural_of_active, pointEvaluation, strict_comp]

lemma objectValues_readWire (a : (X.obj (pathContext s)).Obj) :
    objectValues m s a = cylinderDiagram.readWire h s (P := Topology.Prism.interval)
      ((m.app (pathContext s)).obj a) := by
  funext t
  rw [objectValues, comparisonAtTime_pointEvaluation]
  exact pointEvaluation_obj S h s _ _

lemma smoothMotion_labels (a : (X.obj (pathContext s)).Obj) :
    SmoothMotion (objectValues m s a) := by
  rw [objectValues_readWire]
  exact readWire_pp h s (P := Topology.Prism.interval) _

lemma forgetPaths_congr {x y : unitInterval → PhasedTangle (nil h F.cylinder)} {vx : SmoothMotion x}
    {vy : SmoothMotion y}
    (e : x = y) :
    familyTransport (S.isLocal h) ends x vx = familyTransport (S.isLocal h) ends y vy := by
  cases e; rfl

lemma comparisonAtTime_via :
    MarkedDG.Comparison (comparisonAtTime m s 0) (comparisonAtTime m s 1)
      (fun a => familyTransport (S.isLocal h) ends _ (smoothMotion_labels m s a)) := by
  rw [comparisonAtTime_pointEvaluation, comparisonAtTime_pointEvaluation]
  exact ((pointEvaluation_via S h s ends (𝟙 _)).pre _).congr fun a =>
    forgetPaths_congr (F := F) (objectValues_readWire m s a).symm

lemma comparisonAtTime_jetPathMap :
    MarkedDG.Comparison (comparisonAtTime m s 0) (comparisonAtTime m s 1)
      (fun a => ArrowUnit.ofIso (constantPath R h _ (smoothMotion_labels m s a))) :=
  (comparisonAtTime_via ..).congr fun _ => (constantPath_tone ..).symm

end

lemma stroke_of_via {A : MarkedDG}
    (f : unitInterval → (A ⟶ (R.diskAction.emptyBoundaryCategory h F.cylinder).indexed))
    (smoothObjectMotion : ∀ a, SmoothMotion (h := h) (M := F.cylinder) (fun t => (f t).obj a))
    (via : MarkedDG.Comparison (f 0) (f 1) (fun a => familyTransport (S.isLocal h) ends _
          (smoothObjectMotion a)))
    (a b : A.Obj)
    (x : unitInterval → PhasedTangle (nil h F.cylinder)) (v : SmoothMotion x)
    (u : A.dg.cohomHom a b)
    (ha : ∀ t, (f t).obj a = x 0)
    (hb : ∀ t, (f t).obj b = x t)
    (hu : (f 0).monoidMap (ArrowMonoid.tag u) = 1) :
    (f 1).monoidMap (ArrowMonoid.tag u) = ArrowMonoid.tag (constantPath R h x v).val := by
  have e := via.natural (i := a) (j := b) (m := ArrowMonoid.tag u) ⟨u, rfl⟩
  rw [hu, steady_forgetPaths S h ends _ _ (smoothObjectMotion a) _ ha,
    forgetPaths_congr (S := S) (F := F) (vx := smoothObjectMotion b) (vy := v) (funext hb),
    Units.val_one, one_mul, one_mul] at e
  rw [← ArrowUnit.val_ofIso, constantPath_tone]
  exact e

variable (M : Marked h) {b : CylinderOps} (D : AnnularModelAt R.diskAction b models h)
    (m : M.base ⟶ cylinderDiagram S h)

def MarkedOnDisks : Prop :=
  ∀ z : DiskWords h,
    (m.app (diskTuple h z)).obj (M.label z) =
      tupleLabels (fun w : nonemptyWord h => D.words.obj w.val) z

lemma realizes_comparisonAt_imageMark (marks : MarkedOnDisks R M D m) (s : F.Decomposable) (g : PlacedDisks h F) :
    g.Realizes D ((comparisonAt m s).obj (g.imageMark s M)) := by
  change g.Realizes D (extractWire s
    ((M.base.map (g.active s) ≫ m.app (singleContext s)).obj (M.label g.words)))
  rw [m.natural]
  change g.Realizes D (extractWire s (pushLabels (g.place s)
    ((m.app (diskTuple h g.words)).obj (M.label g.words))))
  rw [marks g.words]
  let w := pushLabels_seated (g.place s)
    (tupleLabels (fun w : nonemptyWord h => D.words.obj w.val) g.words) (0 : Fin 1) Topology.Prism.unit.point
    (fun i => (TermContext.slotMap_some_iff (g.place s).fiber i (0 : Fin 1)).mpr trivial)
  exact ⟨fun i => ⟨w.over i, w.phase i⟩, w.covered⟩

def realizes
    (ff : ∀ x, MarkedDG.QuasiFullyFaithful (strict (m.app x)))
    (marks : MarkedOnDisks R M D m) :
    SurfaceRealization M D (constantPath R h) where
  toCylinder s := comparisonAt m s
  ff s := comparisonAt_ff m s (ff _)
  unary s t p := comparisonAt_toe R m s t p.toFiberEmbedding
  binary := comparisonAt_knot R m
  motion {F} s a b x v u := by
    intro atTime
    exact stroke_of_via R (F := F) atTime (smoothMotion_labels m s) (comparisonAtTime_via m s) a b x
      v u
  matches_labels s := realizes_comparisonAt_imageMark R M D m marks s

end Holonomy.cylinderDiagram

end

end OAI.Geometry.ExoticSphere

/-! Specialization to the `DiskComparison` sphere ports. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Holonomy.cylinderDiagram

open _root_.CategoryTheory Category
open OAI.CategoryTheory.DG Skein.EnhancedSewing AnnularWords Skein.SpatialAlgebra
open SurfaceContexts DiskComparison
open OAI.CategoryTheory.DG.MarkedDG (strict strict_comp)

variable {S : PhasePair} (R : S.Reflection) {h : PhaseMode}

lemma comparisonAt_bounds {X : SplitDiagram SurfaceContexts DGCat} (m : X ⟶ cylinderDiagram S h)
    (ff : MarkedDG.QuasiFullyFaithful (strict (m.app diskContext))) :
    DiskCompatibility (R := R.diskAction) (X := X) (Excision.Monodromy.constantPath R h)
      (comparisonAt m disk_decomposable) where
  ff := comparisonAt_ff m disk_decomposable ff
  pair := (comparisonAt_knot R m diskAtlas_decomposable (fun _ => ()) () diskPair).symm
  smoothMotion := smoothMotion_labels m disk_decomposable
  via := comparisonAtTime_jetPathMap R m disk_decomposable
  flip := comparisonAt_toe R m disk_decomposable disk_decomposable diskReflection.reflection

lemma comparisonAt_erase {X Y : SplitDiagram SurfaceContexts DGCat} (f : X ⟶ Y)
    (m : X ⟶ cylinderDiagram S .lifted) (n : Y ⟶ cylinderDiagram S .bare)
    (sq : f ≫ n = m ≫ erasePhase S .lifted) :
    CommutesWithErasure R.forgetfulTransport f (comparisonAt m disk_decomposable)
      (comparisonAt n disk_decomposable) := by
  have e :
      f.app diskContext ≫ n.app diskContext = m.app diskContext ≫
        (erasePhase S .lifted).app diskContext :=
    congrArg (fun g => g.app diskContext) sq
  rw [CommutesWithErasure, R.forgetfulTransport_named, comparisonAt, comparisonAt, ← strict_comp,
      ← strict_comp]
  congr 1
  erw [← assoc, e, assoc, assoc, evaluate_erasePhase]
  rfl

variable (c : WordRealization h models.annulus)

lemma letter_resolves (u : Word h) :
    extractWire disk_decomposable (labelPlacement (fun b : nonemptyWord h => c.obj b.val)
        (wordPlacement u)) =
      c.obj u := by
  by_cases e : u.n = 0
  · rw [diskLabel_n e, wordPlacement_diskLabel]
    have k : tupleLabels (fun b : nonemptyWord h => c.obj b.val) (DiskWords.nil h) =
        emptySection _ h :=
      funext fun i => (i : Fin 0).elim0
    change extractWire disk_decomposable (pushLabels _ (tupleLabels _ (DiskWords.nil h))) = _
    rw [k, pushLabels_emptySection, WordRealization.obj, ite_eq_left (show (Word.nil (h := h)).n =
          0 from rfl)]
    rfl
  · rw [wordPlacement_word u e, labelPlacement_root]
    rfl

lemma inscription_placed (a : Holonomy.PlacedLabels h diskContext) :
    StrandPlacement.Placement (F := fun _ => disk) (G := disk) (DiskComparison.diskEmbedding a)
      (fun i => c.obj (a.s.w i))
      (extractWire disk_decomposable (labelPlacement (fun b : nonemptyWord h => c.obj b.val) a)) :=
  (labelPlacement_seated (fun b : nonemptyWord h => c.obj b.val) a singleSlot
      Topology.Prism.unit.point (mapsTo_uniqueSlot a)).toPlacement

end Holonomy.cylinderDiagram

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Holonomy

open _root_.CategoryTheory
open OAI.CategoryTheory.DG Skein.EnhancedSewing AnnularWords Skein.SpatialAlgebra

variable {S : PhasePair} {R : S.Reflection} (P : DiskModels R)

lemma forgetDiskLabels_named_ff (h : PhaseMode) (x : SurfaceContexts) :
    MarkedDG.QuasiFullyFaithful (MarkedDG.strict ((forgetDiskLabels P h).app x)) :=
  (MarkedDG.qff_strict _).mpr (forgetDiskLabels_ff P h x)

def frontSingletonAtlas (h : PhaseMode) :
    PlacementComparison.SurfaceRealization (markedCylinderDiagram P h) (P.diskModels h)
      (Excision.Monodromy.liftFamily R h) :=
  cylinderDiagram.realizes R (markedCylinderDiagram P h) (P.diskModels h) (forgetDiskLabels P h)
    (forgetDiskLabels_named_ff P h)
    (fun _ => SurfaceContexts.labelPlacement_root (letter P h) _)

lemma frontSingletonAtlas_toCylinder (h : PhaseMode) {F : ProductChart} (s : F.Decomposable) :
    (frontSingletonAtlas P h).toCylinder s = MarkedDG.strict (realizationMap P h s) :=
  rfl

lemma realizationMap_letter (h : PhaseMode) (u : Word h) :
    (realizationMap P h disk_decomposable).obj (DiskComparison.wordPlacement u) =
      (P.diskModels h).words.obj u :=
  cylinderDiagram.letter_resolves (P.diskModels h).words u

lemma spiral_base : DiskComparison.ModelLaws P (DiskComparison.diskComparison P) where
  segal h := y_segal P h
  diskCompatibility h := cylinderDiagram.comparisonAt_bounds R (forgetDiskLabels P h) (forgetDiskLabels_named_ff P h _)
  wordPlacement_obj h u := realizationMap_letter P h u
  realizesPlacement h a := cylinderDiagram.inscription_placed (P.diskModels h).words a
  erase_label _ := rfl
  erase := cylinderDiagram.comparisonAt_erase R (eraseLabels P) _ _ (eraseLabels_forgetDiskLabels P)

end Holonomy

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Holonomy
open Skein.SpatialAlgebra

def comparisonDisplay {S : PhasePair} {R : S.Reflection} (P : DiskModels R) : DiskModelDisplay P :=
  (spiral_base P).matrixComparison (DiskComparison.reflectionCorrection P.reversal.involutive)

end Holonomy

end

end OAI.Geometry.ExoticSphere
