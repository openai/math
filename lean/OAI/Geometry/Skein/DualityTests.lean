import OAI.CategoryTheory.DG.ActionOnCohomology
import OAI.CategoryTheory.DG.DGCat.Rotation
import OAI.CategoryTheory.DG.DGModule.Yoneda
import OAI.CategoryTheory.DG.QuantumShift
import OAI.Geometry.Skein.ComparisonOfMirrors
import OAI.Geometry.Skein.CupDescent.PointedCospans
import OAI.Geometry.Skein.SpatialAlgebra.PhasePair

/-!
Singleton duality tests compare a boundary label with its reverse under evaluation and base change.
-/

namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Limits
open OAI.CategoryTheory.DG OAI.Geometry.Skein.EnhancedSewing OAI.Geometry.Skein.PhasedTangle
  OAI.Geometry.Skein.SpatialAlgebra OAI.Geometry.Skein.Cylinder OAI.Geometry.Skein.CupDescent
open OAI.CategoryTheory.DG.RoofComparison
attribute [local instance] DGCat.relativeDK

open MonoidalCategory

variable {I : Type} {h : PhaseMode} {Y : I → Geometry.Manifold.Collars.OrientedManifold 2}
  {P : Topology.Prism}

abbrev Geometry.Skein.MirrorComparison.Color (h : PhaseMode)
    (Y : I → Geometry.Manifold.Collars.OrientedManifold 2) (P : Topology.Prism) :=
  Generation.Color h Y P

abbrev Geometry.Skein.MirrorComparison.includeFiber :
    Generation.CylinderTerms h Y P ⥤ SpacedBoundaries h Y :=
  Grothendieck.fiberInclusion (preservesOrderedContexts (IndexedBoundary h .spaced Y)).restriction
    (.op P)

lemma Geometry.Skein.MirrorComparison.singletonS :
    PreservesCuts (Geometry.Skein.MirrorComparison.includeFiber (h := h) (Y := Y) (P := P)) :=
  (Grothendieck.strictOnSlots_fiberInclusion _ _).preservesSlots.toPreservesCuts

variable (a : Geometry.Skein.MirrorComparison.Color h Y P)

abbrev Geometry.Skein.MirrorComparison.singleton := Geometry.Skein.DiskDescent.singleton a

def Geometry.Skein.MirrorComparison.singletonTest : PointedCospan (SpacedBoundaries h Y) where
  src := Geometry.Skein.MirrorComparison.includeFiber.obj (Generation.pair Y a.i a.x.rev a.x)
  tgt := Geometry.Skein.MirrorComparison.includeFiber.obj (Generation.unary Y a.i (.unit a.x.tgt))
  base := Geometry.Skein.MirrorComparison.includeFiber.obj (Generation.empty h Y P)
  emptyBase := ⟨Fin.elim0⟩
  arrow := Geometry.Skein.MirrorComparison.includeFiber.map (Generation.stackFamily Y a.i (a := a.x.rev) (b := a.x) rfl)
  active := Geometry.Skein.MirrorComparison.singletonS.active (Generation.active_stackFamily _ _ _)
  pointMap := Geometry.Skein.MirrorComparison.includeFiber.map (Generation.through Y a.i a.x.tgt)

abbrev Geometry.Skein.MirrorComparison.firstProjection :
    (Geometry.Skein.MirrorComparison.singletonTest a).src ⟶
      Geometry.Skein.MirrorComparison.singleton a :=
  Geometry.Skein.MirrorComparison.includeFiber.map (Generation.cut
      (Generation.pair Y a.i a.x.rev a.x) (1 : Fin 2))

abbrev Geometry.Skein.MirrorComparison.secondProjection :
    (Geometry.Skein.MirrorComparison.singletonTest a).src ⟶ (reflectBoundaries h Y .spaced).obj
      (Geometry.Skein.MirrorComparison.singleton a) :=
  Geometry.Skein.MirrorComparison.includeFiber.map (Generation.cut
      (Generation.pair Y a.i a.x.rev a.x) (0 : Fin 2))

lemma Geometry.Skein.MirrorComparison.firstProjection_cuts :
    Cuts (Geometry.Skein.MirrorComparison.firstProjection a)
      (Geometry.Skein.MirrorComparison.secondProjection a) := by
  refine Geometry.Skein.MirrorComparison.singletonS.cuts ⟨Generation.projects_cut _,
      Generation.projects_cut _, ?_⟩
  rw [Generation.live_cut, Generation.live_cut]
  exact show ({0} : Set (Fin 2)) = _ from by ext i; fin_cases i <;> simp

abbrev Geometry.Skein.MirrorComparison.splitDualPair
    (B : Geometry.Skein.MirrorComparison.FramedDiagram h Y) :=
  B.split (Geometry.Skein.MirrorComparison.firstProjection_cuts a)

abbrev Geometry.Skein.MirrorComparison.doubledColor : Geometry.Skein.MirrorComparison.Color h Y P :=
  ⟨a.i, .unit a.x.tgt⟩

abbrev Geometry.Skein.MirrorComparison.weight : ℤ :=
  Geometry.Skein.CupCap.degreeShift (a.x.get P.point)

section Actual

open OAI.CategoryTheory.DG.DGCat OAI.Geometry.Skein.SpatialAlgebra.Index
variable (F : GlobalDiagram h)

def Geometry.Skein.MirrorComparison.singletonHead (c : Geometry.Skein.SpatialAlgebra.Color (allSignatures h) P) :
    (labelledDiagram F).obj (OAI.Geometry.Skein.SpatialAlgebra.singleton c) ⟶ (fiber F c).toCategory :=
  liftToInduced (A := (labelledDiagram F).obj _) ObjectFamily.singleton (𝟙 _) (fun x => x 0)
    (fun _ => funext fun i => by cases (show i = 0 from Subsingleton.elim ..); rfl)

lemma Geometry.Skein.MirrorComparison.singletonHead_enter (c : Geometry.Skein.SpatialAlgebra.Color (allSignatures h) P) :
    Geometry.Skein.MirrorComparison.singletonHead F c ≫ enterFiber F c = 𝟙 _ :=
  liftToInduced_point ..

instance (c : Geometry.Skein.SpatialAlgebra.Color (allSignatures h) P) :
    IsIso (Geometry.Skein.MirrorComparison.singletonHead F c) := by
  have : Geometry.Skein.MirrorComparison.singletonHead F c = inv (enterFiber F c) := by
    rw [← cancel_mono (enterFiber F c), Geometry.Skein.MirrorComparison.singletonHead_enter,
        IsIso.inv_hom_id]
  rw [this]
  infer_instance

def Geometry.Skein.MirrorComparison.evaluateSingleton (p : P) :
    (Geometry.Skein.MirrorComparison.framedDiagram Y F).obj
      (Geometry.Skein.MirrorComparison.singleton a) ⟶ (actual F (a.x.get p).signature).toCategory :=
  Geometry.Skein.MirrorComparison.singletonHead F a.x.color ≫ sample F _ p

lemma Geometry.Skein.MirrorComparison.evaluateSingleton_we (p : P) (s : IsLocal F) :
    WeakEq (Geometry.Skein.MirrorComparison.evaluateSingleton a F p) :=
  WeakEq.comp (WeakEq.iso _) (s.sample ..)

open OAI.Geometry.Skein.CylinderReparam

abbrev Geometry.Skein.MirrorComparison.firstProjectionObject
    (z : ((Geometry.Skein.MirrorComparison.singletonTest a).evalDiagram
        (Geometry.Skein.MirrorComparison.framedDiagram Y F)).src.Obj) (p : P) :
    DecoratedTangle (a.x.get p).signature :=
  (z (1 : Fin 2)).get p

abbrev Geometry.Skein.MirrorComparison.backObject
    (z : ((Geometry.Skein.MirrorComparison.singletonTest a).evalDiagram
        (Geometry.Skein.MirrorComparison.framedDiagram Y F)).src.Obj) (p : P) :
    DecoratedTangle (a.x.get p).rev.signature :=
  (z (0 : Fin 2)).get p

private lemma Geometry.Skein.MirrorComparison.name_through {ι : Type} [Finite ι]
    {X : ι → Geometry.Manifold.Collars.OrientedManifold 2} (b : ∀ i, BoundaryPrism h (X i) P)
    (n : ∀ i, ObjectFamily (b i).color) (p : P) :
    ((Composition.through b a.x.tgt).operation.evaluate n).get p =
      constantDecoration (a.x.get p).tgt := by
  rw [Composition.operation_through]
  rfl

lemma Geometry.Skein.MirrorComparison.evaluateSingleton_seed (p : P) :
    (Geometry.Skein.MirrorComparison.evaluateSingleton (Geometry.Skein.MirrorComparison.doubledColor
          a) F p).obj ((Geometry.Skein.MirrorComparison.singletonTest a).evalDiagram
        (Geometry.Skein.MirrorComparison.framedDiagram Y F)).basepoint =
      constantDecoration (a.x.get p).tgt :=
  Geometry.Skein.MirrorComparison.name_through a (Generation.inputs (Generation.empty h Y P)) _ p

variable [IntervalOperations]

lemma Geometry.Skein.MirrorComparison.name_stack {M : Geometry.Manifold.Collars.OrientedManifold 2}
    (x y : BoundaryPrism h M P) (e : x.tgt = y.src)
    (g : OrderedPair) (n : ∀ i, ObjectFamily (couple x y i).color) (p : P) :
    ((StackFamily.join e g).term.operation.evaluate n).get p =
      concat ((n 0).get p) ((n 1).get p)
        (congrArg (fun u => u.get p) e) g := by
  rw [StackFamily.operation]
  change ((StackFamily.join e g).orderedStack p).op.insert (fun i => (n i).get p) = _
  apply defect_inj
  rw [OrderedStack.defect, finsum_eq_sum_of_fintype, Fin.sum_univ_two, concat_defect]
  rfl

lemma Geometry.Skein.MirrorComparison.evaluateSingleton_stack
    (z : ((Geometry.Skein.MirrorComparison.singletonTest a).evalDiagram
        (Geometry.Skein.MirrorComparison.framedDiagram Y F)).src.Obj) (p : P) :
    (Geometry.Skein.MirrorComparison.evaluateSingleton (Geometry.Skein.MirrorComparison.doubledColor
          a) F p).obj (((Geometry.Skein.MirrorComparison.singletonTest a).evalDiagram
          (Geometry.Skein.MirrorComparison.framedDiagram Y F)).arrow.obj z) =
      concat (Geometry.Skein.MirrorComparison.backObject a F z p)
        (Geometry.Skein.MirrorComparison.firstProjectionObject a F z p) rfl .half :=
  Geometry.Skein.MirrorComparison.name_stack _ _ _ _ _ _

end Actual

variable {F : GlobalDiagram h} {B : Geometry.Skein.MirrorComparison.FramedDiagram h Y}
  (f : B ⟶ Geometry.Skein.MirrorComparison.framedDiagram Y F)
    (d : ((Geometry.Skein.MirrorComparison.singletonTest a).evalDiagram B).src.Obj)

abbrev Geometry.Skein.MirrorComparison.pairImage :=
  (f.app (Geometry.Skein.MirrorComparison.singletonTest a).src).obj d

abbrev Geometry.Skein.MirrorComparison.firstValue (p : P) :=
  Geometry.Skein.MirrorComparison.firstProjectionObject a F
    (Geometry.Skein.MirrorComparison.pairImage a f d) p

abbrev Geometry.Skein.MirrorComparison.secondValue (p : P) :=
  Geometry.Skein.MirrorComparison.backObject a F (Geometry.Skein.MirrorComparison.pairImage a f d) p

/-- When negative is physically reflected to positive. -/
def Geometry.Skein.MirrorComparison.MirrorPair :=
  ∀ p, (Geometry.Skein.MirrorComparison.secondValue a f d p).mirror =
    Geometry.Skein.MirrorComparison.firstValue a f d p

section
open OAI.Geometry.Skein.CylinderReparam OAI.Geometry.Skein.CupCap

abbrev Geometry.Skein.MirrorComparison.evaluatePair (p : P) :=
  f.app (Geometry.Skein.MirrorComparison.singletonTest a).tgt ≫
    Geometry.Skein.MirrorComparison.evaluateSingleton (Geometry.Skein.MirrorComparison.doubledColor
      a) F p

lemma Geometry.Skein.MirrorComparison.evaluatePair_source (p : P) :
    (Geometry.Skein.MirrorComparison.evaluatePair a f p).obj
      ((Geometry.Skein.MirrorComparison.singletonTest a).evalDiagram B).basepoint =
      constantDecoration (a.x.get p).tgt :=
  (congrArg (Geometry.Skein.MirrorComparison.evaluateSingleton
        (Geometry.Skein.MirrorComparison.doubledColor a) F p).obj
      ((Geometry.Skein.MirrorComparison.singletonTest a).map f).preservesPoint).trans
    (Geometry.Skein.MirrorComparison.evaluateSingleton_seed a F p)

variable [IntervalOperations] {r : Mirror F}

lemma Geometry.Skein.MirrorComparison.evaluatePair_stack (p : P) :
    (Geometry.Skein.MirrorComparison.evaluatePair a f p).obj
      (((Geometry.Skein.MirrorComparison.singletonTest a).evalDiagram B).arrow.obj d) =
      Geometry.Skein.CylinderReparam.concat (Geometry.Skein.MirrorComparison.secondValue a f d p)
        (Geometry.Skein.MirrorComparison.firstValue a f d p) rfl .half :=
  (congrArg (Geometry.Skein.MirrorComparison.evaluateSingleton
        (Geometry.Skein.MirrorComparison.doubledColor a) F p).obj
    (DGCat.obj_congr ((Geometry.Skein.MirrorComparison.singletonTest a).map f).comm d)).trans (Geometry.Skein.MirrorComparison.evaluateSingleton_stack ..)

lemma Geometry.Skein.MirrorComparison.MirrorPair.evaluatePair_target {a}
    {f : B ⟶ Geometry.Skein.MirrorComparison.framedDiagram Y F} {d}
    (k : Geometry.Skein.MirrorComparison.MirrorPair a f d) (p : P) :
    (Geometry.Skein.MirrorComparison.evaluatePair a f p).obj
      (((Geometry.Skein.MirrorComparison.singletonTest a).evalDiagram B).arrow.obj d) =
      cupTarget (Geometry.Skein.MirrorComparison.secondValue a f d p) .half := by
  rw [Geometry.Skein.MirrorComparison.evaluatePair_stack, ← k p]

def Geometry.Skein.MirrorComparison.RepresentsCup (c : CupSystem r)
    (w : ((Geometry.Skein.MirrorComparison.singletonTest a).evalDiagram B).PointedHom d) :
    Prop :=
  HEq (GrassmannH.via (Geometry.Skein.MirrorComparison.evaluatePair a f P.point) w)
    (GrassmannH.pure (c.cup (Geometry.Skein.MirrorComparison.secondValue a f d P.point) .half))

omit [IntervalOperations] in
private lemma Geometry.Skein.MirrorComparison.bring_back {A D : DGCat} {u : A ⟶ D}
    (ff : DGCat.QuasiFullyFaithful u)
    {x y : A.Obj} {x' y' : D.Obj} (i : u.obj x = x') (j : u.obj y = y')
    (d : GrassmannHomH D x' y') :
    ∃! w : GrassmannHomH A x y, HEq (GrassmannH.via u w) d := by
  subst x' y'
  have b : Function.Bijective (GrassmannH.via u (a := x) (b := y)) :=
    (GrassmannH.arrow_bij _).mpr (ff x y)
  obtain ⟨w, q⟩ := b.surjective d
  exact ⟨w, heq_of_eq q, fun w' q' => b.injective ((eq_of_heq q').trans q.symm)⟩

lemma Geometry.Skein.MirrorComparison.unique_representsCup (c : CupSystem r) (s : IsLocal F)
    (w : WeakEq f) (k : Geometry.Skein.MirrorComparison.MirrorPair a f d) :
    ∃! m, Geometry.Skein.MirrorComparison.RepresentsCup a f d c m := by
  have we : WeakEq (Geometry.Skein.MirrorComparison.evaluatePair a f P.point) :=
    WeakEq.comp (w _) (Geometry.Skein.MirrorComparison.evaluateSingleton_we _ _ _ s)
  exact Geometry.Skein.MirrorComparison.bring_back we.1
    (Geometry.Skein.MirrorComparison.evaluatePair_source ..) (k.evaluatePair_target _) _

end

abbrev CategoryTheory.DG.PointedTarget.shiftedRepresentable (u : PointedTarget) (w : ℤ) :=
  (DGModule.restrict u.arrow (DGModule.corep u.basepoint)).shiftQ w

/-- Tilt on this test module. -/
abbrev CategoryTheory.DG.PointedTarget.shiftClass
    (u : PointedTarget) (w : ℤ) {x : u.src.Obj}
    (m : u.PointedHom x) : GrassmannH ((u.shiftedRepresentable w).C x) :=
  GrassmannH.shift w m

namespace Geometry.Skein.MirrorComparison.CommonTarget

variable {W : FramedDiagram h Y} {t : ComparisonSpan W} (k : CommonTarget t)

abbrev comparisonPair :=
  splitDualPair a t.B ≫
    (k.right.app (MirrorComparison.singleton a) ⊗ₘ DGCat.rotate
        (k.left.app (MirrorComparison.singleton a)))

abbrev restrictedDiagonal :=
  DGModule.restrict (k.comparisonPair a) (TotalKernel.diagonal _)

end Geometry.Skein.MirrorComparison.CommonTarget

namespace Geometry.Skein.MirrorComparison.CompatibleComparison

variable {W : FramedDiagram h Y} {t : ComparisonSpan W} {g : W ≅ reverseFramed.obj W}
    (b : CompatibleComparison t g) (d : ((singletonTest a).evalDiagram t.B).src.Obj)

abbrev RelatedIso :=
  { j : CategoryTheory.BigradedDG.Morita.CohomologyIso
      (((below.obj b.T).obj (MirrorComparison.singleton a)).marked.dg)
      ((b.left.app (MirrorComparison.singleton a)).obj ((splitDualPair a t.B).obj d).2)
      ((b.right.app (MirrorComparison.singleton a)).obj ((splitDualPair a t.B).obj d).1)
    // b.link.relation (x := MirrorComparison.singleton a) ((splitDualPair a t.B).obj d).2
      ((splitDualPair a t.B).obj d).1
      (ArrowUnit.ofIso j) }

/-- Some such `CategoryTheory.BigradedDG.Morita.CohomologyIso` hits exactly the indicated point. -/
def RepresentsRelatedIso (s : GrassmannH ((b.restrictedDiagonal a).C d)) : Prop :=
  ∃ j : b.RelatedIso a d, HEq s (GrassmannH.pure j.val.val)

end Geometry.Skein.MirrorComparison.CompatibleComparison

namespace Geometry.Skein.MirrorComparison.CompatibleComparison
open CylinderReparam CupCap

variable [IntervalOperations] {r : Mirror F}
    {t : ComparisonSpan (framedDiagram Y F)} (b : CompatibleComparison t (mirrorIso Y r))

def PreservesCupClasses (c : CupSystem r) : Prop :=
  ∀ a : MirrorComparison.Color h Y Topology.Prism.unit,
    ∃ f : DerivedHom (((singletonTest a).evalDiagram t.B).shiftedRepresentable (weight a))
      (b.restrictedDiagonal a),
      IsIso f ∧ ∀ d m, MirrorPair a t.main d → RepresentsCup a t.main d c m →
      b.RepresentsRelatedIso a d (DerivedHom.mapModuleH f (PointedTarget.shiftClass _ _ m))

end Geometry.Skein.MirrorComparison.CompatibleComparison

end

end OAI

namespace OAI.Geometry.Skein.MirrorComparison

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory OAI.CategoryTheory.DG
open EnhancedSewing PhasedTangle SpatialAlgebra Cylinder CupCap OAI.CategoryTheory.DG.DGCat
attribute [local instance] DGCat.relativeDK

open CylinderMovie

variable {h : PhaseMode} {Z : Manifold.Collars.OrientedManifold 2} {P : Topology.Prism}
  {F : GlobalDiagram h}

@[reassoc] lemma reflect_sq (r : Mirror F) (e : Cylinder.Boundary h Z) :
    CupSystem.reflectFun r e ≫ opp.map (CupSystem.reflectFun r e.rev) =
      opInvolution.step (actual F e.signature).toCategory := by
  have hrev : push F e.rev.unflip ≫ r.unflip e.signature = CupSystem.reflectFun r e.rev :=
    r.unflip_push (c := e.signature) _
  have hback : push F e.flip ≫ push F e.rev.unflip = 𝟙 _ := by
    rw [← push_nest, ← push_self]
    exact congrArg (push F) (congrArg
      (fun f => f.op Topology.Prism.unit.point) ((BoundaryPrism.stationary Topology.Prism.unit e).flip_unflip))
  rw [← hrev]
  unfold CupSystem.reflectFun
  rw [assoc, ← opp.map_comp, ← assoc (push F e.flip), hback,
    id_comp, r.flip_unflip]

variable {I : Type} {Y : I → Manifold.Collars.OrientedManifold 2} (a : MirrorComparison.Color h Y P)

abbrev reversedColor : MirrorComparison.Color h Y P := ⟨a.i, a.x.rev⟩

lemma swap_singleton (c : SpatialAlgebra.Color (allSignatures h) P) :
    (IndexedBoundary.swap (SpatialAlgebra.singleton c)).hom = 𝟙 _ := by
  refine Index.ext rfl (fun i => ?_)
  cases (show i = (0 : Fin 1) from Subsingleton.elim ..); rfl

lemma turnabout_singleton :
    (IndexedBoundary.directReversal h Y).hom.app (MirrorComparison.singleton a) =
      a.x.flip.toArrow := by
  erw [IndexedBoundary.directReversal_app, swap_singleton a.x.rev.color, comp_id]; rfl

private lemma map_eq {x y : Index (allSignatures h)} {f g : x ⟶ y}
    (hf : Active f) (hg : Active g) (e : f = g) :
    (labelledDiagram F).map hf = (labelledDiagram F).map hg := by cases e; rfl

lemma mirrorIso_singleton (r : Mirror F) :
    (mirrorIso Y r).hom.app (MirrorComparison.singleton a) =
      r.image.component (SpatialAlgebra.singleton a.x.color) ≫
        opp.map ((labelledDiagram F).map a.x.flip.active_toArrow) :=
  congrArg (r.image.component (SpatialAlgebra.singleton a.x.color) ≫ opp.map ·)
    (map_eq _ _ (turnabout_singleton a))

@[reassoc] lemma enterFiber_singletonHead (F : GlobalDiagram h) (c : SpatialAlgebra.Color (allSignatures h) P) :
    enterFiber F c ≫ singletonHead F c = 𝟙 _ := by
  rw [← cancel_mono (enterFiber F c), assoc, singletonHead_enter, comp_id, id_comp]

def evaluateHead (F : GlobalDiagram h) (c : SpatialAlgebra.Color (allSignatures h) P) (p : P) :=
  singletonHead F c ≫ sample F c p

@[reassoc] lemma enter_evaluateHead (F : GlobalDiagram h)
    (c : SpatialAlgebra.Color (allSignatures h) P) (p : P) :
    enterFiber F c ≫ evaluateHead F c p = sample F c p :=
  enterFiber_singletonHead_assoc _ _ _

lemma evaluateHead_ray (r : Mirror F) (c : SpatialAlgebra.Color (allSignatures h) P) (p : P) :
    r.image.component (SpatialAlgebra.singleton c) ≫ opp.map (evaluateHead F c.minus p) =
      evaluateHead F c p ≫ r.flip (c.signature p) := by
  erw [← cancel_epi (enterFiber F c), ← r.fiber_enter_assoc, ← opp.map_comp, enter_evaluateHead,
    enter_evaluateHead_assoc, r.flip_sample]

lemma evaluateHead_compatibleComparison {c d : SpatialAlgebra.Color (allSignatures h) P}
    (f : SpatialAlgebra.Unary c d) (p : P) :
    (labelledDiagram F).map f.active_toArrow ≫ evaluateHead F d p =
      evaluateHead F c p ≫ push F (f.op p) := by
  erw [← cancel_epi (enterFiber F c), ← fiberUnary_enter_assoc, enter_evaluateHead,
      enter_evaluateHead_assoc,
    sample_push]

@[reassoc] lemma mirrorIso_evaluateSingleton (r : Mirror F) (p : P) :
    (mirrorIso Y r).hom.app (MirrorComparison.singleton a) ≫
      opp.map (evaluateSingleton (reversedColor a) F p) =
      evaluateSingleton a F p ≫ CupSystem.reflectFun r (a.x.get p) := by
  erw [mirrorIso_singleton, assoc, ← opp.map_comp, evaluateHead_compatibleComparison, opp.map_comp,
      ← assoc, evaluateHead_ray]
  exact assoc ..

private lemma rot {X U A B : DGCat} (f : X ⟶ opp.obj U) (g : opp.obj U ⟶ X)
    (x : X ⟶ A) (y : U ⟶ B) (m : A ⟶ opp.obj B) (n : B ⟶ opp.obj A)
    (l : g ≫ f = 𝟙 _) (s : f ≫ opp.map y = x ≫ m)
    (e : m ≫ opp.map n = opInvolution.step _) (e' : n ≫ opp.map m = opInvolution.step _) :
    rotate g ≫ opp.map x = y ≫ n := by
  unfold rotate
  rw [← cancel_mono (opp.map (opInvolution.step A)),
      ← e, opp.map_comp m, ← assoc, ← assoc (y ≫ n)]
  apply congrArg (· ≫ opp.map (opp.map n))
  rw [assoc, ← opp.map_comp, ← s, assoc, ← opp.map_comp,
    ← assoc g, l, id_comp, assoc, e']
  exact (opInvolution.natural _).symm

@[reassoc] lemma evaluationSquare (r : Mirror F) (p : P) :
    rotate ((mirrorIso Y r).inv.app (MirrorComparison.singleton a)) ≫
      opp.map (evaluateSingleton a F p) =
      evaluateSingleton (reversedColor a) F p ≫ CupSystem.reflectFun r (a.x.get p).rev :=
  rot _ _ _ _ _ _
    (congrArg (fun k => k.app (MirrorComparison.singleton a)) (mirrorIso Y r).inv_hom_id)
    (mirrorIso_evaluateSingleton a r p) (reflect_sq r _) (reflect_sq r _)

end

end OAI.Geometry.Skein.MirrorComparison

/-! ## Transporting singleton tests -/

namespace OAI.Geometry.Skein.MirrorComparison

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category
open OAI.CategoryTheory.DG EnhancedSewing PhasedTangle SpatialAlgebra Cylinder CupDescent
open OAI.CategoryTheory.DG.RoofComparison

structure DualityTest {J : Type*} [Category* J] [HasProjections J]
    (R : J ⥤ J) extends CategoryTheory.DG.PointedCospan J where
  positiveMap : J
  plus : src ⟶ positiveMap
  minus : src ⟶ R.obj positiveMap
  cuts : Cuts plus minus

variable {I : Type} {h : PhaseMode} {Y : I → Manifold.Collars.OrientedManifold 2}
  {P : Topology.Prism}

abbrev SingletonTest (h : PhaseMode) (Y : I → Manifold.Collars.OrientedManifold 2) :=
  DualityTest (reflectBoundaries h Y .spaced)

abbrev UnframedTest (h : PhaseMode) (Y : I → Manifold.Collars.OrientedManifold 2) :=
  DualityTest (reflectBoundaries h Y .unspaced)

abbrev SingletonTest.forgetFraming (p : SingletonTest h Y) : UnframedTest h Y :=
  { p.toPointedCospan.into (eraseSpacingS h Y) with
    positiveMap := (eraseSpacing h Y).obj p.positiveMap
    plus := (eraseSpacing h Y).map p.plus
    minus := (eraseSpacing h Y).map p.minus
    cuts := (eraseSpacingS h Y).cuts p.cuts }

abbrev colorRev (a : MirrorComparison.Color h Y P) : MirrorComparison.Color h Y P := ⟨a.i, a.x.rev⟩

abbrev contextOfColors {n} (c : Fin n → MirrorComparison.Color h Y P) :=
  includeFiber.obj (Generation.line c)

/-- A concrete shape over a prism. -/
structure DualityData (a : MirrorComparison.Color h Y P) where
  two : Fin 2 → MirrorComparison.Color h Y P
  zero : Fin 0 → MirrorComparison.Color h Y P
  back : two 0 = colorRev a
  front : two 1 = a
  stack : contextOfColors two ⟶ MirrorComparison.singleton (doubledColor a)
  active : Active stack
  seed : contextOfColors zero ⟶ MirrorComparison.singleton (doubledColor a)
  positiveMap : SpacedBoundaries h Y
  plus : contextOfColors two ⟶ positiveMap
  minus : contextOfColors two ⟶ (reflectBoundaries h Y .spaced).obj positiveMap
  cuts : Cuts plus minus
  live_plus : live plus = {(1 : Fin 2)}

def canon (a : MirrorComparison.Color h Y P) : DualityData a where
  two j := ⟨a.i, couple a.x.rev a.x j⟩
  zero := Fin.elim0
  back := rfl
  front := rfl
  stack := (singletonTest a).arrow
  active := (singletonTest a).active
  seed := (singletonTest a).pointMap
  positiveMap := MirrorComparison.singleton a
  plus := firstProjection a
  minus := secondProjection a
  cuts := firstProjection_cuts a
  live_plus := Generation.live_cut _

namespace DualityData

variable {a : MirrorComparison.Color h Y P}

abbrev singletonTest (p : DualityData a) : SingletonTest h Y where
  src := contextOfColors p.two
  tgt := MirrorComparison.singleton (doubledColor a)
  base := contextOfColors p.zero
  emptyBase := ⟨Fin.elim0⟩
  arrow := p.stack
  active := p.active
  pointMap := p.seed
  positiveMap := p.positiveMap
  plus := p.plus
  minus := p.minus
  cuts := p.cuts

abbrev representableTest (p : DualityData a) (B : FramedDiagram h Y) : PointedTarget :=
  p.singletonTest.evalDiagram B

lemma two_eq (p q : DualityData a) : p.two = q.two := by
  funext i
  fin_cases i
  · exact p.back.trans q.back.symm
  · exact p.front.trans q.front.symm

lemma ext {p q : DualityData a}
    (h : HEq p.stack q.stack) (k : HEq p.seed q.seed) : p = q := by
  have e := p.two_eq q
  have e' : p.zero = q.zero := funext fun i => i.elim0
  rcases p with ⟨_, _, _, _, _, _, _, x, _, _, c, l⟩
  rcases q with ⟨_, _, _, _, _, _, _, x', _, _, c', l'⟩
  dsimp at h k e e'
  subst_vars
  obtain ⟨pos, pr⟩ := HasProjections.proj_unique c.fst c'.fst (l.trans l'.symm)
  subst x'
  obtain ⟨_, pr'⟩ := HasProjections.proj_unique c.snd c'.snd (by rw [c.compl, c'.compl, l, l'])
  simp only [eqToHom_refl, comp_id] at pr pr'
  subst_vars
  rfl

abbrev term {n} {c : Fin n → MirrorComparison.Color h Y P} {b : MirrorComparison.Color h Y P}
    (f : contextOfColors c ⟶ MirrorComparison.singleton b) :=
  IndexedBoundary.read (f.fiber.hom.term (0 : Fin 1))

lemma arrow_heq {n} {c d : Fin n → MirrorComparison.Color h Y P} {b : MirrorComparison.Color h Y P}
    {f : contextOfColors c ⟶ MirrorComparison.singleton b} {g : contextOfColors d ⟶
        MirrorComparison.singleton b}
    (color : c = d) (e : f.base = g.base)
    (t : HEq (term f).tiles (term g).tiles)
    (s : (term f).phaseLog = (term g).phaseLog) :
    HEq f g := by
  subst d
  rcases f with ⟨_, f⟩
  rcases g with ⟨_, g⟩
  cases e
  have : f = g := Generation.unary_ext (OAI.Geometry.Skein.Cylinder.Composition.ext (eq_of_heq t) s)
  subst g; rfl

private lemma nil {c : Fin 0 → MirrorComparison.Color h Y P} {b : MirrorComparison.Color h Y P}
    (f : contextOfColors c ⟶ MirrorComparison.singleton b) : (term f).tiles = [] := by
  cases (term f).tiles with
  | nil => rfl
  | cons a _ => exact Fin.elim0 a.1

lemma empty_heq {c d : Fin 0 → MirrorComparison.Color h Y P} {b : MirrorComparison.Color h Y P}
    {f : contextOfColors c ⟶ MirrorComparison.singleton b} {g : contextOfColors d ⟶
        MirrorComparison.singleton b}
    (e : f.base = g.base) (s : (term f).phaseLog = (term g).phaseLog) :
    HEq f g := by
  have color : c = d := funext fun i => i.elim0
  subst d
  apply arrow_heq rfl e _ s
  rw [DualityData.nil, DualityData.nil]

lemma canon_eq (p : DualityData a)
    (tile : HEq (term p.stack).tiles (term (canon a).stack).tiles)
    (stack : p.stack.base = 𝟙 _) (seed : p.seed.base = 𝟙 _)
    (top : (term p.stack).phaseLog = 0)
    (bottom : (term p.seed).phaseLog = 0) :
    p = canon a :=
  ext (arrow_heq (p.two_eq _) stack tile top) (empty_heq seed bottom)

variable (p : DualityData a) {F : GlobalDiagram h} {B : FramedDiagram h Y}
  (f : B ⟶ framedDiagram Y F)

def castObject {b c : MirrorComparison.Color h Y P} (e : b = c) (r : P)
    (x : DecoratedTangle (b.x.get r).signature) : DecoratedTangle (c.x.get r).signature :=
  e ▸ x

abbrev actualBack (d : (p.representableTest B).src.Obj) (r : P) :
    DecoratedTangle (a.x.get r).rev.signature :=
  castObject p.back r ((((p.singletonTest.map f).src.obj d) (0 : Fin 2)).get r)

abbrev actualFront (d : (p.representableTest B).src.Obj) (r : P) :
    DecoratedTangle (a.x.get r).signature :=
  castObject p.front r ((((p.singletonTest.map f).src.obj d) (1 : Fin 2)).get r)

def MirrorPair (d : (p.representableTest B).src.Obj) : Prop :=
  ∀ r, (p.actualBack f d r).mirror = p.actualFront f d r

open CylinderReparam CupCap

variable [IntervalOperations] {r : Mirror F}

def RepresentsCup (d : (p.representableTest B).src.Obj) (c : CupSystem r)
    (m : (p.representableTest B).PointedHom d) : Prop :=
  HEq (GrassmannH.via (evaluatePair a f P.point) m)
    (GrassmannH.pure (c.cup (p.actualBack f d P.point) .half))

end DualityData

namespace ReversalTest

variable (Y) (i : I) (s : PathColor.SingleEdge (SurfacePoints h (Y i)))

abbrev dualityDiagram : CategoryTheory.DG.PointedCospan (SpacedBoundaries h Y) :=
  (PointedCospan.cospan Y i s).into (realizeSpacedS h Y)

abbrev loopContext := (realizeSpaced h Y).obj (PointedCospan.positiveObj Y i s)

abbrev color : MirrorComparison.Color h Y Topology.Prism.unit :=
  (loopContext Y i s).fiber.obj.color (0 : Fin 1)

private lemma live_fork :
    live ((realizeSpaced h Y).map (PointedCospan.forkL Y i s)) = {(1 : Fin 2)} := by
  have ft : StrictOnSlots (realizeSpaced h Y) :=
    (LabeledBoundary.realizeHeightsParameterHeight h Y).orderedStrictOnSlots _
  have e : live ((realizeSpaced h Y).map (PointedCospan.forkL Y i s)) =
      live (PointedCospan.forkL Y i s) :=
    Set.ext (ft.live_eq _)
  rw [e]
  change live (PointedCospan.west Y i s).hom = _
  dsimp only [PointedCospan.west]
  rw [TermContext.select_live]
  change Set.range (fun _ : Fin 1 => (1 : Fin 2)) = _
  simp

def dualityData : DualityData (color Y i s) where
  two := (dualityDiagram Y i s).src.fiber.obj.color
  zero := (dualityDiagram Y i s).base.fiber.obj.color
  back := rfl
  front := rfl
  stack := (dualityDiagram Y i s).arrow
  active := (dualityDiagram Y i s).active
  seed := (dualityDiagram Y i s).pointMap
  positiveMap := loopContext Y i s
  plus := (realizeSpaced h Y).map (PointedCospan.forkL Y i s)
  minus := (realizeSpaced h Y).map (PointedCospan.forkR Y i s)
  cuts := (realizeSpacedS h Y).cuts (PointedCospan.cuts Y i s)
  live_plus := live_fork Y i s

lemma dualityData_eq : dualityData Y i s = canon (color Y i s) :=
  (dualityData Y i s).canon_eq (HEq.refl _) rfl rfl rfl rfl

end ReversalTest

end

end OAI.Geometry.Skein.MirrorComparison

namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace CategoryTheory.DG.PointedTarget.Map
open _root_.CategoryTheory

private theorem via_on {A B C : DG.DGCat} (f : A ⟶ B) (g : B ⟶ C)
    {a b} {x y} (l : f.obj a = x) (r : f.obj b = y) (u : GrassmannHomH A a b) :
    HEq (GrassmannH.via (f ≫ g) u) (GrassmannH.via g (GrassmannH.arrow (DGCat.on f l r) u)) := by
  cases l; cases r; exact heq_of_eq (GrassmannH.via_comp ..)

theorem via_send {X Y : PointedTarget} (f : Map X Y) {a b} (e : f.src.obj a = b)
    (m : X.PointedHom a) {C : DG.DGCat} (g : Y.tgt ⟶ C) :
    HEq (GrassmannH.via (f.tgt ≫ g) m) (GrassmannH.via g (f.send e m)) :=
  via_on f.tgt g f.preservesPoint (f.dst e) m

end CategoryTheory.DG.PointedTarget.Map

namespace Geometry.Skein.MirrorComparison.DualityData
open _root_.CategoryTheory OAI.CategoryTheory.DG EnhancedSewing PhasedTangle SpatialAlgebra

variable {I : Type} {h : PhaseMode} {Y : I → Manifold.Collars.OrientedManifold 2}
  {P : Topology.Prism}
    {a : MirrorComparison.Color h Y P} {F : GlobalDiagram h}
    (p : DualityData a) {B : FramedDiagram h Y} (f : B ⟶ framedDiagram Y F)
    {d : (p.representableTest B).src.Obj} {z : (p.representableTest (framedDiagram Y F)).src.Obj}

theorem mirrorPair_of_image (e : (p.singletonTest.map f).src.obj d = z)
    (k : p.MirrorPair (𝟙 _) z) :
    p.MirrorPair f d := by
  subst z; exact k

theorem representsCup_of_image [CylinderReparam.IntervalOperations] {r : Mirror F} {c : CupCap.CupSystem r}
    (e : (p.singletonTest.map f).src.obj d = z) {m n}
    (s : (p.singletonTest.map f).send e m = n)
    (l : p.RepresentsCup (𝟙 _) z c n) :
    p.RepresentsCup f d c m := by
  subst z; subst n
  exact ((p.singletonTest.map f).via_send rfl m (evaluateSingleton (doubledColor a) F
        P.point)).trans l

end Geometry.Skein.MirrorComparison.DualityData

end

end OAI
