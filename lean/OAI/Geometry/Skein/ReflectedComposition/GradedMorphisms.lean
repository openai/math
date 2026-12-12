import OAI.Geometry.Skein.ReflectedComposition.Transport

/-!
Graded arrows transport along deformations of reflected diagrams. Lifting an arrow and then
forgetting the heights preserves the represented cup.
-/

namespace OAI.Geometry.Skein.ReflectedComposition

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category OAI.CategoryTheory.DG EnhancedSewing PhasedTangle Cylinder
  CupDescent

variable {I : Type} {h : PhaseMode} {Y : I → Manifold.Collars.OrientedManifold 2}
  {P R : Topology.Prism}
open MirrorComparison SpatialAlgebra CupCap CylinderReparam
open scoped OAI.CategoryTheory.DG.GrassmannH
attribute [local instance] DGCat.relativeDK
local notation "LaneColor" => MirrorComparison.Color

structure GradedArrow (A : DGCat) where
  src : A.Obj
  tgt : A.Obj
  val : GrassmannHomH A src tgt

variable {A B C : DGCat}

abbrev gradedArrow {x y : A.Obj} (s : GrassmannHomH A x y) : GradedArrow A := ⟨x, y, s⟩

namespace GradedArrow

lemma ext {s t : GradedArrow A} (l : s.src = t.src) (r : s.tgt = t.tgt) (h : HEq s.val t.val) :
    s = t := by cases s; cases t; cases l; cases r; cases h; rfl

lemma heq {s t : GradedArrow A} (e : s = t) : HEq s.val t.val := by cases e; rfl

lemma gradedArrow_inj {x y : A.Obj} {s t : GrassmannHomH A x y}
    (e : gradedArrow s = gradedArrow t) :
    s = t := eq_of_heq (heq e)

abbrev one (A : DGCat) (x : A.Obj) := gradedArrow (GrassmannH.ident A x)

def send (f : A ⟶ B) (s : GradedArrow A) := gradedArrow (GrassmannH.via f s.val)

lemma send_id (s : GradedArrow A) : send (𝟙 A) s = s :=
  ext rfl rfl (heq_of_eq (GrassmannH.via_id s.val))

lemma send_comp (f : A ⟶ B) (g : B ⟶ C) (s : GradedArrow A) :
    send (f ≫ g) s = send g (send f s) :=
  ext rfl rfl (heq_of_eq (GrassmannH.via_comp f g s.val))

lemma send_one (f : A ⟶ B) (x) : send f (GradedArrow.one A x) = GradedArrow.one B (f.obj x) :=
  ext rfl rfl (heq_of_eq (GrassmannH.via_ident f x))

lemma send_ext {f : A ⟶ B} (hf : DGCat.QuasiFullyFaithful f) {s t : GradedArrow A}
    (l : s.src = t.src) (r : s.tgt = t.tgt) (h : send f s = send f t) :
    s = t := by
  cases s; cases t; cases l; cases r
  exact congrArg gradedArrow (((GrassmannH.arrow_bij _).mpr (hf _ _)).injective (gradedArrow_inj h))

lemma send_surj {f : A ⟶ B} (hf : DGCat.QuasiFullyFaithful f)
    (s : GradedArrow B) {a b} (l : f.obj a = s.src) (r : f.obj b = s.tgt) :
    ∃ t : GrassmannHomH A a b, send f (gradedArrow t) = s := by
  obtain ⟨_, _, s⟩ := s; cases l; cases r
  obtain ⟨t, h⟩ := ((GrassmannH.arrow_bij _).mpr (hf a b)).surjective s
  exact ⟨t, congrArg gradedArrow h⟩

lemma on {a b : A.Obj} {x y : B.Obj} (f : A ⟶ B)
    (l : f.obj a = x) (r : f.obj b = y) (s : GrassmannHomH A a b) :
    gradedArrow (GrassmannH.arrow (DGCat.on f l r) s) = send f (gradedArrow s) := by subst x y; rfl

lemma pointedHom {X Y : PointedTarget} (f : PointedTarget.Map X Y) {a b} (e : f.src.obj a = b)
    (s : X.PointedHom a) :
    gradedArrow (f.send e s) = send f.tgt (gradedArrow s) :=
  GradedArrow.on ..

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

abbrev ofH {ι : Type} {A : Morita.IndexedCategory ι} {x y : ι} (s : A.cohomHom x y) :
    GradedArrow A.toCategory :=
  gradedArrow (GrassmannH.pure s)

lemma send_ofH {ι κ : Type} {A : Morita.IndexedCategory ι} {B : Morita.IndexedCategory κ} {x y : ι}
    (f : A.toCategory ⟶ B.toCategory) (s : A.cohomHom x y) :
    send f (ofH s) = ofH (mapH (f.map x y) s) :=
  ext rfl rfl (heq_of_eq (GrassmannH.map_pure _ _))

lemma castEndpoints {F : GlobalDiagram h} {M : Manifold.Collars.CollaredPiece 2}
    {b : Background h M}
    {x y x' y' : DecoratedTangle b} (u : x = x') (v : y = y') (s : CupSystem.Hom F x y) :
    ofH (CupSystem.castEndpoints u v s) = ofH s := by subst x' y'; rfl

end GradedArrow

lemma gradedArrow_heq {x y x' y' : A.Obj} (s : GrassmannHomH A x y) (t : GrassmannHomH A x' y')
    (e : gradedArrow s = gradedArrow t) : HEq s t :=
  GradedArrow.heq e

section

variable {F : GlobalDiagram h} {r : Mirror F}

lemma evaluate_we (s : IsLocal F) (t : ComparisonSpan (framedDiagram Y F)) (a : LaneColor h Y P)
    (p : P) :
    WeakEq (evaluatePair a t.main p) :=
  WeakEq.comp (t.main_we _) (evaluateSingleton_we _ _ _ s)

variable [IntervalOperations]

lemma orderedHeights_stack (g : OrderedHeights P) (a : LaneColor h Y P)
    (n : ∀ i, ObjectFamily (couple a.x.rev a.x i).color) (p : P) :
    (((g.stack a).term.operation.evaluate n).get p) =
      CylinderReparam.concat ((n 0).get p) ((n 1).get p) rfl (g.atPt p) := by
  rw [StackFamily.operation]
  change ((g.stack a).orderedStack p).op.insert (fun i => (n i).get p) = _
  apply defect_inj
  rw [OrderedStack.defect, finsum_eq_sum_of_fintype, Fin.sum_univ_two, concat_defect]
  rfl

lemma orderedHeights_evaluation (g : OrderedHeights P) (a : LaneColor h Y P)
    (z : ((singletonTest a).evalDiagram (framedDiagram Y F)).src.Obj) (p : P) :
    (evaluateSingleton (doubledColor a) F p).obj
      (((g.cospan a).evalDiagram (framedDiagram Y F)).arrow.obj z) =
      CylinderReparam.concat (backObject a F z p) (firstProjectionObject a F z p) rfl (g.atPt p) :=
  orderedHeights_stack g a _ p

variable (t : ComparisonSpan (framedDiagram Y F)) (e : CupSystem r) (g : OrderedHeights P)
    (a : LaneColor h Y P) (d : ((singletonTest a).evalDiagram t.B).src.Obj)

lemma orderedHeights_target (k : MirrorPair a t.main d) (p : P) :
    (evaluatePair a t.main p).obj (((g.cospan a).evalDiagram t.B).arrow.obj d) =
      cupTarget (secondValue a t.main d p) (g.atPt p) := by
  unfold cupTarget
  rw [k p]
  exact (congrArg (evaluateSingleton (doubledColor a) F p).obj
    (DGCat.obj_congr ((g.cospan a).map t.main).comm d)).trans (orderedHeights_evaluation g a _ p)

def RepresentsCup (m : ((g.cospan a).evalDiagram t.B).PointedHom d) : Prop :=
  ∀ p : P, GradedArrow.send (evaluatePair a t.main p) (gradedArrow m) =
    GradedArrow.ofH (e.cup (secondValue a t.main d p) (g.atPt p))

lemma representsCup_exists (k : MirrorPair a t.main d) :
    ∃ m, ReflectedComposition.RepresentsCup t e g a d m := by

  let f :=
    t.main.app (MirrorComparison.singleton (doubledColor a)) ≫ singletonHead F
      (doubledColor a).x.color
  let X := (g.cospan a).evalDiagram t.B
  have we : WeakEq f := WeakEq.comp (t.main_we _) (WeakEq.iso _)
  obtain ⟨w, hw⟩ := e.transport (e := a.x.rev) (pairImage a t.main d (0 : Fin 2)) _
    g.orderedPair_piecewiseSmooth (f.obj X.basepoint) (f.obj (X.arrow.obj d))
    (fun p => (evaluatePair_source a t.main p).symm)
    (fun p => (orderedHeights_target t g a d k p).symm)
  obtain ⟨m, r⟩ := GradedArrow.send_surj we.1 (GradedArrow.ofH w) rfl rfl
  refine ⟨m, fun p => ?_⟩
  change GradedArrow.send (_ ≫ _ ≫ _) _ = _
  rw [← Category.assoc, GradedArrow.send_comp]
  erw [r, GradedArrow.send_ofH, hw p, GradedArrow.castEndpoints]
  rfl

variable {t e a d}

lemma RealizesCup.representsCup (s : IsLocal F) {m} (h : RealizesCup t e a d m) :
    ReflectedComposition.RepresentsCup t e (.half P) a d m := by
  obtain ⟨n, r⟩ := representsCup_exists t e (.half P) a d h.1
  have l : MirrorComparison.RepresentsCup a t.main d e n :=
    gradedArrow_heq (GrassmannH.via (evaluatePair a t.main P.point) n)
      (GrassmannH.pure (e.cup (secondValue a t.main d P.point) .half)) (r P.point)
  have hx := (unique_representsCup a t.main d e s t.main_we h.1).unique l h.2
  exact Eq.mp (congrArg (ReflectedComposition.RepresentsCup t e (.half P) a d) hx) r

end

lemma gradedArrow_output {W : FramedDiagram h Y} (t : ComparisonSpan W) (a : LaneColor h Y P)
    (d) (m : ((singletonTest a).evalDiagram t.B).PointedHom d) :
    gradedArrow (output t a d m) = GradedArrow.send (t.forgetMap.app (singletonTest a).tgt)
      (gradedArrow m) :=
  GradedArrow.pointedHom ..

variable {F : GlobalDiagram h} {r : Mirror F} [IntervalOperations]
    {a : LaneColor h Y P} {b : LaneColor h Y R} {f : MirrorComparison.singleton a ⟶
        MirrorComparison.singleton b}
    {t : ComparisonSpan (framedDiagram Y F)} {e : CupSystem r}

omit [IntervalOperations] in
private lemma cross {A B X Y : PointedTarget}
    (i : PointedTarget.Map A X) (j : PointedTarget.Map B Y) (f : PointedTarget.Map X Y)
    (g : A.tgt ⟶ B.tgt)
    (sq : g ≫ j.tgt = i.tgt ≫ f.tgt)
    {a : A.src.Obj} {b : B.src.Obj} (m : A.PointedHom a) (n : B.PointedHom b)
    (c : GradedArrow.send g (gradedArrow m) = gradedArrow n) :
    HEq (f.send rfl (i.send rfl m)) (j.send rfl n) := by
  apply gradedArrow_heq
  rw [GradedArrow.pointedHom, GradedArrow.pointedHom, GradedArrow.pointedHom, ← c,
      ← GradedArrow.send_comp, ← GradedArrow.send_comp, sq]

lemma CompatibleTransport.preservesCups (l : CompatibleTransport f)
    (h : ∀ d m n, RealizesCup t e a d m → RealizesCup t e b (mapDouble t l.active d) n →
      GradedArrow.send (t.B.map l.cup_active) (gradedArrow m) = gradedArrow n) :
    PreservesCups t e l.active l.cospanTransport := by
  intro d m n hk hk'
  exact cross ((singletonTest a).map t.forgetMap) ((singletonTest b).map t.forgetMap)
    (l.cospanTransport.toMap.evalDiagram (fixedDiagram t.E))
    (t.B.map l.cup_active) (t.forgetMap.natural _) m n (h d m n hk hk')

open CylinderMovie

lemma CompatibleTransport.horizontal (s : IsLocal F) (l : CompatibleTransport f) (p : P) (q : R)
    (u : PhasedTangle.Unary ((doubledColor a).x.get p).signature
        ((doubledColor b).x.get q).signature)
    (foot : (Y a.i).X → (Y b.i).X)
    (hf : (u.placements ()).f = Prod.map foot id)
    (sq : evaluatePair a t.main p ≫ push F u =
      t.B.map l.cup_active ≫ evaluatePair b t.main q) :
    PreservesCups t e l.active l.cospanTransport := by
  apply l.preservesCups
  intro d m n hk hk'
  let d' := mapDouble t l.active d
  let r := l.standard.evalDiagram t.B
  refine GradedArrow.send_ext (evaluate_we s t b q).1 r.preservesPoint (r.dst rfl) ?_
  erw [← GradedArrow.send_comp, ← sq, GradedArrow.send_comp, hk.representsCup s p,
      hk'.representsCup s q, GradedArrow.send_ofH]
  refine Eq.trans (b := _) ?_ (congrArg GradedArrow.ofH (e.horizontal
    (secondValue a t.main d p) (secondValue b t.main d' q) u foot hf ?_ ?_))
  · exact (GradedArrow.castEndpoints ..).symm
  · erw [← evaluatePair_source a t.main p, ← evaluatePair_source b t.main q, ← r.preservesPoint]
    exact DGCat.obj_congr sq _
  · erw [← hk.1.evaluatePair_target p, ← hk'.1.evaluatePair_target q,
        ← r.dst (a := d) (b := d') rfl]
    exact DGCat.obj_congr sq _

section Labels
omit [IntervalOperations]

abbrev direct := IndexedBoundary.directOperationFunctor h Y

variable {x y z : SpacedBoundaries h Y}

abbrev Labels (x : SpacedBoundaries h Y) := ObjectTuple (direct.obj x)

abbrev mapLabels (f : x ⟶ y) (n : Labels x) : Labels y :=
  actOnObjects (direct.map f) n

lemma mapLabels_comp (f : x ⟶ y) (g : y ⟶ z) (n : Labels x) :
    mapLabels (f ≫ g) n = mapLabels g (mapLabels f n) := by
  unfold mapLabels; rw [Functor.map_comp, actOnObjects_comp]

lemma direct_slice (x : SpacedBoundaries h Y) (i : Pos x) :
    direct.map (ReflectedComposition.slice x i) = projectComponent (direct.obj x) i :=
  Index.ext rfl (fun _ => Composition.operation_var _ _)

lemma mapLabels_slice (n : Labels x) (i : Pos x) (z : Fin 1) :
    mapLabels (ReflectedComposition.slice x i) n z = n i := by
  unfold mapLabels; rw [direct_slice]; rfl

variable (t : ComparisonSpan (framedDiagram Y F))

abbrev label (x : SpacedBoundaries h Y) (d : (t.B.obj x).Obj) : Labels x :=
  (t.main.app x).obj d

lemma label_map {f : x ⟶ y} (h : Active f) (d : (t.B.obj x).Obj) :
    label t y ((t.B.map h).obj d) = mapLabels f (label t x d) :=
  DGCat.obj_congr (t.main.natural h) d

lemma label_slice {f : x ⟶ y} (h : Active f) (i : Pos y)
    {g : x ⟶ ReflectedComposition.singleton y i} (r : f ≫ ReflectedComposition.slice y i = g)
      (d : (t.B.obj x).Obj) :
    label t y ((t.B.map h).obj d) i = mapLabels g (label t x d) (0 : Fin 1) := by
  rw [label_map, ← r, mapLabels_comp, mapLabels_slice]

end Labels

omit [IntervalOperations] in
lemma eq_unit_of_isEmpty {B : FramedDiagram h Y} {x : SpacedBoundaries h Y} (b : IsEmpty (Slot x))
    (d : (B.obj x).Obj) :
    d = (B.unit b).inv.obj () :=
  (DGCat.obj_congr (B.unit b).hom_inv_id d).symm

omit [IntervalOperations] in
lemma map_chain {J : Type*} [Category* J] [HasProjections J]
    (B : SplitDiagram J DGCat) {x y z : J} {f : x ⟶ y} {g : y ⟶ z} {h : x ⟶ z}
    {a : Active f} {b : Active g} {c : Active h} (p : f ≫ g = h) :
    B.map a ≫ B.map b = B.map c := by
  subst h; rw [← B.map_comp]

variable (t : ComparisonSpan (framedDiagram Y F)) (e : CupSystem r)
    (i : I) (p : EndpointFamily h (Y i) P)

local notation "a₀" => boundaryColor Y i (BoundaryPrism.unit p)

abbrev unitArrowObj (d : (t.B.obj (emptyContext h Y P)).Obj) :=
  (t.B.map ((doubleFunctor_preservesSlots _ _ _).active (unitArrow_a Y i p))).obj d

omit [IntervalOperations] in
lemma unitArrow_stack (d : (t.B.obj (emptyContext h Y P)).Obj) :
    ((singletonTest a₀).evalDiagram t.B).arrow.obj (unitArrowObj t i p d) =
      ((singletonTest a₀).evalDiagram t.B).basepoint := by
  rw [eq_unit_of_isEmpty (singletonTest a₀).emptyBase d]
  exact DGCat.obj_congr (ReflectedComposition.map_chain t.B
      (c := (singletonTest a₀).pointMap_active) (unitArrow_double Y i p)) _

omit [IntervalOperations] in
lemma unitArrow_underlying :
    (doubleFunctor h Y .spaced).map (unitArrow Y i p) ≫ ReflectedComposition.slice
      ((singletonTest a₀).src) (0 : Fin 2) = unitArrow Y i p :=
  have d : ZeroLog (unitArrow Y i p) := fun _ => rfl
  usesRect_ext rfl (d.double.comp (verticalPlain_proj (projects_slice _ _)).zeroLog) d
    (fun i => Fin.elim0 i)

omit [IntervalOperations] in
lemma unitArrow_actual (d : (t.B.obj (emptyContext h Y P)).Obj) (q : P) :
    secondValue a₀ t.main (unitArrowObj t i p d) q = constantDecoration (p.get q) := by
  change ((label t (singletonTest a₀).src (unitArrowObj t i p d)) (0 : Fin 2)).get q = _
  erw [label_slice t ((doubleFunctor_preservesSlots _ _ _).active (unitArrow_a Y i p))
    (0 : Fin 2) (unitArrow_underlying i p)]
  change (((Composition.through _ p).operation.evaluate _).get _) = _
  rw [Composition.operation_through]; rfl

-- Now through identity.

lemma unitArrow_ident (s : IsLocal F) (d : (t.B.obj (emptyContext h Y P)).Obj) (m)
    (h : RealizesCup t e a₀ (unitArrowObj t i p d) m) :
    gradedArrow m = GradedArrow.one _ (((singletonTest a₀).evalDiagram t.B).basepoint) := by
  refine GradedArrow.send_ext (evaluate_we s t a₀ P.point).1 rfl (unitArrow_stack t i p d) ?_
  erw [h.representsCup s P.point, unitArrow_actual, GradedArrow.send_one, evaluatePair_source]
  exact (GradedArrow.castEndpoints _ _ _).symm.trans (congrArg GradedArrow.ofH
      (e.one (p.get P.point)))

lemma unital (s : IsLocal F) : Unital t e i p := by
  refine ⟨unitArrow_fixedDouble Y i p, ?_⟩
  intro d m _ hk
  apply gradedArrow_heq (output t a₀ (unitArrowObj t i p d) m)
    (GrassmannH.ident _ (targetCospan t a₀).basepoint)
  erw [gradedArrow_output, unitArrow_ident t e i p s d m hk, GradedArrow.send_one]
  exact congrArg (GradedArrow.one _) ((singletonTest a₀).map t.forgetMap).preservesPoint

end

end OAI.Geometry.Skein.ReflectedComposition

namespace OAI.Geometry.Skein.ReflectedComposition

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category OAI.CategoryTheory.DG EnhancedSewing PhasedTangle Cylinder
  CupDescent

variable {I : Type} {h : PhaseMode} {Y : I → Manifold.Collars.OrientedManifold 2}
  {P R : Topology.Prism}
open MirrorComparison SpatialAlgebra CupCap CylinderReparam
open scoped OAI.CategoryTheory.DG.GrassmannH
attribute [local instance] DGCat.relativeDK
local notation "LaneColor" => MirrorComparison.Color

lemma active_congr {J : Type*} [Category* J] [HasProjections J] (B : SplitDiagram J DGCat)
    {x y : J} {f g : x ⟶ y} {a : Active f} {b : Active g} (e : f = g) :
    B.map a = B.map b := by subst g; rfl

section

variable (F : GlobalDiagram h)

lemma transport_paramChange (a : SpatialAlgebra.Color (allSignatures h) P) (q : R ⟶ P) :
    singletonHead F a ≫ fiberPull F a q =
      (labelledDiagram F).map ((SpatialAlgebra.singleton a).active_step q) ≫
        singletonHead F (a.pull q) := by
  rw [← cancel_mono (enterFiber F (a.pull q)), Category.assoc, fiberPull_enter,
    ← Category.assoc, singletonHead_enter, id_comp, Category.assoc, singletonHead_enter, comp_id]

lemma transport_unary {a b : SpatialAlgebra.Color (allSignatures h) P}
    (u : SpatialAlgebra.Unary a b) :
    singletonHead F a ≫ fiberUnary F u =
      (labelledDiagram F).map u.active_toArrow ≫ singletonHead F b := by
  rw [← cancel_mono (enterFiber F b), Category.assoc, fiberUnary_enter,
    ← Category.assoc, singletonHead_enter, id_comp, Category.assoc, singletonHead_enter, comp_id]

lemma evaluation_unary (a b : LaneColor h Y P) (u : SpatialAlgebra.Unary a.x.color b.x.color)
    (p : P) :
    evaluateSingleton a F p ≫ push F (u.op p) = (labelledDiagram F).map u.active_toArrow ≫
      evaluateSingleton b F p := by
  unfold evaluateSingleton; rw [Category.assoc, sample_push, ← Category.assoc, transport_unary, Category.assoc]

abbrev changePrism (a : LaneColor h Y P) (q : R ⟶ P) : LaneColor h Y R :=
  IndexedBoundary.carry q.op a

lemma direct_paramChange (a : LaneColor h Y P) (q : R ⟶ P) :
    direct.map (takeParamChange a q) = (SpatialAlgebra.singleton a.x.color).step q :=
  Index.ext rfl (fun _ => Composition.operation_var _ _)

lemma evaluation_paramChange (a : LaneColor h Y P) (q : R ⟶ P) (p : R) :
    (framedDiagram Y F).map (active_paramChange a q) ≫ evaluateSingleton (changePrism a q) F p =
      evaluateSingleton a F (q p) := by
  have e : (framedDiagram Y F).map (active_paramChange a q) =
      (labelledDiagram F).map ((SpatialAlgebra.singleton a.x.color).active_step q) :=
    active_congr (labelledDiagram F) (direct_paramChange a q)
  rw [e]
  change _ ≫ singletonHead F (a.x.color.pull q) ≫ sample F _ p = _
  rw [← Category.assoc, ← transport_paramChange, Category.assoc, sample_pull]; rfl

lemma mirror_paramChange (a : LaneColor h Y P) (q : R ⟶ P) :
    (reflectBoundaries _ _ _).map (takeParamChange a q) =
      takeParamChange (invert a) q := by
  let l := compatibleTransportParamChange a q
  let r := compatibleTransportParamChange (invert a) q
  refine usesRect_ext rfl l.zeroLog.mirror r.zeroLog ?_
  intro i; cases Subsingleton.elim (α := Fin 1) i 0
  refine ⟨_, _, ?_, r.usesRect⟩
  rw [UsesRect, passes_reversal]
  change Passes _ _ _ (RectLabel.unit _ _).rev
  rw [RectLabel.rev_unit]
  exact l.usesRect

end

variable {F : GlobalDiagram h} {r : Mirror F} (t : ComparisonSpan (framedDiagram Y F))

section Shot

lemma evaluate_unary (a b : LaneColor h Y P)
    {f : MirrorComparison.singleton (doubledColor a) ⟶ MirrorComparison.singleton (doubledColor b)}
      (hf : Active f)
    (u : SpatialAlgebra.Unary (doubledColor a).x.color (doubledColor b).x.color)
      (e : direct.map f = u.toArrow) (p : P) :
    evaluatePair a t.main p ≫ push F (u.op p) =
      t.B.map hf ≫ evaluatePair b t.main p := by
  have : (framedDiagram Y F).map hf = (labelledDiagram F).map u.active_toArrow :=
    active_congr (labelledDiagram F) e
  change (t.main.app (MirrorComparison.singleton (doubledColor a)) ≫ _) ≫ _ = _ ≫
    t.main.app (MirrorComparison.singleton (doubledColor b)) ≫ _
  rw [Category.assoc, evaluation_unary, ← Category.assoc (t.B.map hf), t.main.natural,
      Category.assoc, this]

variable [IntervalOperations] (e : CupSystem r)

lemma compatibleTransport_horizontal (hf : IsLocal F) (i j : I) (a : BoundaryPrism h (Y i) P)
    (s : PlacementPrism P (Y i) (Y j)) :
    PreservesCups t e (compatibleTransportHorizontal Y i j a s).active
      (compatibleTransportHorizontal Y i j a s).cospanTransport := by
  let l := compatibleTransportHorizontal Y i j a s
  let p := P.point
  let u := s.unary (a := .unit a.tgt) rfl
  apply CompatibleTransport.horizontal hf l p p (u.op p) (s.atPt p).f
  · erw [(s.realizedOn _ p).placement]
    funext x
    exact Prod.ext rfl (Subtype.ext (LittleDisks.Homothety.one_f _))
  · refine evaluate_unary t (boundaryColor Y i a) (boundaryColor Y j (s.boundaryPrism a))
      l.cup_active u ?_ p
    refine Index.ext rfl ?_
    intro k; cases Subsingleton.elim (α := Fin 1) k 0
    exact Composition.operation_horizontal ..

lemma compatibleTransport_phaseShift (hf : IsLocal F) (i : I) {a b : BoundaryPrism h (Y i) P}
    (w : PhaseAdjustment a b 0) :
    PreservesCups t e (compatibleTransportPhaseShift Y i w).active
      (compatibleTransportPhaseShift Y i w).cospanTransport := by
  let l := compatibleTransportPhaseShift Y i w
  let p := P.point
  let v := phaseShift_target Y i w
  apply CompatibleTransport.horizontal hf l p p (v.unary.op p) id
  · erw [(v.phaseShift p).realizes.placement, Rect.placement_refl]; rfl
  · refine evaluate_unary t (boundaryColor Y i a) (boundaryColor Y i b) l.cup_active v.unary ?_ p
    refine Index.ext rfl ?_
    intro k; cases Subsingleton.elim (α := Fin 1) k 0
    exact v.operation _

end Shot

section

variable (a : LaneColor h Y P) (q : R ⟶ P)

lemma evaluate_paramChange (p : R) :
    t.B.map (active_paramChange (doubledColor a) q) ≫ evaluatePair (changePrism a q) t.main p =
      evaluatePair a t.main (q p) := by
  change _ ≫ t.main.app (MirrorComparison.singleton (changePrism (doubledColor a) q)) ≫
    evaluateSingleton (changePrism (doubledColor a) q) F p = _
  rw [← Category.assoc, t.main.natural, Category.assoc, evaluation_paramChange]
  rfl

lemma paramChange_we (s : IsLocal F) :
    WeakEq (t.B.map (active_paramChange (doubledColor a) q)) := by
  rw [← WeakEq.left (evaluate_we s t (changePrism a q) R.point)]
  erw [evaluate_paramChange]
  exact evaluate_we s t a _

lemma erase_paramChange_we (s : IsLocal F) :
    WeakEq ((below.obj t.E).map (active_paramChange (doubledColor a) q)) := by
  rw [← WeakEq.right (t.forgetMap_we _), ← t.forgetMap.natural]
  exact WeakEq.comp (paramChange_we t a q s) (t.forgetMap_we _)

lemma mapLabels_paramChange (n : Labels (MirrorComparison.singleton a)) (p : R) :
    (mapLabels (takeParamChange a q) n (0 : Fin 1)).get p = (n (0 : Fin 1)).get (q p) := by
  unfold mapLabels; rw [direct_paramChange]; rfl

abbrev paramChangeMapDouble := mapDouble t (active_paramChange a q)

lemma realization_paramChange (d : ((singletonTest a).evalDiagram t.B).src.Obj) (p : R) :
    firstValue (changePrism a q) t.main (paramChangeMapDouble t a q d) p =
      firstValue a t.main d (q p) := by
  change ((label t (singletonTest (changePrism a q)).src (paramChangeMapDouble t a q d))
      (1 : Fin 2)).get p = _
  have r : (doubleFunctor _ _ _).map (takeParamChange a q) ≫
      slice (singletonTest (changePrism a q)).src (1 : Fin 2) =
      slice (singletonTest a).src (1 : Fin 2) ≫ takeParamChange a q :=
    positiveProjection.naturality _
  erw [label_slice t ((doubleFunctor_preservesSlots _ _ _).active (active_paramChange a q))
      (1 : Fin 2) r d, mapLabels_comp, mapLabels_paramChange, mapLabels_slice]
  rfl

lemma underlying_paramChange (d : ((singletonTest a).evalDiagram t.B).src.Obj) (p : R) :
    secondValue (changePrism a q) t.main (paramChangeMapDouble t a q d) p =
      secondValue a t.main d (q p) := by
  change ((label t (singletonTest (changePrism a q)).src (paramChangeMapDouble t a q d))
      (0 : Fin 2)).get p = _
  have r : (doubleFunctor _ _ _).map (takeParamChange a q) ≫
      slice (singletonTest (changePrism a q)).src (0 : Fin 2) =
      slice (singletonTest a).src (0 : Fin 2) ≫ takeParamChange (invert a) q := by
    rw [← mirror_paramChange]
    exact negativeProjection.naturality _
  erw [label_slice t ((doubleFunctor_preservesSlots _ _ _).active (active_paramChange a q))
      (0 : Fin 2) r d, mapLabels_comp, mapLabels_paramChange, mapLabels_slice]
  rfl

lemma realizesObject_paramChange {d} (k : MirrorPair a t.main d) :
    MirrorPair (changePrism a q) t.main (paramChangeMapDouble t a q d) := by
  intro p; erw [realization_paramChange, underlying_paramChange]; exact k (q p)

variable [IntervalOperations] (e : CupSystem r)

lemma representsCup_paramChange (s : IsLocal F)
    (g : OrderedHeights P) (g' : OrderedHeights R) (h : g.pull q = g')
    {d d'} (hd : paramChangeMapDouble t a q d = d') {m n}
    (l : ReflectedComposition.RepresentsCup t e g a d m) (l' :
        ReflectedComposition.RepresentsCup t e g' (changePrism a q) d' n) :
    GradedArrow.send (t.B.map (active_paramChange (doubledColor a) q)) (gradedArrow m) =
      gradedArrow n := by
  subst d' g'
  let f := ((compatibleTransportParamChange a q).cospan g (g.pull q) rfl).evalDiagram t.B
  refine GradedArrow.send_ext (evaluate_we s t (changePrism a q) R.point).1 f.preservesPoint
    (f.dst rfl) ?_
  erw [← GradedArrow.send_comp, evaluate_paramChange, l (q R.point), l' R.point, underlying_paramChange]; rfl

lemma compatibleTransport_paramChange (s : IsLocal F) :
    PreservesCups t e (compatibleTransportParamChange a q).active
      (compatibleTransportParamChange a q).cospanTransport ∧
      DGCat.QuasiFullyFaithful ((fixedDiagram t.E).map (compatibleTransportParamChange a
            q).cospanTransport.tgt_active) := by
  refine ⟨(compatibleTransportParamChange a q).preservesCups ?_, (erase_paramChange_we t a q s).1⟩
  intro d m n hm hn
  exact representsCup_paramChange t a q e s (.half P) (.half R) rfl rfl (hm.representsCup s)
    (hn.representsCup s)

end

open Cylinder.Generation (cyl project boundary)

namespace OrderedHeights

lemma ext {g g' : OrderedHeights P} (e : g.fst = g'.fst) (e' : g.snd = g'.snd) :
    g = g' := by cases g; cases g'; cases e; cases e'; rfl

variable (g g' : OrderedHeights P)

def deform : OrderedHeights (cyl P) :=
  ⟨_, _, interpolate_away (Generation.time P) (g.pull (project P)).away (g'.pull (project P)).away⟩

lemma deform_zero : (g.deform g').pull (boundary P 0) = g :=
  ext (interpolate_zero g.fst g'.fst) (interpolate_zero g.snd g'.snd)

lemma deform_one : (g.deform g').pull (boundary P 1) = g' :=
  ext (interpolate_one g.fst g'.fst) (interpolate_one g.snd g'.snd)

end OrderedHeights

variable (a : LaneColor h Y P)

lemma paramChange_underlying (i : Topology.Prism.interval) :
    takeParamChange a (project P) ≫ takeParamChange (changePrism a (project P)) (boundary P i) =
      𝟙 _ := by
  refine Grothendieck.ext rfl ?_
  erw [comp_fiber]
  change ((ReflectedComposition.shift h Y .spaced).act _).map (𝟙 _) ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _
  rw [CategoryTheory.Functor.map_id]

lemma map_id_chain {W : FramedDiagram h Y} {x y : SpacedBoundaries h Y} {f : x ⟶ y} {g : y ⟶ x}
    (hf : Active f) (hg : Active g) (h : f ≫ g = 𝟙 _) :
    W.map hf ≫ W.map hg = 𝟙 _ :=
  (ReflectedComposition.map_chain W h).trans (W.map_id x)

abbrev projectLift (d : ((singletonTest a).evalDiagram t.B).src.Obj) :=
  paramChangeMapDouble t a (project P) d

lemma mapDouble_underlying (d : ((singletonTest a).evalDiagram t.B).src.Obj)
    (i : Topology.Prism.interval) :
    paramChangeMapDouble t (changePrism a (project P)) (boundary P i) (projectLift t a d) = d := by
  have r := (doubleFunctor h Y .spaced).map_comp (takeParamChange a (project P))
    (takeParamChange (changePrism a (project P)) (boundary P i))
  erw [paramChange_underlying, CategoryTheory.Functor.map_id] at r
  exact DGCat.obj_congr (map_id_chain (W := t.B) _ _ r.symm) d

lemma exists_arrowLift (s : IsLocal F) (g : OrderedHeights (cyl P))
    (d : ((singletonTest a).evalDiagram t.B).src.Obj)
    (m : ((g.cospan (changePrism a (project P))).evalDiagram t.B).PointedHom (projectLift t a d)) :
    ∃ r, GradedArrow.send ((below.obj t.E).map (active_paramChange (doubledColor a) (project P)))
      r =
      GradedArrow.send (t.forgetMap.app (singletonTest (changePrism a (project P))).tgt)
        (gradedArrow m) := by
  let a' := changePrism a (project P)
  let out := (g.cospan a').map t.forgetMap
  let base := (singletonTest a).map t.forgetMap
  let rise := (compatibleTransportParamChange a (project P)).standard.evalDiagram (below.obj t.E)
  have h : rise.src.obj (base.src.obj d) = out.src.obj (projectLift t a d) :=
    (DGCat.obj_congr (t.forgetMap.natural
      ((doubleFunctor_preservesSlots _ _ _).active (active_paramChange a (project P)))) d).symm
  obtain ⟨r, e⟩ := GradedArrow.send_surj (erase_paramChange_we t a (project P) s).1
    (GradedArrow.send (t.forgetMap.app (singletonTest a').tgt) (gradedArrow m))
    (rise.preservesPoint.trans out.preservesPoint.symm) ((rise.dst h).trans (out.dst rfl).symm)
  exact ⟨gradedArrow r, e⟩

variable [IntervalOperations] (e : CupSystem r)

lemma cylinder_const (s : IsLocal F)
    {d} (k : MirrorPair a t.main d)
    (g : OrderedHeights (cyl P)) :
    ∃ r, ∀ (i : Topology.Prism.interval) (b : OrderedHeights P) (_ : g.pull (boundary P i) = b) (m),
      ReflectedComposition.RepresentsCup t e b a d m →
      GradedArrow.send (t.forgetMap.app (singletonTest a).tgt) (gradedArrow m) = r := by
  let a' := changePrism a (project P)
  obtain ⟨n, l⟩ := representsCup_exists t e g a' (projectLift t a d)
    (realizesObject_paramChange t a (project P) k)
  obtain ⟨r, hr⟩ := exists_arrowLift t a s g d n
  refine ⟨r, ?_⟩
  intro i b h m lm
  have w :=
    representsCup_paramChange t a' (boundary P i) e s g b h (mapDouble_underlying t a d i) l lm
  erw [← w, ← GradedArrow.send_comp, t.forgetMap.natural, GradedArrow.send_comp, ← hr,
    ← GradedArrow.send_comp, map_id_chain _ _ (paramChange_underlying (doubledColor a) i), GradedArrow.send_id]

/-- The output arc is independent of spacing. -/
lemma erase_representsCup (s : IsLocal F)
    {d} (k : MirrorPair a t.main d)
    (g g' : OrderedHeights P) {m m'}
    (l : ReflectedComposition.RepresentsCup t e g a d m)
    (l' : ReflectedComposition.RepresentsCup t e g' a d m') :
    GradedArrow.send (t.forgetMap.app (singletonTest a).tgt) (gradedArrow m) =
    GradedArrow.send (t.forgetMap.app (singletonTest a).tgt) (gradedArrow m') := by
  obtain ⟨_, r⟩ := cylinder_const t a e s k (g.deform g')
  exact (r 0 g (g.deform_zero g') m l).trans (r 1 g' (g.deform_one g') m' l').symm

end

end OAI.Geometry.Skein.ReflectedComposition
