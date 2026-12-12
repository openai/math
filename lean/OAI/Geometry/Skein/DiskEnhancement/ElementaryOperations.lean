import OAI.Geometry.Skein.DiskEnhancement.BinaryInterchange
import OAI.Geometry.Skein.DiskEnhancement.RectangleAction
import OAI.Geometry.Skein.DiskEnhancement.VerticalIdentification

/-!
Unary and binary placements act on labels and on their individual inputs.
-/

namespace OAI.Geometry.Skein.DiskEnhancement

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.DG
open _root_.CategoryTheory Category MonoidalCategory

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open EnhancedSewing FramedFamily PhasedTangle Cylinder CylinderReparam CylinderMovie
open CouponArray SpatialAlgebra

variable {P : Topology.Prism} {v : ArrayAction}

abbrev Ambient := Manifold.Collars.planeDisk.cylinder.inside.X

abbrev PlacementFn := DiskEnhancement.Ambient → DiskEnhancement.Ambient

structure RealizesBinary {b : Fin 2 → EdgeColor P} {c : EdgeColor P}
    (n : Operation b c) (t : P)
    (play : DecoratedTangle ((b 0).signature t) → DecoratedTangle ((b 1).signature t) →
        DecoratedTangle (c.signature t))
    (l r : PlacementFn) : Prop where
  onNames (a : ∀ i, ObjectFamily (b i)) : (n.evaluate a).get t = play ((a 0).get t) ((a 1).get t)
  left (h : 0 ∈ n.used) : (n.placement t h).f = l
  right (h : 1 ∈ n.used) : (n.placement t h).f = r

structure RealizesUnary {b : Fin 1 → EdgeColor P} {c : EdgeColor P}
    (n : Operation b c) (t : P)
    (play : DecoratedTangle ((b 0).signature t) → DecoratedTangle (c.signature t))
    (l : PlacementFn) : Prop where
  onNames (a : ∀ i, ObjectFamily (b i)) : (n.evaluate a).get t = play ((a 0).get t)
  leg (h : 0 ∈ n.used) : (n.placement t h).f = l

variable [IntervalOperations]

def standardSplit (z : HeightTuple P 2) : SplitHeights P :=
  ⟨z.get 0, z.get 1, z.ordered (by decide)⟩

abbrev rescaleAt (s : VerticalColumn P 1) (z : HeightTuple P 1) (t : P) :=
  rescaleOp (boundaryPair ((s.pt 0).conf t) ((s.pt 1).conf t)) ((z.get 0).get t)

abbrev joinAt (s : VerticalColumn P 2) (z : HeightTuple P 2) (t : P) :=
  joinOp (e := boundaryPair ((s.pt 0).conf t) ((s.pt 1).conf t))
    (d := boundaryPair ((s.pt 1).conf t) ((s.pt 2).conf t)) rfl ((standardSplit z).get t)

structure VerticalGeneratorLaws (S : HorizontalSystem v) : Prop where
  pureGenerators {P : Topology.Prism} (s : VerticalColumn P 0) (z : HeightTuple P 0) (t : P) (a) :
    ((S.verticalTerm s z.verticalBar 0).evaluate a).get t = DiskEnhancement.idle _
  realizes_reparamScene {P : Topology.Prism} (s : VerticalColumn P 1) (z : HeightTuple P 1) (t : P) :
    RealizesUnary (S.verticalTerm s z.verticalBar 0) t (applyUnary (rescaleAt s z t))
      ((rescaleAt s z t).placements ()).f
  binaryComparison {P : Topology.Prism} (s : VerticalColumn P 2) (z : HeightTuple P 2) (t : P) :
    RealizesBinary (S.verticalTerm s z.verticalBar 0) t (applyBinary (joinAt s z t))
      ((joinAt s z t).placements false).f ((joinAt s z t).placements true).f

abbrev pairedBoundaries (x : FrameRow × FrameRow) : BoundaryTuple Topology.Prism.unit 2 :=
  Fin.cases (constantBoundary x.1) (fun _ => constantBoundary x.2)

abbrev singleBoundary (x : FrameRow) : BoundaryTuple Topology.Prism.unit 1 :=
  fun _ => constantBoundary x

abbrev emptyBoundary : FrameRow := SignedDisk.OrderedConfig.nil.config

open TangleCategory (TangleOperations)

structure JuxtapositionLaw (S : HorizontalSystem v) (T : TangleOperations) (e : SplitPlacement)
    (d : DiskTuple Topology.Prism.unit (Fin 2)) : Prop where
  push (x : FrameRow × FrameRow) : S.push d.horizontalBar (pairedBoundaries x) = singleBoundary (mergedBoundary T e x)
  binaryComparison (x y : FrameRow × FrameRow) {p q}
    (l : S.Shifts d.horizontalBar ⟨pairedBoundaries x, pairedBoundaries y, p⟩ ⟨singleBoundary (mergedBoundary T e x), singleBoundary (mergedBoundary T e y), q⟩)
    (t : Topology.Prism.unit) :
    RealizesBinary (S.horizontalTerm l 0) t (applyBinary (besideOperation T e x y))
      ((besideOperation T e x y).placements false).f ((besideOperation T e x y).placements true).f

structure HorizontalBoundaryLaws (S : HorizontalSystem v) : Prop where
  push (d : DiskTuple Topology.Prism.unit (Fin 0)) (x) : S.push d.horizontalBar x = singleBoundary emptyBoundary
  pureGenerators (d : DiskTuple Topology.Prism.unit (Fin 0)) (x) {q}
    (l : S.Shifts d.horizontalBar x ⟨singleBoundary emptyBoundary, singleBoundary emptyBoundary, q⟩) (t : Topology.Prism.unit) (a) :
    ((S.horizontalTerm l 0).evaluate a).get t = DiskEnhancement.idle _
  pairedBoundaries (T : TangleOperations) : ∃ e : SignedDisk.OrderedPair, ∃ d, JuxtapositionLaw S T e.toSplitPlace d

end

end OAI.Geometry.Skein.DiskEnhancement

namespace OAI.Geometry.Skein.DiskEnhancement

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.DG
open _root_.CategoryTheory Category MonoidalCategory

universe w

section
open OAI.CategoryTheory.DG.MarkedDG

variable {Y : MarkedDG}

section
variable (u : Fin 1 → MarkedDG)

/-- `SupportedMap` for a unary arrow. -/
def unaryArrow (f : u 0 ⟶ Y) : SupportedMap (IndexedTensor.choose u).diagram Y :=
  ((IndexedTensor.choose u).var 0).post f

lemma unaryArrow_inputSupport (f : u 0 ⟶ Y) : (unaryArrow u f).support = Set.univ := by
  change {0} = _
  ext i; fin_cases i; exact iff_of_true rfl trivial

lemma unaryArrow_evalLabels (f : u 0 ⟶ Y) (F : LaxLabels.{w} MarkedDG)
    (a : ∀ i, F.obj (u i)) :
    (unaryArrow u f).evalLabels F a = F.map f (a 0) := by
  rw [unaryArrow, SupportedMap.post_evalLabels, SupportedMap.var_evalLabels]

lemma unaryArrow_partialMap (f : u 0 ⟶ Y) (x : ∀ i, (u i).Obj) :
    (unaryArrow u f).specialize x (i := 0) rfl = f := by
  apply SupportedMap.constObj_ext x
  intro F z h
  rw [SupportedMap.specialize_evalLabels _ _ _ z h, unaryArrow_evalLabels]

end

lemma splitPair : DisjointUnion (Set.univ : Set (Fin 2)) {0} {1} := by
  refine ⟨Set.disjoint_singleton.mpr (by decide), ?_⟩
  ext i
  simp; fin_cases i <;> decide

variable (u : Fin 2 → MarkedDG)

/-- `SupportedMap` for a binary arrow. -/
def binaryArrow (f : u 0 ⊗ u 1 ⟶ Y) : SupportedMap (IndexedTensor.choose u).diagram Y :=
  let B := IndexedTensor.choose u
  ((B.var 0).pairAt (B.var 1) splitPair).post f

def pairTensorIso : (IndexedTensor.choose u).diagram.obj Set.univ ≅ u 0 ⊗ u 1 :=
  let B := IndexedTensor.choose u
  (B.assemble splitPair).symm ≪≫ (B.singletonIso 0 ⊗ᵢ B.singletonIso 1)

lemma binaryArrow_map (f : u 0 ⊗ u 1 ⟶ Y) :
    (binaryArrow u f).map = (pairTensorIso u).hom ≫ f := rfl

lemma binaryArrow_evalLabels (f : u 0 ⊗ u 1 ⟶ Y) (F : LaxLabels.{w} MarkedDG)
    (a : ∀ i, F.obj (u i)) :
    (binaryArrow u f).evalLabels F a = F.map f (F.pair (a 0) (a 1)) := by
  unfold binaryArrow
  rw [SupportedMap.post_evalLabels, SupportedMap.evalLabels, SupportedMap.pairAt_eval]
  simp

lemma binaryArrow_left (f : u 0 ⊗ u 1 ⟶ Y) (x : ∀ i, (u i).Obj) :
    (binaryArrow u f).specialize x (i := 0) trivial = factorL _ (x 1) ≫ f := by
  apply SupportedMap.constObj_ext x
  intro F z h
  rw [SupportedMap.specialize_evalLabels _ _ _ z h, binaryArrow_evalLabels, F.map_comp, map_factorL,
      h 1 (by decide)]
  rfl

lemma binaryArrow_right (f : u 0 ⊗ u 1 ⟶ Y) (x : ∀ i, (u i).Obj) :
    (binaryArrow u f).specialize x (i := 1) trivial = factorR (x 0) _ ≫ f := by
  apply SupportedMap.constObj_ext x
  intro F z h
  rw [SupportedMap.specialize_evalLabels _ _ _ z h, binaryArrow_evalLabels, F.map_comp, map_factorR,
      h 0 (by decide)]
  rfl

end

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open EnhancedSewing FramedFamily PhasedTangle Cylinder CylinderReparam CylinderMovie
open CouponArray SpatialAlgebra

variable [IntervalOperations]
variable {P : Topology.Prism}
variable {C : CylinderAlgebra .bare} {o : PrismExtension C} (X : VerticalEvaluation o)
variable {a b c : EdgeColor P}

lemma glance_mirror (s : SpatialAlgebra.Unary a b) (t : P) :
    X.mirror s ≫ X.cohomologyIdentification.evaluateAt b t =
      X.cohomologyIdentification.evaluateAt a t ≫ C.unary (s.op t) := by
  unfold PointComparison.evaluateAt
  erw [← assoc, VerticalEvaluation.mirror_link, assoc, o.eval_unary, assoc]
  rfl

section
open OAI.CategoryTheory.DG.MarkedDG

variable {I : Type} [Finite I] {u : I → EdgeColor P}

omit [IntervalOperations] in
private lemma foot_ext' {p q : Manifold.Collars.OrientedEmbedding diskCylinder.inside
      diskCylinder.inside}
    (h : p.f = q.f) : p = q := by cases p; cases q; cases h; rfl

lemma Realizes.of_inducedMap (n : Operation u c) (q : X.supportedMap u c) (t : P)
    (scope : q.support = n.used)
    (call : ∀ x, q.evalLabels objectLabels x = n.evaluate x)
    (echo : ∀ x i (p : i ∈ n.used) (d : i ∈ q.support),
      ∃ f : PhasedTangle.Unary ((u i).signature t) (c.signature t), (f.placements ()).f =
        (n.placement t p).f ∧
        (q.specialize x d).cohomology ≫ X.cohomologyIdentification.evaluateAt c t = X.cohomologyIdentification.evaluateAt (u i) t ≫ C.unary f) :
    DiskEnhancement.Realizes X n q := by
  refine ⟨scope, call, ?_⟩
  intro x i p
  apply (X.cohomologyIdentification.dk c t).qff.cancel
  · intro z
    rw [X.mirror_obj]
    exact Realizes.partialMap_obj call x (scope.symm ▸ p) p z
  obtain ⟨f, e, k⟩ := echo x i p (scope.symm ▸ p)
  rw [glance_mirror, k]
  have place : (n.partialApply x p).op t = f := by
    refine Insertion.insertionSample_ext ?_ (fun _ => (x i).get t) ?_
    · funext j
      cases j
      exact (congrArg Leg.embedding (n.partialApply_legAt x p t)).trans (foot_ext' e.symm)
    · have g := congrArg (fun m => m.obj (x i)) k
      rw [CohomologyCat.comp_obj, Function.comp_apply, Hom.cohomology_obj,
          SupportedMap.specialize_obj, call] at g
      exact (congrArg (fun y => y.get t) (n.emit_partialApply x p)).trans g
  rw [place]

end

lemma realizes_unaryArrow (u : Fin 1 → EdgeColor P) (n : Operation u c)
    (f : X.cat (u 0) ⟶ X.cat c)
    (k : ∀ t : P, PhasedTangle.Unary ((u 0).signature t) (c.signature t))
    (voice : ∀ t, RealizesUnary n t (applyUnary (k t)) ((k t).placements ()).f)
    (scope : n.used = Set.univ)
    (sq : ∀ t, f.cohomology ≫ X.cohomologyIdentification.evaluateAt c t =
        X.cohomologyIdentification.evaluateAt (u 0) t ≫ C.unary (k t)) :
    DiskEnhancement.Realizes X n (unaryArrow (fun i => X.cat (u i)) f) := by
  refine Realizes.of_inducedMap X _ _ P.point ((unaryArrow_inputSupport ..).trans scope.symm) ?_ ?_
  · intro x
    rw [unaryArrow_evalLabels]
    exact ObjectFamily.ext fun t =>
      (congrArg (fun m => m.obj (x 0)) (sq t)).trans ((voice t).onNames x).symm
  · intro x i p d
    obtain rfl : i = 0 := Subsingleton.elim ..
    exact ⟨_, ((voice P.point).leg p).symm, by rw [unaryArrow_partialMap, sq]⟩

structure PlacementCompatibility (C : CylinderAlgebra .bare)
    {M N : Manifold.Collars.CollaredPiece 2} {d : Background .bare M} {e : Background .bare N}
    {r : Background .bare diskCylinder}
    (g : C.homologyCategory d ⊗ C.homologyCategory e ⟶ C.homologyCategory r)
    (l : M.inside.X → DiskEnhancement.Ambient) (h : N.inside.X → DiskEnhancement.Ambient) :
      Prop where
  left (y : DecoratedTangle e) : ∃ k : PhasedTangle.Unary d r,
    (k.placements ()).f = l ∧ CohomologyCat.factorL _ (Y := C.homologyCategory e) y ≫ g = C.unary k
  right (x : DecoratedTangle d) : ∃ k : PhasedTangle.Unary e r,
    (k.placements ()).f = h ∧ CohomologyCat.factorR (X := C.homologyCategory d) x _ ≫ g = C.unary k

omit [IntervalOperations] in
lemma PlacementCompatibility.of_op {M : Bool → Manifold.Collars.CollaredPiece 2}
    {d : ∀ i, Background .bare (M i)} {r : Background .bare diskCylinder}
    (C : CylinderAlgebra .bare) (g : Insertion d r) :
    PlacementCompatibility C (C.binary g) (g.placements false).f (g.placements true).f where
  left y := ⟨slotL g y, rfl, C.binary_slotL g y⟩
  right x := ⟨slotR g x, rfl, C.binary_slotR g x⟩

lemma realizes_binaryArrow (u : Fin 2 → EdgeColor P) (n : Operation u c)
    (f : X.cat (u 0) ⊗ X.cat (u 1) ⟶ X.cat c)
    (g : ∀ t : P, C.homologyCategory ((u 0).signature t) ⊗ C.homologyCategory ((u 1).signature t) ⟶
      C.homologyCategory (c.signature t))
    {l h : P → PlacementFn} (ac : ∀ t, PlacementCompatibility C (g t) (l t) (h t))
    (voice : ∀ t, RealizesBinary n t (fun x y => (g t).obj (x, y)) (l t) (h t))
    (scope : n.used = Set.univ)
    (sq : ∀ t, f.cohomology ≫ X.cohomologyIdentification.evaluateAt c t =
      (X.cohomologyIdentification.evaluateAt (u 0) t ⊗ₘ X.cohomologyIdentification.evaluateAt (u 1) t) ≫ g t) :
    DiskEnhancement.Realizes X n (DiskEnhancement.binaryArrow (fun i => X.cat (u i)) f) := by
  let t := P.point
  refine Realizes.of_inducedMap X _ _ t scope.symm ?_ ?_
  · intro x
    rw [binaryArrow_evalLabels]
    exact ObjectFamily.ext fun s =>
      (congrArg (fun m => m.obj (x 0, x 1)) (sq s)).trans ((voice s).onNames x).symm
  intro x i p d
  rcases show i = 0 ∨ i = 1 by fin_cases i <;> decide with rfl|rfl
  · obtain ⟨k, e, s⟩ := (ac t).left ((x 1).get t)
    refine ⟨k, e.trans ((voice t).left p).symm, ?_⟩
    rw [binaryArrow_left, MarkedDG.comp_cohomology, MarkedDG.factorL_cohomology, assoc, sq,
      ← assoc, CohomologyCat.factorL_nat, assoc, PointComparison.evaluateAt_obj, s]
  · obtain ⟨k, e, s⟩ := (ac t).right ((x 0).get t)
    refine ⟨k, e.trans ((voice t).right p).symm, ?_⟩
    rw [binaryArrow_right, MarkedDG.comp_cohomology, MarkedDG.factorR_cohomology, assoc, sq,
      ← assoc, CohomologyCat.factorR_nat, assoc, PointComparison.evaluateAt_obj, s]

namespace VerticalIdentification
variable {X} {A : (point C).Lift} {E : FamilyEnhancement o A} (b : VerticalIdentification E X)
variable {x y : VertexLabel P}

lemma evaluateOperand_obj (p : Feasible x y) (t : P) (i : ObjectFamily (familyColor p)) :
    (b.evaluateOperand p t).obj i = i.get t := by
  have h := congrArg (fun m => m.obj i) (b.evaluateOperand_mat p t)
  rw [CohomologyCat.comp_obj, (A.cell _ _).label] at h
  exact h

lemma dk (p : Feasible x y) (t : P) : MarkedDG.DKEquivalence (b.evaluateOperand p t) := by
  rw [← MarkedDG.cohomology_dk_iff,
    (Iso.eq_comp_inv (A.cell (x.conf t) (y.conf t)).link).mpr (b.evaluateOperand_mat p t)]
  exact (X.cohomologyIdentification.dk _ t).comp (CohomologyCat.dk_of_iso _)

instance {x y : VertexLabel Topology.Prism.unit} (p : Feasible x y) (t : Topology.Prism.unit) :
    IsIso (b.evaluateOperand p t) := by
  apply iso_of_mat
  rw [(Iso.eq_comp_inv (A.cell (x.conf t) (y.conf t)).link).mpr (b.evaluateOperand_mat p t)]
  infer_instance

lemma evaluateAt_unary (p : Feasible x y) (t : P)
    {f : X.cat (familyColor p) ⟶ X.cat (familyColor p)}
    {g u} (h : DGModel.Over (A.cell (x.conf t) (y.conf t)) (A.cell _ _) g u)
    (e : f ≫ b.evaluateOperand p t = b.evaluateOperand p t ≫ g) :
    f.cohomology ≫ X.cohomologyIdentification.evaluateAt (familyColor p) t =
      X.cohomologyIdentification.evaluateAt (familyColor p) t ≫ u := by
  rw [← b.evaluateOperand_mat, ← assoc, ← MarkedDG.comp_cohomology, e, MarkedDG.comp_cohomology,
      assoc, assoc]
  exact congrArg _ h

lemma evaluateAt_binary {z w x' y' : VertexLabel P} (p : Feasible x y) (q : Feasible z w)
    (r : Feasible x' y') (t : P)
    {f : X.cat (familyColor p) ⊗ X.cat (familyColor q) ⟶ X.cat (familyColor r)}
    {g u} (h : DGModel.Over ((A.cell (x.conf t) (y.conf t)).box (A.cell (z.conf t) (w.conf t)))
      (A.cell (x'.conf t) (y'.conf t)) g u)
    (e : f ≫ b.evaluateOperand r t = (b.evaluateOperand p t ⊗ₘ b.evaluateOperand q t) ≫ g) :
    f.cohomology ≫ X.cohomologyIdentification.evaluateAt (familyColor r) t =
      (X.cohomologyIdentification.evaluateAt (familyColor p) t ⊗ₘ
          X.cohomologyIdentification.evaluateAt (familyColor q) t) ≫ u := by
  erw [← b.evaluateOperand_mat, ← assoc, ← MarkedDG.comp_cohomology, e, MarkedDG.comp_cohomology,
      MarkedDG.tensor_cohomology, assoc,
    ← b.evaluateOperand_mat, ← b.evaluateOperand_mat, ← tensorHom_comp_tensorHom, assoc]
  exact congrArg _ h

end VerticalIdentification

/-! ## Vertical primitives -/

variable {X} {A : (point C).Lift} {E : FamilyEnhancement o A}

lemma pointStack_half (A : (point C).Lift) (x y z : FrameRow) :
    (pointStack A x y z .half).hom = A.mul x y z := by
  refine (DGModel.LiftsComparison.one.mp ((pointStack A x y z .half).via.congr ?_)).symm
  rintro ⟨a, b⟩
  exact RealizesIsotopy.unique
    ⟨_, rfl, C.verticalTransport_phase (.singleton a) (.singleton b) rfl .half .half⟩
    (.refl ((Realizes.singleton a).concat (.singleton b) rfl .half))

namespace VerticalIdentification
variable (b : VerticalIdentification E X)

lemma cancel {D : MarkedDG} {x y : VertexLabel P} (p : Feasible x y)
    {f g : D ⟶ X.cat (familyColor p)}
    (h : ∀ t, f ≫ b.evaluateOperand p t = g ≫ b.evaluateOperand p t) : f = g := by
  refine (b.dk p P.point).qff.cancel (fun i => ObjectFamily.ext fun t => ?_) (h _)
  rw [← b.evaluateOperand_obj p t, ← b.evaluateOperand_obj p t]
  exact congrArg (fun m => m.obj i) (h t)

variable {x y z : VertexLabel P} (p : Feasible x y) (q : Feasible y z)

def unaryMap (w : CouponArray.Height P) : X.cat (familyColor p) ⟶ X.cat (familyColor p) :=
  b.compareCell p ≫ (E.reparam x y w).hom ≫ inv (b.compareCell p)

def binaryMap (w : SplitHeights P) :
    X.cat (familyColor p) ⊗ X.cat (familyColor q) ⟶ X.cat (familyColor (feasible_comp p q)) :=
  (b.compareCell p ⊗ₘ b.compareCell q) ≫ (E.stack x y z w).hom ≫
    inv (b.compareCell (feasible_comp p q))

lemma unaryMap_t (w : CouponArray.Height P) (t : P) :
    b.unaryMap p w ≫ b.evaluateOperand p t = b.evaluateOperand p t ≫
      (pointReparam A _ _ (w.get t)).hom := by
  erw [unaryMap, evaluateOperand, assoc, assoc, IsIso.inv_hom_id_assoc, E.reparam_evaluate, assoc]

lemma binaryMap_t (w : SplitHeights P) (t : P) :
    b.binaryMap p q w ≫ b.evaluateOperand (feasible_comp p q) t =
      (b.evaluateOperand p t ⊗ₘ b.evaluateOperand q t) ≫ (pointStack A _ _ _ (w.get t)).hom := by
  erw [VerticalIdentification.binaryMap, evaluateOperand, evaluateOperand, evaluateOperand, assoc,
      assoc, IsIso.inv_hom_id_assoc,
    E.stack_evaluate, ← assoc, tensorHom_comp_tensorHom]

lemma binaryMap_half :
    b.binaryMap p q .half = X.composeVertical p q := by
  apply b.cancel
  intro t
  erw [b.binaryMap_t, pointStack_half (A := A), b.composeVertical_evaluateOperand]

end VerticalIdentification

variable {v : ArrayAction} {S : HorizontalSystem v}

abbrev VerticalArrow (X : VerticalEvaluation o) {m n : ℕ} (s : VerticalColumn P m)
    (u : VerticalMap P m n) (j : Fin n) :=
  X.supportedMap s.face ((s.cut u).face j)

lemma bass_used {m n : ℕ} (S : HorizontalSystem v) (s : VerticalColumn P m) (u : VerticalMap P m n)
    (j : Fin n) :
    (S.verticalTerm s u j).used = {i | u.hit i j} :=
  ((rectangularOperations v P).verticalOps S).atSet s u j

section
variable {u : Fin 0 → EdgeColor P} (X : VerticalEvaluation o)

abbrev emptyLabel (n : Operation u c) : ObjectFamily c :=
  n.evaluate (fun i => Fin.elim0 i)

def nullaryArrow (n : Operation u c) : X.supportedMap u c :=
  SupportedMap.constObj _ (emptyLabel n)

lemma realizes_nullaryArrow (n : Operation u c) :
    DiskEnhancement.Realizes X n (nullaryArrow X n) where
  inputSupport := Set.ext fun i => Fin.elim0 i
  onLabels x := (SupportedMap.constObj_evalLabels (Y := X.cat c) (emptyLabel n) MarkedDG.objectLabels x).trans
    (congrArg n.evaluate (Subsingleton.elim (fun i => Fin.elim0 i) x))
  partialMap _ i := Fin.elim0 i

end

namespace VerticalIdentification

variable (b : VerticalIdentification E X) (bs : VerticalGeneratorLaws S)

abbrev unaryTerm (s : VerticalColumn P 1) (z : HeightTuple P 1) :
    VerticalArrow X s z.verticalBar 0 :=
  unaryArrow (fun i => X.cat (s.face i)) (b.unaryMap (s.feasible 0) (z.get 0))

abbrev binaryTerm (s : VerticalColumn P 2) (z : HeightTuple P 2) :
    VerticalArrow X s z.verticalBar 0 :=
  DiskEnhancement.binaryArrow (fun i => X.cat (s.face i)) (b.binaryMap (s.feasible 0) (s.feasible 1)
      (standardSplit z))

include bs

lemma unaryMap_realizes (s : VerticalColumn P 1) (z : HeightTuple P 1) :
    DiskEnhancement.Realizes X (S.verticalTerm s z.verticalBar 0) (b.unaryTerm s z) :=
  realizes_unaryArrow X _ _ _ (rescaleAt s z) (bs.realizes_reparamScene s z) (bass_used S s ..)
    (fun t => b.evaluateAt_unary (s.feasible 0) t (pointReparam A _ _ _).over
        (b.unaryMap_t (s.feasible 0) _ t))

lemma binaryMap_realizes (s : VerticalColumn P 2) (z : HeightTuple P 2) :
    DiskEnhancement.Realizes X (S.verticalTerm s z.verticalBar 0) (b.binaryTerm s z) :=
  realizes_binaryArrow X _ _ _ (fun t => C.binary (joinAt s z t))
    (fun t => PlacementCompatibility.of_op C (joinAt s z t)) (bs.binaryComparison s z)
    (bass_used S s ..)
    (fun t => b.evaluateAt_binary (s.feasible 0) (s.feasible 1) (feasible_comp (s.feasible 0)
          (s.feasible 1)) t
      (pointStack A _ _ _ _).over (b.binaryMap_t (s.feasible 0) (s.feasible 1) _ t))

end VerticalIdentification

end

end OAI.Geometry.Skein.DiskEnhancement
