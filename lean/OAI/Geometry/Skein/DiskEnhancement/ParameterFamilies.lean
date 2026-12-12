import OAI.Geometry.Skein.CouponArray.VertexLabels
import OAI.Geometry.Skein.DiskComposition
import OAI.Geometry.Skein.SpatialAlgebra.PrismModel

/-!
Boundary configurations parametrized by prisms carry stacking, reparametrization and evaluation
maps.
-/

/-! ## `CompositionSystem` of prism families -/

namespace OAI.Geometry.Skein.DiskEnhancement

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.DG
open _root_.CategoryTheory Category MonoidalCategory

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open EnhancedSewing FramedFamily PhasedTangle Cylinder CylinderReparam CylinderMovie
open SpatialAlgebra

open OAI.CategoryTheory.DG.ArrowUnit

variable {P Q : Topology.Prism}

section
variable {h : PhaseMode} {C : CylinderAlgebra h} (o : PrismExtension C)
variable {a : Color (allSignatures h) P}

def LiftsPointwiseComparison (m n : ObjectFamily a)
    (z : (p : P) → ArrowUnit (C.cat (a.signature p))) :=
  ∃ t : ArrowUnit (o.dg a), RepresentsIso m n t ∧ ∀ p, (o.eval a p).arrowUnit t = z p

lemma LiftsPointwiseComparison.trans {m n k : ObjectFamily a} {z z'} {o : PrismExtension C} :
    LiftsPointwiseComparison o m n z → LiftsPointwiseComparison o n k z' →
      LiftsPointwiseComparison o m k (fun p => z p * z' p) :=
  fun ⟨_, s, e⟩ ⟨_, t, g⟩ => ⟨_, s.mul t, fun p => by rw [map_mul, e, g]⟩

abbrev TanglePath (a : Color (allSignatures h) P) :=
  ObjectFamily (a.pull (Topology.Prism.fst P .interval))

abbrev evalTime (m : TanglePath a) (t : Topology.Prism.interval) : ObjectFamily a :=
  m.pull (Topology.Prism.onLeft P t)

abbrev atParam (m : TanglePath a) (p : P) :
    ObjectFamily (constantColor (a.signature p) .interval) :=
  m.pull (Topology.Prism.onRight p _)

lemma pull_color (a : Color (allSignatures h) P) (r : Q ⟶ P) (p : Q) (t) :
    (o.eval (a.pull r) p).arrowUnit ((o.pull a r).arrowUnit t) = (o.eval a (r p)).arrowUnit t := by
  rw [← CohomologyCat.comp_arrowUnit, o.eval_pull]
  rfl

lemma commute_path (m : TanglePath a) : LiftsPointwiseComparison o (evalTime m 0) (evalTime m 1)
    (fun p => o.interval 0 1 (atParam m p)) := by
  let d := a.pull (Topology.Prism.fst P Topology.Prism.interval)
  obtain ⟨k, u, s⟩ := (o.dk_pull a (Topology.Prism.fst P Topology.Prism.interval)).cover m
  let t := u⁻¹
  let f (r : Topology.Prism.interval) : o.mat d ⟶ o.mat a :=
    o.pull d (Topology.Prism.onLeft P r)
  have h (r : Topology.Prism.interval) : RepresentsIso k (evalTime m r) ((f r).arrowUnit t) :=
    (f r).representsIso s.inv
  refine ⟨_, (h 0).inv.mul (h 1), ?_⟩
  intro p
  rw [map_mul, map_inv, inv_mul_eq_iff_eq_mul]
  have v : RepresentsIso (constantObject (k.get p) _) (atParam m p)
      ((o.pull d (Topology.Prism.onRight p _)).arrowUnit t) :=
    (o.pull d (Topology.Prism.onRight p _)).representsIso s.inv
  have e := (o.via _ 0 1).natural_arrowUnit v
  rw [o.transport_constant, one_mul] at e
  erw [pull_color o d, pull_color o d] at e
  unfold f
  erw [pull_color o d, pull_color o d]
  exact e

lemma liftsPointwiseComparison_iso (m : TanglePath a) (k n : ObjectFamily a)
    (j : (p : P) → ObjectPath (k.get p) (n.get p))
    (e : ∀ p (t : Topology.Prism.interval), m.get (Topology.Prism.pair p t) = (j p).curve t.val) :
    LiftsPointwiseComparison o k n (fun p => ArrowUnit.ofIso (C.iso (j p))) := by
  have g := commute_path o m
  rw [show evalTime m 0 = k from ObjectFamily.ext fun p => (e p 0).trans (j p).start,
      show evalTime m 1 = n from ObjectFamily.ext fun p => (e p 1).trans (j p).finish] at g
  obtain ⟨_, s, h⟩ := g
  exact ⟨_, s, fun p => (h p).trans (o.interval_eq_ofIso (j p) (atParam m p) (e p))⟩

variable {b : Bool → Color (allSignatures h) P}
variable (F : OperationFamily b a)

abbrev leftOperation (y : ObjectFamily (b true)) : SpatialAlgebra.Unary (b false) a :=
  plainOperationFamily (fun p => slotL (F.op p) (y.get p)) (op_plotFilter.mpr
    (((op_plotFilter.mp F.pp).and (act_plotFilter.mp y.pp)).mono fun _ h => slotL_wide h.1 h.2))

abbrev rightOperation (x : ObjectFamily (b false)) : SpatialAlgebra.Unary (b true) a :=
  plainOperationFamily (fun p => slotR (F.op p) (x.get p)) (op_plotFilter.mpr
    (((op_plotFilter.mp F.pp).and (act_plotFilter.mp x.pp)).mono fun _ h => slotR_wide h.1 h.2))

abbrev binaryMapName (x : ObjectFamily (b false)) (y : ObjectFamily (b true)) : ObjectFamily a :=
  (leftOperation F y).apply x

abbrev evaluatedPair (p : P) :
    o.mat (b false) ⊗ o.mat (b true) ⟶ C.homologyCategory (a.signature p) :=
  (o.eval (b false) p ⊗ₘ o.eval (b true) p) ≫ C.binary (F.op p)

lemma evaluatedPairL (p : P) (y : ObjectFamily (b true)) :
    CohomologyCat.factorL _ (Y := o.mat (b true)) y ≫ evaluatedPair o F p =
      o.unary (leftOperation F y) ≫ o.eval a p := by
  rw [evaluatedPair, ← Category.assoc, CohomologyCat.factorL_nat, Category.assoc,
      C.binary_slotL (F.op p), o.eval_unary]
  rfl

lemma evaluatedPairR (p : P) (x : ObjectFamily (b false)) :
    CohomologyCat.factorR (X := o.mat (b false)) x _ ≫ evaluatedPair o F p =
      o.unary (rightOperation F x) ≫ o.eval a p := by
  rw [evaluatedPair, ← Category.assoc, CohomologyCat.factorR_nat, Category.assoc,
      C.binary_slotR (F.op p), o.eval_unary]
  rfl

private lemma binaryMap_exists :
    ∃ f : o.mat (b false) ⊗ o.mat (b true) ⟶ o.mat a,
      f.obj = (fun i => binaryMapName F i.1 i.2) ∧
      (∀ y, CohomologyCat.factorL _ y ≫ f = o.unary (leftOperation F y)) ∧
      (∀ x, CohomologyCat.factorR x _ ≫ f = o.unary (rightOperation F x)) := by

  obtain ⟨f, h, e⟩ := (o.eval_fullyFaithful a P.point).lift_exists (evaluatedPair o F P.point)
    (fun i => binaryMapName F i.1 i.2) (fun _ => rfl)
  refine ⟨f, h, ?_, ?_⟩
  · intro y
    refine (o.eval_fullyFaithful a P.point).cancel (fun i => congrFun h (i, y)) ?_
    rw [Category.assoc, e, evaluatedPairL]
  · intro x
    refine (o.eval_fullyFaithful a P.point).cancel (fun i => congrFun h (x, i)) ?_
    rw [Category.assoc, e, evaluatedPairR]

def binaryMap : o.mat (b false) ⊗ o.mat (b true) ⟶ o.mat a :=
  (binaryMap_exists o F).choose

lemma binaryMap_obj : (binaryMap o F).obj = (fun i => binaryMapName F i.1 i.2) :=
  (binaryMap_exists o F).choose_spec.1

lemma binaryMapL (y) :
    CohomologyCat.factorL _ y ≫ binaryMap o F = o.unary (leftOperation F y) :=
  (binaryMap_exists o F).choose_spec.2.1 y

lemma binaryMapR (x) :
    CohomologyCat.factorR x _ ≫ binaryMap o F = o.unary (rightOperation F x) :=
  (binaryMap_exists o F).choose_spec.2.2 x

lemma binaryMap_eval (p : P) :
    binaryMap o F ≫ o.eval a p =
      (o.eval (b false) p ⊗ₘ o.eval (b true) p) ≫ C.binary (F.op p) := by
  change _ = evaluatedPair o F p
  apply CohomologyCat.slots_ext
  · intro y; rw [evaluatedPairL, ← Category.assoc, binaryMapL]
  · intro x; rw [evaluatedPairR, ← Category.assoc, binaryMapR]

end

open CouponArray (VertexLabel Height PlacementFamily)
open Manifold.Gluing

def heightMap (s : P ⟶ Topology.Prism.interval) (a b : CouponArray.Height P) :
    CouponArray.Height P where
  get p := Interval.slide (a.get p) (b.get p) (s p).val
  pp := by
    open Filter in
      have t : ∀ᶠ w in plotFilter Topology.Prism.interval.s, ∀ x ∈ w.s,
          SmoothGermWithin w.P (vec ℝ) (Subtype.val ∘ w.r) w.s x :=
        plotFilter_iff.mpr (.of_forall fun _ _ h => h.smooth)
    apply (interval_plotFilter P.cell).mpr
    filter_upwards [height_plotFilter a, height_plotFilter b,
        (plotFilter_reindex (Topology.Prism.piecewiseLinear s)).eventually t]
      with w ha hb ht
    exact Interval.slide_family ha hb ht (fun _ _ => (s _).prop)

structure SplitHeights (P : Topology.Prism) where
  l : CouponArray.Height P
  r : CouponArray.Height P
  away : ∀ p, (l.get p).hi ≤ (r.get p).lo

def SplitHeights.get (f : SplitHeights P) (p : P) : OrderedPair :=
  ⟨f.l.get p, f.r.get p, f.away p⟩

def SplitHeights.pull (f : SplitHeights P) (g : Q ⟶ P) : SplitHeights Q :=
  ⟨f.l.pull g, f.r.pull g, fun q => f.away (g q)⟩

def SplitHeights.stationary (P : Topology.Prism) (f : OrderedPair) : SplitHeights P :=
  ⟨PlacementFamily.stationary P f.l, PlacementFamily.stationary P f.r, fun _ => f.le⟩

abbrev SplitHeights.half : SplitHeights P := stationary P .half

def varyingHeights (s : P ⟶ Topology.Prism.interval) (f g : SplitHeights P) : SplitHeights P :=
  ⟨heightMap s f.l g.l, heightMap s f.r g.r,
   fun p => Interval.slide_le (f.away p) (g.away p) _⟩

abbrev side (x y : VertexLabel P) (p : P) :=
  boundaryPair (x.conf p) (y.conf p)

lemma side_pp (x y : VertexLabel P) :
    BoundaryPiecewiseSmooth (side x y) := by
  exact ⟨x.pp, y.pp⟩

def pairColor (x y : VertexLabel P) :=
  ofSignatureFamily .bare P _ (side_pp x y).signature

abbrev TangleFamily (x y : VertexLabel P) := ObjectFamily (pairColor x y)

def identityFamily (x : VertexLabel P) : TangleFamily x x :=
  ⟨fun p => DiskEnhancement.idle (x.conf p), (ExtendedDecorationPiecewiseSmooth.through x.pp).act⟩

def joins (x y z : VertexLabel P) (i : Bool) :=
  ofSignatureFamily .bare P _ (c := fun p => inputs (side x y p) (side y z p) i)
    (by cases i
        · exact (side_pp x y).signature
        · exact (side_pp y z).signature)

variable [IntervalOperations]

def reparametrize (x y : VertexLabel P) (g : CouponArray.Height P) :
    SpatialAlgebra.Unary (pairColor x y) (pairColor x y) :=
  plainOperationFamily (fun p => rescaleOp (side x y p) (g.get p)) (by
    apply op_plotFilter.mpr
    filter_upwards [boundary_plotFilter.mp (side_pp x y), height_plotFilter g] with r e h
    exact rescaleFamily r.cp e h)

def familyStackOperation (x y z : VertexLabel P) (f : SplitHeights P) :
    OperationFamily (joins x y z) (pairColor x z) :=
  plainOperationFamily
    (fun p => joinOp (e := side x y p) (d := side y z p) rfl (f.get p)) (by
      apply op_plotFilter.mpr
      filter_upwards [boundary_plotFilter.mp (side_pp x y), boundary_plotFilter.mp (side_pp y z),
        height_plotFilter f.l, height_plotFilter f.r] with r e d l t
      exact joinFamily _ r.cp e d ⟨l, t⟩)

variable {x y z w : VertexLabel P}

def stackTangleFamily (a : TangleFamily x y) (b : TangleFamily y z) (f : SplitHeights P) :
    TangleFamily x z :=
  binaryMapName (familyStackOperation x y z f) a b

def reparametrizeTangleFamily (a : TangleFamily x y) (g : CouponArray.Height P) :
    TangleFamily x y :=
  (reparametrize x y g).apply a

def reparametrizationHomotopy (a : TangleFamily x y) (l r : CouponArray.Height P) :
    TanglePath (pairColor x y) :=
  let s := Topology.Prism.fst P Topology.Prism.interval
  reparametrizeTangleFamily (x := x.pull s) (y := y.pull s) (a.pull s)
    (heightMap (Topology.Prism.snd ..) (l.pull s) (r.pull s))

def stackingHomotopy (a : TangleFamily x y) (b : TangleFamily y z) (l r : SplitHeights P) :
    TanglePath (pairColor x z) :=
  let s := Topology.Prism.fst P Topology.Prism.interval
  stackTangleFamily (x := x.pull s) (y := y.pull s) (z := z.pull s) (a.pull s) (b.pull s)
    (varyingHeights (Topology.Prism.snd ..) (l.pull s) (r.pull s))

variable {C : CylinderAlgebra .bare} (o : PrismExtension C)

lemma commute_phase (a : TangleFamily x y) (b : TangleFamily y z) (l r : SplitHeights P) :
    LiftsPointwiseComparison o (stackTangleFamily a b l) (stackTangleFamily a b r)
      (fun p => phaseTag C (a.get p) (b.get p) (l.get p) (r.get p)) :=
  liftsPointwiseComparison_iso o (stackingHomotopy a b l r) (stackTangleFamily a b l) (stackTangleFamily a b r)
    (fun p => concatPath (a.get p) (b.get p) rfl (l.get p) (r.get p))
    (fun _ _ => rfl)

lemma commute_left (a : TangleFamily x y) :
    LiftsPointwiseComparison o (stackTangleFamily (identityFamily x) a .half) a
      (fun p => leftTag C (a.get p)) :=
  liftsPointwiseComparison_iso o (reparametrizationHomotopy a SplitHeights.half.r 1)
    (stackTangleFamily (identityFamily x) a .half) a
    (fun p => unitorL (a.get p)) (fun _ _ => rfl)

lemma commute_right (a : TangleFamily x y) :
    LiftsPointwiseComparison o (stackTangleFamily a (identityFamily y) .half) a
      (fun p => rightTag C (a.get p)) :=
  liftsPointwiseComparison_iso o (reparametrizationHomotopy a SplitHeights.half.l 1)
    (stackTangleFamily a (identityFamily y) .half) a
    (fun p => unitorR (a.get p)) (fun _ _ => rfl)

lemma commute_assoc (a : TangleFamily x y) (b : TangleFamily y z) (c : TangleFamily z w) :
    LiftsPointwiseComparison o (stackTangleFamily (stackTangleFamily a b .half) c .half)
      (stackTangleFamily a (stackTangleFamily b c .half) .half)
      (fun p => assocTag C (a.get p) (b.get p) (c.get p)) := by
  let mid := stackTangleFamily a (stackTangleFamily b c .half) (.stationary P .early)
  have l := liftsPointwiseComparison_iso o
    (stackingHomotopy (stackTangleFamily a b .half) c .half (.stationary P .late))
    (stackTangleFamily (stackTangleFamily a b .half) c .half) mid
    (fun p => associateFirst (a.get p) (b.get p) (c.get p) rfl rfl)
    (fun _ _ => rfl)
  have r := liftsPointwiseComparison_iso o
    (stackingHomotopy a (stackTangleFamily b c .half) (.stationary P .early) .half)
    mid (stackTangleFamily a (stackTangleFamily b c .half) .half)
    (fun p => associateLast (a.get p) (b.get p) (c.get p) rfl rfl)
    (fun _ _ => rfl)
  obtain ⟨_, s, t⟩ := l.trans r
  exact ⟨_, s, fun p => (t p).trans (ofIso_trans ..).symm⟩

abbrev familyCell (x y : VertexLabel P) := o.mat (pairColor x y)

abbrev ev (p : P) (x y : VertexLabel P) : familyCell o x y ⟶ fiber C (x.conf p) (y.conf p) :=
  o.eval (pairColor x y) p

omit [IntervalOperations] in
lemma ev_ff (p : P) (x y : VertexLabel P) :
    CohomologyCat.QuasiFullyFaithful (ev o p x y) := o.eval_fullyFaithful (pairColor x y) p

def stackFamilies (x y z : VertexLabel P) (f : SplitHeights P) :
    familyCell o x y ⊗ familyCell o y z ⟶ familyCell o x z :=
  (HomologyFunctor.over (binaryMap o (familyStackOperation x y z f))
    (fun t => stackTangleFamily t.1 t.2 f) (congrFun (binaryMap_obj o _))).hom

lemma stackFamilies_binaryMap (x y z : VertexLabel P) (f : SplitHeights P) :
    stackFamilies o x y z f = binaryMap o (familyStackOperation x y z f) :=
      HomologyFunctor.over_hom ..

lemma stackFamilies_ev (p : P) (x y z : VertexLabel P) (f : SplitHeights P) :
    stackFamilies o x y z f ≫ ev o p x z =
      (ev o p x y ⊗ₘ ev o p y z) ≫ compose C _ _ _ (f.get p) := by
  rw [stackFamilies_binaryMap]
  exact binaryMap_eval o (familyStackOperation x y z f) p

abbrev phaseFamilySystem (a : TangleFamily x y) (b : TangleFamily y z) (l r : SplitHeights P) :=
  (commute_phase o a b l r).choose

lemma ev_phase (p : P) (a : TangleFamily x y) (b : TangleFamily y z) (l r : SplitHeights P) :
    (ev o p x z).arrowUnit (phaseFamilySystem o a b l r) =
      phaseTag C (a.get p) (b.get p) (l.get p) (r.get p) :=
  (commute_phase o a b l r).choose_spec.2 p

lemma stackFamilies_via (x y z : VertexLabel P) (l r : SplitHeights P) :
    CohomologyCat.Comparison (stackFamilies o x y z l) (stackFamilies o x y z r)
      (fun i => phaseFamilySystem o i.1 i.2 l r) := by
  apply (ev_ff o P.point x z).comparison
  · exact fun i => (commute_phase o i.1 i.2 l r).choose_spec.1
  rw [stackFamilies_ev, stackFamilies_ev]
  exact ((compose_via ..).pre _).congr fun i =>
    (ev_phase o P.point i.1 i.2 l r).symm

def familySystem (P : Topology.Prism) : CompositionSystem (VertexLabel P) where
  cell := familyCell o
  mul x y z := stackFamilies o x y z .half
  assoc a b c := (commute_assoc o a b c).choose
  assoc_via x y z w := by
    apply (ev_ff o P.point x w).comparison
    · exact fun i => (commute_assoc o i.1.1 i.1.2 i.2).choose_spec.1
    simp only [Category.assoc, stackFamilies_ev]
    rw [← Category.assoc, tensorHom_comp_tensorHom, stackFamilies_ev, id_comp,
      ← Category.assoc (𝟙 _ ⊗ₘ _), tensorHom_comp_tensorHom, id_comp, stackFamilies_ev]
    let f := ev o P.point x y
    let g := ev o P.point y z
    let k := ev o P.point z w
    have v := ((point C).assoc_via ..).pre ((f ⊗ₘ g) ⊗ₘ k)

    erw [← Category.assoc, tensorHom_comp_tensorHom, comp_id, associator_naturality_assoc,
      ← Category.assoc (f ⊗ₘ (_ ⊗ₘ _)), tensorHom_comp_tensorHom, comp_id] at v
    exact v.congr fun i => ((commute_assoc o i.1.1 i.1.2 i.2).choose_spec.2 P.point).symm

def familyUnits (P : Topology.Prism) : (familySystem o P).UnitConstraints where
  unit := identityFamily
  left a := (commute_left o a).choose
  right a := (commute_right o a).choose
  left_via x y := by
    change CohomologyCat.Comparison (_ ≫ stackFamilies o x x y .half) _ _
    apply (ev_ff o P.point x y).comparison
    · exact fun i => (commute_left o i).choose_spec.1
    rw [Category.assoc, stackFamilies_ev, ← Category.assoc, CohomologyCat.factorR_nat,
        Category.assoc,
      id_comp, ← comp_id (ev o P.point x y)]
    erw [Category.assoc, id_comp]
    exact ((left_via ..).pre _).congr fun i =>
      ((commute_left o i).choose_spec.2 P.point).symm
  right_via x y := by
    change CohomologyCat.Comparison (_ ≫ stackFamilies o x y y .half) _ _
    apply (ev_ff o P.point x y).comparison
    · exact fun i => (commute_right o i).choose_spec.1
    rw [Category.assoc, stackFamilies_ev, ← Category.assoc, CohomologyCat.factorL_nat,
        Category.assoc,
      id_comp, ← comp_id (ev o P.point x y)]
    erw [Category.assoc, id_comp]
    exact ((right_via ..).pre _).congr fun i =>
      ((commute_right o i).choose_spec.2 P.point).symm

abbrev evalBoundary (p : P) (x : VertexLabel P) : FrameRow := x.conf p

def evalMap (p : P) : (familySystem o P).Map (point C) (evalBoundary p) where
  cell := ev o p
  mul x y z := stackFamilies_ev o p x y z .half
  assoc a b c := (commute_assoc o a b c).choose_spec.2 p

lemma evalMap_fullyFaithful (p : P) : (evalMap o p).FullyFaithful :=
  fun x y => o.dk (pairColor x y) p

lemma evalMap_preserves (p : P) :
    (evalMap o p).Preserves (familyUnits o P) (pointUnits C) :=
  ⟨fun _ => rfl,
    fun a => (commute_left o a).choose_spec.2 p,
    fun a => (commute_right o a).choose_spec.2 p⟩

lemma familyCell_ext {Z : CohomologyCat} {f g : Z ⟶ (familySystem o P).cell x y}
    (h : ∀ p, f ≫ (evalMap o p).cell x y = g ≫ (evalMap o p).cell x y) : f = g :=
  (evalMap_fullyFaithful o P.point x y).qff.cancel
    (fun i => ObjectFamily.ext fun p => congrArg (fun k => k.obj i) (h p)) (h P.point)

section
variable {I : Type*} {L : CompositionSystem I} {U : L.UnitConstraints} {f : I → VertexLabel P}
variable (g : ∀ x y, L.cell x y ⟶ (familySystem o P).cell (f x) (f y))
variable (G : ∀ p, L.Map (point C) (fun x => evalBoundary p (f x)))
variable (e : ∀ p x y, g x y ≫ (evalMap o p).cell _ _ = (G p).cell x y)
include e

lemma inducedMap_mul (x y z : I) :
    L.mul x y z ≫ g x z =
      (g x y ⊗ₘ g y z) ≫ (familySystem o P).mul (f x) (f y) (f z) := by
  apply familyCell_ext
  intro p
  rw [Category.assoc, e, (G p).mul, Category.assoc, (evalMap o p).mul,
      ← Category.assoc, tensorHom_comp_tensorHom, e, e]

lemma inducedMap_stack {x y z : I} (a : L.Label x y) (b : L.Label y z) :
    (g x z).obj (L.stack a b) = (familySystem o P).stack ((g x y).obj a) ((g y z).obj b) :=
  congrArg (fun k => k.obj (a, b)) (inducedMap_mul o g G e x y z)

def inducedMap : L.Map (familySystem o P) f where
  cell := g
  mul := inducedMap_mul o g G e
  assoc {x y z w} a b c := by
    apply (evalMap_fullyFaithful o P.point ..).qff.arrowUnit_inj
      ((g x w).representsIso (L.assoc_says a b c))
    · simp only [inducedMap_stack o g G e]
      exact (familySystem o P).assoc_says ..
    rw [← CohomologyCat.comp_arrowUnit, e, (G _).assoc, (evalMap o P.point).assoc, ← e, ← e, ← e]
    rfl

end

abbrev pullBoundary (r : Q ⟶ P) (x : VertexLabel P) :=
  x.pull r

def baseChange (r : Q ⟶ P) :
    (familySystem o P).Map (familySystem o Q) (pullBoundary r) :=
  inducedMap o (fun x y => o.pull (pairColor x y) r) (fun p => evalMap o (r p))
    (fun p x y => o.eval_pull (pairColor x y) r p)

omit [IntervalOperations] in section

def includeConstant (P : Topology.Prism) (x y : FrameRow) :
    fiber C x y ⟶ familyCell o (VertexLabel.stationary P x) (VertexLabel.stationary P y) :=
  let x' := VertexLabel.stationary Topology.Prism.unit x
  let y' := VertexLabel.stationary Topology.Prism.unit y
  letI : IsIso (ev o Topology.Prism.unit.point x' y') := o.iso _ _
  inv (ev o Topology.Prism.unit.point x' y') ≫
    o.pull (pairColor x' y') (Topology.Prism.const P Topology.Prism.unit.point)

lemma includeConstant_ev (p : P) (x y : FrameRow) :
    includeConstant o P x y ≫ ev o p _ _ = 𝟙 (fiber C x y) := by
  unfold includeConstant ev
  erw [Category.assoc, o.eval_pull (pairColor _ _), IsIso.inv_hom_id]

end

def constantMap (P : Topology.Prism) :
    (point C).Map (familySystem o P) (VertexLabel.stationary P) :=
  inducedMap o (includeConstant o P) (fun _ => (point C).identity) (includeConstant_ev o)

lemma constantMap_fullyFaithful (P : Topology.Prism) : (constantMap o P).FullyFaithful :=
  fun x y => (evalMap_fullyFaithful o P.point ..).of_comp_left
    ((includeConstant_ev o P.point x y).symm ▸ CohomologyCat.dk_of_iso (𝟙 (fiber C x y)))

lemma constantBoundary_core (P : Topology.Prism) :
    (familyUnits o P).EssentiallySurjective (VertexLabel.stationary P) :=
  fun x => ⟨x.conf P.point,
    ((evalMap_preserves o P.point).reach_iff (evalMap_fullyFaithful o P.point)).mpr (.refl _)⟩

/-- Paths to a subset of nodes. -/
def ConnectsTo (P : Topology.Prism) (p q : P) {J : Type*} (s : J → FrameRow) :=
  ∀ x : FrameRow, ∃ (y : VertexLabel P) (j : J), y.conf p = x ∧ y.conf q = s j

lemma connectivity_core {J : Type*} {s : J → FrameRow} {p q : P}
    (h : ConnectsTo P p q s)
    (o : PrismExtension C) : (pointUnits C).EssentiallySurjective s := by
  intro x
  obtain ⟨y, j, rfl, e⟩ := h x
  refine ⟨j, ?_⟩
  rw [← e]
  have r : (familyUnits o P).EquivalentBoundary (VertexLabel.stationary P (y.conf q)) y :=
    ((evalMap_preserves o q).reach_iff (evalMap_fullyFaithful o q)).mpr (.refl _)
  exact (evalMap_preserves o p).reach r

end

end OAI.Geometry.Skein.DiskEnhancement
