import OAI.Geometry.Skein.Cylinder.BasicOperations
import OAI.Geometry.Skein.DiskComposition
import OAI.Geometry.Skein.SpatialAlgebra.ActionOnObjects

/-!
Horizontal juxtaposition commutes with vertical stacking on four inputs via the middle tensor swap.
-/

/-! Simultaneous binary operations. Interchange between vertical and horizontal half-stacks on
pairs. -/

namespace OAI.Geometry.Skein.DiskEnhancement

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.DG
open _root_.CategoryTheory Category MonoidalCategory

namespace Inspection

universe w v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
variable {X Y Z : C}

abbrev Test (X : C) := ∀ F : LaxLabels.{v} C, F.obj X → Prop

def pair (p : Test X) (q : Test Y) : Test (X ⊗ Y) :=
  fun F t => ∃ x y, p F x ∧ q F y ∧ F.pair x y = t

def Enough (p : Test X) : Prop :=
  ∃ (I : Type) (_ : Finite I) (B : I → C),
    ∀ (J : Type) {D : J → C} (R : IndexedTensor D) (r : I ↪ J), (∀ i, D (r i) = B i) →
    ∃ q : SupportedMap R.diagram X, q.support ⊆ Set.range r ∧ IsIso q.map ∧
      ∀ (F : LaxLabels.{v} C) a, p F (q.eval a)

lemma all : Enough (X := X) (fun _ _ => True) := by
  refine ⟨Unit, inferInstance, fun _ => X, fun J D R r e => ?_⟩
  obtain rfl := e ()
  exact ⟨R.var (r ()), by simp, inferInstanceAs (IsIso (R.singletonIso _).hom), by simp⟩

lemma Enough.ext {p : Test X} (hp : Enough p)
    {f g : X ⟶ Y}
    (h : ∀ F x, p F x → F.map f x = F.map g x) : f = g := by
  obtain ⟨I, _, B, t⟩ := hp
  obtain ⟨q, _, _, u⟩ := t _ (IndexedTensor.choose B) (.refl _) (fun _ => rfl)
  rw [← cancel_epi q.map]
  apply SubsetDiagram.ext_eval
  intro F a
  rw [F.map_comp, F.map_comp]
  exact h F _ (u F a)

lemma Enough.pair {p : Test X} {q : Test Y} (hp : Enough p) (hq : Enough q) :
    Enough (pair p q) := by
  obtain ⟨I, _, A, v⟩ := hp
  obtain ⟨J, _, B, w⟩ := hq
  classical
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  refine ⟨I ⊕ J, inferInstance, Sum.elim A B, fun K D R r e => ?_⟩
  obtain ⟨s, a, _, g⟩ := v K R ⟨fun i => r (.inl i), fun _ _ h => Sum.inl.inj (r.injective h)⟩
    (fun i => e (.inl i))
  obtain ⟨t, b, _, f⟩ := w K R ⟨fun i => r (.inr i), fun _ _ h => Sum.inr.inj (r.injective h)⟩
    (fun i => e (.inr i))
  have d : Disjoint s.support t.support := by
    rw [Set.disjoint_left]
    intro k hs ht
    obtain ⟨i, rfl⟩ := a hs
    obtain ⟨j, h⟩ := b ht
    cases r.injective h
  refine ⟨s.pair t d, Set.union_subset (a.trans ?_) (b.trans ?_), ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩; exact ⟨_, rfl⟩
  · rintro _ ⟨i, rfl⟩; exact ⟨_, rfl⟩
  · dsimp only [SupportedMap.pair, SupportedMap.pairAt]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ (R.strong _) _
  intro F x
  exact ⟨_, _, g F x, f F x, (SupportedMap.pair_eval ..).symm⟩

end Inspection

universe w v u
section
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
variable (A B X Y : C)

def middleSwap :
    (A ⊗ B) ⊗ (X ⊗ Y) ⟶ (A ⊗ X) ⊗ (B ⊗ Y) :=
  (α_ _ _ _).hom ≫
    (𝟙 _ ⊗ₘ ((α_ _ _ _).inv ≫ ((β_ _ _).hom ⊗ₘ 𝟙 _) ≫ (α_ _ _ _).hom)) ≫
    (α_ _ _ _).inv

instance : IsIso (middleSwap A B X Y) := by unfold middleSwap; infer_instance

variable {A B X Y}

lemma map_middleSwap (F : LaxLabels.{w} C) (a : F.obj A) (b : F.obj B) (x : F.obj X) (y : F.obj Y) :
    F.map (middleSwap A B X Y) (F.pair (F.pair a b) (F.pair x y)) =
      F.pair (F.pair a x) (F.pair b y) := by
  simp only [middleSwap, F.map_comp]
  simp

open Inspection in
lemma four_ext {Z : C} {f g : (A ⊗ B) ⊗ (X ⊗ Y) ⟶ Z}
    (h : ∀ (F : LaxLabels.{v} C) a b x y,
      F.map f (F.pair (F.pair a b) (F.pair x y)) = F.map g (F.pair (F.pair a b) (F.pair x y))) :
    f = g := by

  apply ((all.pair all).pair (all.pair all)).ext
  rintro _ _ ⟨_, _, ⟨_, _, _, _, rfl⟩, ⟨_, _, _, _, rfl⟩, rfl⟩
  exact h ..

lemma middleSwap_natural {A' B' X' Y' : C} (f : A ⟶ A') (g : B ⟶ B')
    (h : X ⟶ X') (k : Y ⟶ Y') :
    ((f ⊗ₘ g) ⊗ₘ (h ⊗ₘ k)) ≫ middleSwap .. = middleSwap A B X Y ≫ ((f ⊗ₘ h) ⊗ₘ (g ⊗ₘ k)) := by
  apply four_ext; intros; simp [map_middleSwap]

/-- Two parallel binary operations. -/
def tensorCompose {D E : C} (f : A ⊗ B ⟶ D) (g : X ⊗ Y ⟶ E) :
    (A ⊗ X) ⊗ (B ⊗ Y) ⟶ D ⊗ E :=
  middleSwap A X B Y ≫ (f ⊗ₘ g)

lemma map_tensorCompose {D E : C} (f : A ⊗ B ⟶ D) (g : X ⊗ Y ⟶ E)
    (F : LaxLabels.{w} C) (a : F.obj A) (x : F.obj X) (b : F.obj B) (y : F.obj Y) :
    F.map (tensorCompose f g) (F.pair (F.pair a x) (F.pair b y)) =
      F.pair (F.map f (F.pair a b)) (F.map g (F.pair x y)) := by
  simp [tensorCompose, map_middleSwap]

end

lemma tensorCompose_compatibleMap {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C]
    {A B D X Y Z A' B' D' X' Y' Z' : C} {f : A ⊗ B ⟶ D} {g : X ⊗ Y ⟶ Z}
    {f' : A' ⊗ B' ⟶ D'} {g' : X' ⊗ Y' ⟶ Z'}
    {a : A ⟶ A'} {b : B ⟶ B'} {d : D ⟶ D'}
    {x : X ⟶ X'} {y : Y ⟶ Y'} {z : Z ⟶ Z'}
    (h : f ≫ d = (a ⊗ₘ b) ≫ f') (k : g ≫ z = (x ⊗ₘ y) ≫ g') :
    tensorCompose f g ≫ (d ⊗ₘ z) = ((a ⊗ₘ x) ⊗ₘ (b ⊗ₘ y)) ≫ tensorCompose f' g' := by
  rw [tensorCompose, Category.assoc, tensorHom_comp_tensorHom, h, k, ← tensorHom_comp_tensorHom,
    ← Category.assoc, ← middleSwap_natural, Category.assoc, tensorCompose]

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open EnhancedSewing FramedFamily PhasedTangle Cylinder CylinderReparam CylinderMovie
open SpatialAlgebra TangleCategory

namespace Words

variable {I : Type} {M : Bool → Manifold.Collars.CollaredPiece 2}
    {b : ∀ i, Background .bare (M i)} {Z : Manifold.Collars.CollaredPiece 2}
      {c : Background .bare Z}
    {d : I → Color (allSignatures .bare) Topology.Prism.unit}

abbrev args (n : Operation d (vertex (b false))) (m : Operation d (vertex (b true))) :
    ∀ i, Operation d (vertex (b i)) :=
  PhasedTangle.both n m

lemma disjointInputs {n : Operation d (vertex (b false))} {m : Operation d (vertex (b true))}
    (h : Disjoint n.used m.used) : DisjointUses (args n m) := by
  rintro (_|_) (_|_) i x y
  · rfl
  · exact (Set.disjoint_left.mp h x y).elim
  · exact (Set.disjoint_left.mp h y x).elim
  · rfl

variable (f : Insertion b c) (n : Operation d (vertex (b false)))
  (m : Operation d (vertex (b true)))
    (h : Disjoint n.used m.used)

def pair (f : Insertion b c) (n : Operation d (vertex (b false)))
    (m : Operation d (vertex (b true)))
    (h : Disjoint n.used m.used) : Operation d (vertex c) :=
  (binaryAtVertex f).useOperations (args n m) (disjointInputs h)

lemma used : (Words.pair f n m h).used = n.used ∪ m.used := by
  ext i
  exact Bool.exists_bool

variable {E : Manifold.Collars.CollaredPiece 2} {z : Background .bare E}

def read (p : Topology.Prism.unit) (x : ∀ i, DecoratedTangle ((d i).signature p))
    (w : Operation d (vertex z)) : DecoratedTangle z :=
  (w.op p).insert (fun i => x i.val)

lemma read_pair (p : Topology.Prism.unit) (x : ∀ i, DecoratedTangle ((d i).signature p)) :
    read p x (Words.pair f n m h) = applyBinary f (read p x n) (read p x m) :=
  congrArg f.insert (funext (by rintro (_|_) <;> rfl))

def wire (i : I) (w : Operation d (vertex z)) (e : Emb _ (d i).i (vertex z).i) : Prop :=
  ∃ u : i ∈ w.used, ∀ p, (w.leg p u).embedding = e

lemma wireL {i : I} {e} (a : wire i n e) :
    wire i (Words.pair f n m h) (e.comp (f.placements false)) := by
  obtain ⟨u, k⟩ := a
  refine ⟨⟨false, u⟩, fun p => ?_⟩
  exact (congrArg Leg.embedding ((binaryAtVertex f).leg_useOperations (args n m)
        (disjointInputs h) p false u)).trans
    (congrArg (fun v => v.comp (f.placements false)) (k p))

lemma wireR {i : I} {e} (a : wire i m e) :
    wire i (Words.pair f n m h) (e.comp (f.placements true)) := by
  obtain ⟨u, k⟩ := a
  refine ⟨⟨true, u⟩, fun p => ?_⟩
  exact (congrArg Leg.embedding ((binaryAtVertex f).leg_useOperations (args n m)
        (disjointInputs h) p true u)).trans
    (congrArg (fun v => v.comp (f.placements true)) (k p))

def SharesInput (i : I) (u v : Operation d (vertex z)) : Prop :=
  ∃ e, wire i u e ∧ wire i v e

lemma match_wire {i : I} {u v : Operation d (vertex z)}
    {a b} (x : wire i u a) (y : wire i v b) (e : a.f = b.f) :
    SharesInput i u v :=
  ⟨b, Manifold.Collars.OrientedEmbedding.ext_fun e ▸ x, y⟩

lemma ext {u v : Operation d (vertex z)}
    (say : ∀ p x, read p x u = read p x v)
    (legs : ∀ i, SharesInput i u v) : u = v := by
  have all (i) : i ∈ u.used ∧ i ∈ v.used :=
    let ⟨_, ⟨a, _⟩, b, _⟩ := legs i; ⟨a, b⟩
  have eq : ∀ p a b,
      (∀ i h k, a ⟨i, h⟩ = b ⟨i, k⟩) → (u.op p).insert a = (v.op p).insert b := by
    intro p a b g
    exact (say p (fun i => a ⟨i, (all i).1⟩)).trans
      (congrArg _ (funext fun _ => g ..))
  refine Operation.ext_coord (Set.ext fun i => iff_of_true (all i).1 (all i).2) ?_ eq ?_
  · intro p a b g
    refine ((u.op p).underlying_insert (fun i => unphasedDecoratedTangle _ (a i))).symm.trans ?_
    rw [eq p _ (fun i => unphasedDecoratedTangle _ (b i)) (fun i h k => congrArg _ (g i h k)),
        Insertion.underlying_insert]
    rfl
  intro p i h k
  obtain ⟨_, ⟨_, a⟩, _, b⟩ := legs i
  exact ⟨(a p).trans (b p).symm,
    (congrFun (u.op p).gauges_one ⟨i, h⟩).trans (congrFun (v.op p).gauges_one ⟨i, k⟩).symm, rfl⟩

abbrev actualCategory (F : GlobalDiagram .bare) (c : Background .bare Z) := (actual F c).indexed

abbrev lift (F : GlobalDiagram .bare) (c : Background .bare Z) :
    actualCategory F c ⟶ (SpatialAlgebra.fiber F (vertex c)).indexed :=
  MarkedDG.strict (toVertexFiber F c)

variable {F : GlobalDiagram .bare} [Finite I] {s : IsLocal F} {k : LaxLabels.{w} MarkedDG}
    {a : ∀ i, k.obj (s.algebra.cat (d i))}

def RepresentsValue (s : IsLocal F) (k : LaxLabels.{w} MarkedDG)
    (a : ∀ i, k.obj (s.algebra.cat (d i)))
    (u : Operation d (vertex z)) (x : k.obj (actualCategory F z)) : Prop :=
  k.map (lift F z) x = (s.algebra.partialAction u).evalLabels k a

lemma RepresentsValue.pair {x y} (r : RepresentsValue s k a n x) (w : RepresentsValue s k a m y) :
    RepresentsValue s k a (Words.pair f n m h) (k.map (s.pair f) (k.pair x y)) := by
  unfold RepresentsValue
  rw [← k.map_comp, s.pair_enter f, k.map_comp, k.map_tensor,
    show k.map (lift F (b false)) x = _ from r,
    show k.map (lift F (b true)) y = _ from w, ← s.binaryAction]
  rw [Words.pair, Algebra.partialAction_useOperations, Algebra.binaryAction, Multimap.binary_eval]
  simp only [SupportedMap.evalLabels, Multimap.substituteSupported_eval]
  congr 1
  funext i
  cases i <;> rfl

lemma RepresentsValue.eq {u v : Operation d (vertex z)} {x y}
    (r : RepresentsValue s k a u x) (w : RepresentsValue s k a v y) (e : u = v) : x = y :=
  k.map_injective (lift F z) (by cases e; exact Eq.trans r (Eq.symm w))

variable {σ : I → Background .bare E}

abbrev pin (σ : I → Background .bare E) (i) :=
  Operation.var (fun i => vertex (σ i)) i

omit [Finite I] in
lemma wire_pin (σ : I → Background .bare E) (i : I) :
    wire i (pin σ i) (.refl _) := ⟨rfl, fun _ => rfl⟩

lemma representsValue_pin (s : IsLocal F) (k : LaxLabels.{w} MarkedDG)
    (x : ∀ i, k.obj (actualCategory F (σ i))) (i) :
    RepresentsValue s k (fun j => k.map (lift F (σ j)) (x j)) (pin σ i) (x i) := by
  unfold RepresentsValue pin
  rw [Algebra.partialAction_var]
  rw [SupportedMap.evalLabels, IndexedTensor.input_var]

end Words

abbrev SplitPlacement :=
  SplitPlace Manifold.Collars.planeDisk Manifold.Collars.planeDisk Manifold.Collars.planeDisk

abbrev mergedBoundary (T : TangleOperations) (e : SplitPlacement) (x : FrameRow × FrameRow) :
    FrameRow :=
  T.union e x.1 x.2

abbrev besideOperation (T : TangleOperations) (e : SplitPlacement) (x y : FrameRow × FrameRow) :=
  ordinaryBinary (T.beside e x.1 y.1 x.2 y.2)

abbrev beside (T : TangleOperations) (e : SplitPlacement) (x y : FrameRow × FrameRow)
    (a : DiskEnhancement.Tangle x.1 y.1) (b : DiskEnhancement.Tangle x.2 y.2) :
    DiskEnhancement.Tangle (mergedBoundary T e x) (mergedBoundary T e y) :=
  applyBinary (besideOperation T e x y) a b

abbrev stackOperation (T : TangleOperations) (x y z : FrameRow) := ordinaryBinary (T.stack x y z)

abbrev stack (T : TangleOperations) (x y z : FrameRow) (a : DiskEnhancement.Tangle x y)
    (b : DiskEnhancement.Tangle y z) :
    DiskEnhancement.Tangle x z := applyBinary (stackOperation T x y z) a b

def pushAlongPlace (f : Manifold.Collars.OrientedEmbedding Manifold.Collars.planeDisk
      Manifold.Collars.planeDisk) :
    Field (infiniteCylinder Manifold.Collars.planeDisk) →+ Field
      (infiniteCylinder Manifold.Collars.planeDisk) :=
  (Rect.mk f 1).push

lemma beside_mix (e : SplitPlacement) (x y : FrameRow × FrameRow)
    (a : DiskEnhancement.Tangle x.1 y.1) (b : DiskEnhancement.Tangle x.2 y.2) :
    beside cylinderOperations e x y a b =
      applyBinary ((DisjointPlacements.split e).op (BasicOperations.splitLegs x.1 y.1 x.2 y.2)) a
        b := by
  erw [← cylinderOperations_beside]
  rfl

lemma beside_charge (T : TangleOperations) (e : SplitPlacement) (x y : FrameRow × FrameRow)
    (a : DiskEnhancement.Tangle x.1 y.1) (b : DiskEnhancement.Tangle x.2 y.2) :
    defect (beside T e x y a b) =
      pushAlongPlace e.l (defect a) + pushAlongPlace e.r (defect b) := by
  rw [cylinderOperations_unique T cylinderOperations, beside_mix]
  dsimp only [applyBinary, defect]
  erw [((DisjointPlacements.split e).realizes _).act]
  rw [Cylinder.glueMarks, zero_add, finsum_eq_sum_of_fintype, Fintype.sum_bool]

  exact (add_sub_cancel_left ..).trans (add_comm _ _)

lemma pushMark_pushAlongPlace (g : Interval) (f : Manifold.Collars.OrientedEmbedding
      Manifold.Collars.planeDisk Manifold.Collars.planeDisk)
    (u : Field (infiniteCylinder Manifold.Collars.planeDisk)) :
    g.pushMark (pushAlongPlace f u) = pushAlongPlace f (g.pushMark u) := by
  change (ramp Manifold.Collars.planeDisk g).push ((Rect.mk f 1).push u) =
    (Rect.mk f 1).push ((ramp Manifold.Collars.planeDisk g).push u)
  rw [← Rect.push_seq, ← Rect.push_seq]
  dsimp only [ramp, Rect.seq]
  rw [mul_one, one_mul]
  rfl

lemma stack_charge (T : TangleOperations) (x y z : FrameRow) (a : DiskEnhancement.Tangle x y)
    (b : DiskEnhancement.Tangle y z) :
    defect (stack T x y z a b) =
      OrderedPair.half.l.pushMark (defect a) + OrderedPair.half.r.pushMark (defect b) := by
  rw [cylinderOperations_unique T cylinderOperations]
  have eq :
      stack cylinderOperations x y z a b = applyBinary (BasicOperations.stackFamilyOrderedStack x y
          z).op a b := by
    have h : stack cylinderOperations x y z a b =
        applyBinary (BasicOperations.stackFamilyOrderedStack x y z).op.forget a b := by
      erw [← cylinderOperations_stackFamily]
      rfl
    rw [h]
    apply DecoratedTangle.unphased_ext
    unfold applyBinary
    erw [Insertion.underlying_insert, Insertion.underlying_insert]
    apply congrArg (BasicOperations.stackFamilyOrderedStack x y z).op.insertRaw
    funext i
    cases i <;> rfl
  rw [eq]
  unfold applyBinary
  erw [(BasicOperations.stackFamilyOrderedStack x y z).defect]
  rw [finsum_eq_sum_of_fintype, Fintype.sum_bool]
  exact add_comm ..

variable [IntervalOperations] (T : TangleOperations)

abbrev halfComposition (x y z : FrameRow) :=
  joinOp (e := boundaryPair x y) (d := boundaryPair y z) rfl .half

abbrev stackAtHalf (x y z : FrameRow) (a : DiskEnhancement.Tangle x y)
    (b : DiskEnhancement.Tangle y z) :
    DiskEnhancement.Tangle x z :=
  applyBinary (halfComposition x y z) a b

lemma half_charge (x y z : FrameRow) (a : DiskEnhancement.Tangle x y)
    (b : DiskEnhancement.Tangle y z) :
    defect (stackAtHalf x y z a b) =
      OrderedPair.half.l.pushMark (defect a) + OrderedPair.half.r.pushMark (defect b) :=
  (joinSpec (e := boundaryPair x y) (d := boundaryPair y z) rfl .half).charge a b

lemma half_eq_x (x y z : FrameRow) (a : DiskEnhancement.Tangle x y)
    (b : DiskEnhancement.Tangle y z) :
    stackAtHalf x y z a b = stack T x y z a b :=
  defect_inj ((half_charge ..).trans (stack_charge ..).symm)

lemma half_l (x y z : FrameRow) :
    ((halfComposition x y z).placements false).f = Prod.map id leftHalf :=
  (joinSpec (e := boundaryPair x y) (d := boundaryPair y z) rfl .half).placeL.trans
    (by rw [half_l_endpoint])

lemma half_r (x y z : FrameRow) :
    ((halfComposition x y z).placements true).f = Prod.map id rightHalf :=
  (joinSpec (e := boundaryPair x y) (d := boundaryPair y z) rfl .half).placeR.trans
    (by rw [half_r_endpoint])

variable (e : SplitPlacement) (x y z : FrameRow × FrameRow)

omit [IntervalOperations] in section

lemma y_l :
    ((besideOperation T e x y).placements false).f = Prod.map e.l.f id :=
  (T.beside_eq e x.1 y.1 x.2 y.2).1

lemma y_r :
    ((besideOperation T e x y).placements true).f = Prod.map e.r.f id :=
  (T.beside_eq e x.1 y.1 x.2 y.2).2.1

end

lemma y_half (a : DiskEnhancement.Tangle x.1 y.1) (b : DiskEnhancement.Tangle x.2 y.2)
    (c : DiskEnhancement.Tangle y.1 z.1) (d : DiskEnhancement.Tangle y.2 z.2) :
    beside T e x z (stackAtHalf _ _ _ a c) (stackAtHalf _ _ _ b d) =
    stackAtHalf _ _ _ (beside T e x y a b) (beside T e y z c d) := by
  apply defect_inj
  rw [beside_charge, half_charge, half_charge, half_charge, beside_charge, beside_charge]
  simp only [map_add, pushMark_pushAlongPlace]
  exact add_add_add_comm ..

variable {F : GlobalDiagram .bare} (s : IsLocal F)

open Words

lemma pair_halfComposition (x y z : FrameRow) :
    s.pair (halfComposition x y z) = s.pair (stackOperation T x y z) := by
  let f := halfComposition x y z
  let g := stackOperation T x y z
  let σ : Bool → Background .bare (Manifold.Collars.planeCylinder) :=
    PhasedTangle.both (boundaryPair x y).signature (boundaryPair y z).signature
  have h : Disjoint (pin σ false).used (pin σ true).used :=
    Set.disjoint_singleton.mpr (by decide : false ≠ true)
  apply Multimap.pair_ext
  intro k a b
  have q := representsValue_pin s k (σ := σ) (PhasedTangle.both a b)
  refine (RepresentsValue.pair f _ _ h (q false) (q true)).eq (RepresentsValue.pair g _ _ h
      (q false) (q true)) ?_
  apply Words.ext
  · intro p u
    erw [read_pair, read_pair]
    exact half_eq_x ..
  · intro i
    cases i
    · exact match_wire (wireL f _ _ h (wire_pin σ false)) (wireL g _ _ h (wire_pin σ false))
        ((half_l ..).trans (T.stack_eq x y z).1.symm)
    · exact match_wire (wireR f _ _ h (wire_pin σ true)) (wireR g _ _ h (wire_pin σ true))
        ((half_r ..).trans (T.stack_eq x y z).2.1.symm)

private abbrev inputSignatures (x y z : FrameRow × FrameRow) :
    Bool × Bool → Background .bare Manifold.Collars.planeCylinder
| (false,false) => (boundaryPair x.1 y.1).signature
| (false,true) => (boundaryPair x.2 y.2).signature
| (true,false) => (boundaryPair y.1 z.1).signature
| (true,true) => (boundaryPair y.2 z.2).signature

private def fourInputs {δ : Bool × Bool → Type*}
    (a : δ (false, false)) (b : δ (false, true)) (c : δ (true, false)) (d : δ (true, true)) :
    ∀ i, δ i
| (false,false) => a
| (false,true) => b
| (true,false) => c
| (true,true) => d

/-- Interchange of a horizontal split with the vertical half-stack. -/
lemma halfComposition_interchange :
    tensorCompose (s.pair (halfComposition x.1 y.1 z.1)) (s.pair (halfComposition x.2 y.2 z.2)) ≫
      s.pair (besideOperation T e x z) =
      (s.pair (besideOperation T e x y) ⊗ₘ s.pair (besideOperation T e y z)) ≫
        s.pair (halfComposition (mergedBoundary T e x) (mergedBoundary T e y)
            (mergedBoundary T e z)) := by
  apply four_ext
  intro k a b c d
  rw [k.map_comp, map_tensorCompose, k.map_comp, k.map_tensor]
  let σ := inputSignatures x y z
  have q := representsValue_pin s k (σ := σ) (fourInputs a b c d)

  let L := halfComposition x.1 y.1 z.1
  let R := halfComposition x.2 y.2 z.2
  let A := besideOperation T e x y
  let B := besideOperation T e y z
  let V := halfComposition (mergedBoundary T e x) (mergedBoundary T e y) (mergedBoundary T e z)
  let H := besideOperation T e x z

  have hL : Disjoint (pin σ (false, false)).used (pin σ (true, false)).used :=
    Set.disjoint_singleton.mpr (by decide : (false, false) ≠ (true, false))
  have tL := RepresentsValue.pair L _ _ hL (q (false, false)) (q (true, false))
  have hR : Disjoint (pin σ (false, true)).used (pin σ (true, true)).used :=
    Set.disjoint_singleton.mpr (by decide : (false, true) ≠ (true, true))
  have tR := RepresentsValue.pair R _ _ hR (q (false, true)) (q (true, true))
  have hA : Disjoint (pin σ (false, false)).used (pin σ (false, true)).used :=
    Set.disjoint_singleton.mpr (by decide : (false, false) ≠ (false, true))
  have tA := RepresentsValue.pair A _ _ hA (q (false, false)) (q (false, true))
  have hB : Disjoint (pin σ (true, false)).used (pin σ (true, true)).used :=
    Set.disjoint_singleton.mpr (by decide : (true, false) ≠ (true, true))
  have tB := RepresentsValue.pair B _ _ hB (q (true, false)) (q (true, true))

  have hH : Disjoint
      (Words.pair L (pin σ (false, false)) (pin σ (true, false)) hL).used
      (Words.pair R (pin σ (false, true)) (pin σ (true, true)) hR).used := by
    rw [Words.used, Words.used]
    change Disjoint ({(false, false)} ∪ {(true, false)} : Set (Bool × Bool))
      ({(false, true)} ∪ {(true, true)})
    simp
  have tH := RepresentsValue.pair H _ _ hH tL tR

  have hV : Disjoint
      (Words.pair A (pin σ (false, false)) (pin σ (false, true)) hA).used
      (Words.pair B (pin σ (true, false)) (pin σ (true, true)) hB).used := by
    rw [Words.used, Words.used]
    change Disjoint ({(false, false)} ∪ {(false, true)} : Set (Bool × Bool))
      ({(true, false)} ∪ {(true, true)})
    simp
  have tV := RepresentsValue.pair V _ _ hV tA tB

  refine tH.eq tV ?_
  apply Words.ext
  · intro p u
    erw [read_pair, read_pair, read_pair, read_pair, read_pair, read_pair]
    exact y_half ..
  · rintro ⟨(_|_),(_|_)⟩

    · refine match_wire
        (wireL H _ _ hH (wireL L _ _ hL (wire_pin σ (false, false))))
        (wireL V _ _ hV (wireL A _ _ hA (wire_pin σ (false, false)))) ?_
      change (H.placements false).f ∘ (L.placements false).f = (V.placements false).f ∘
        (A.placements false).f
      unfold H V L A
      rw [y_l, y_l, half_l, half_l]
      rfl
    · refine match_wire
        (wireR H _ _ hH (wireL R _ _ hR (wire_pin σ (false, true))))
        (wireL V _ _ hV (wireR A _ _ hA (wire_pin σ (false, true)))) ?_
      change (H.placements true).f ∘ (R.placements false).f = (V.placements false).f ∘
        (A.placements true).f
      unfold H V R A
      rw [y_r, y_r, half_l, half_l]
      rfl
    · refine match_wire
        (wireL H _ _ hH (wireR L _ _ hL (wire_pin σ (true, false))))
        (wireR V _ _ hV (wireL B _ _ hB (wire_pin σ (true, false)))) ?_
      change (H.placements false).f ∘ (L.placements true).f = (V.placements true).f ∘
        (B.placements false).f
      unfold H V L B
      rw [y_l, y_l, half_r, half_r]
      rfl
    · refine match_wire
        (wireR H _ _ hH (wireR R _ _ hR (wire_pin σ (true, true))))
        (wireR V _ _ hV (wireR B _ _ hB (wire_pin σ (true, true)))) ?_
      change (H.placements true).f ∘ (R.placements true).f = (V.placements true).f ∘
        (B.placements true).f
      unfold H V R B
      rw [y_r, y_r, half_r, half_r]
      rfl

end

end OAI.Geometry.Skein.DiskEnhancement
