import OAI.Geometry.Skein.CouponArray.BarAlgebra
import OAI.Geometry.Skein.DiskComposition
import OAI.Geometry.Skein.FamiliesOfLabels
import OAI.Geometry.Skein.SpatialAlgebra.CohomologicalTrace

/-!
Vertical composition in a disk action is compared with the enhanced composition at a point.
-/

namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.DG
open _root_.CategoryTheory Category MonoidalCategory

namespace CategoryTheory.DG.SupportedMap

universe w v u

variable {I : Type} {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
variable [Finite I] {X X' : I → C} {Y Y' : C}

def double (q : SupportedMap (IndexedTensor.choose X).diagram Y) {i j}
    (h : DisjointUnion q.support {i} {j}) : X i ⊗ X j ⟶ Y :=
  (((IndexedTensor.choose X).singletonIso i).inv ⊗ₘ ((IndexedTensor.choose X).singletonIso j).inv) ≫
  ((IndexedTensor.choose X).assemble h).hom ≫ q.map

lemma double_evalLabels (q : SupportedMap (IndexedTensor.choose X).diagram Y) {i j}
    (h : DisjointUnion q.support {i} {j}) (F : LaxLabels.{w} C) (a : ∀ i, F.obj (X i)) :
    F.map (q.double h) (F.pair (a i) (a j)) = q.evalLabels F a := by
  let B := IndexedTensor.choose X
  have t (i : I) : F.map (B.singletonIso i).inv (a i) = (B.input a).get {i} := by
    rw [B.get_singleton, B.input_var]
  rw [double, F.map_comp, F.map_tensor, t, t, F.map_comp, IndexedTensor.map_assemble]
  rfl

omit [Finite I] in
lemma eq_univ_of_pair {i j} {s : Set I} (h : DisjointUnion s {i} {j}) (all : ∀ k, k = i ∨ k = j)
    {Z : I → Type*} (x : Z i) (y : Z j) : ∃ a : ∀ k, Z k, a i = x ∧ a j = y := by
  classical
  have d : j ≠ i := fun e => Set.disjoint_left.mp h.disj e (show j ∈ ({j} : Set I) from rfl)
  exact ⟨fun k => if e : k = i then e.symm ▸ x else ((all k).resolve_left e).symm ▸ y,
    by simp, by simp [d]⟩

lemma commSquare_double_iff {q : SupportedMap (IndexedTensor.choose X).diagram Y}
    {q' : SupportedMap (IndexedTensor.choose X').diagram Y'} {i j}
    (h : DisjointUnion q.support {i} {j}) (h' : DisjointUnion q'.support {i} {j})
    (all : ∀ k : I, k = i ∨ k = j)
    {f : ∀ i, X i ⟶ X' i} {g : Y ⟶ Y'} :
    q.CommSquare q' f g ↔ q.double h ≫ g = (f i ⊗ₘ f j) ≫ q'.double h' := by

  constructor
  · intro e
    apply Multimap.pair_ext
    intro F x y
    obtain ⟨a, rfl, rfl⟩ := eq_univ_of_pair (Z := fun i => F.obj (X i)) h all x y
    rw [F.map_comp, F.map_comp, F.map_tensor, q.double_evalLabels, e.evalLabels,
        ← q'.double_evalLabels h']
  · intro e
    apply CommSquare.of_evalLabels
    intro F x
    rw [← q.double_evalLabels h, ← q'.double_evalLabels h', ← F.map_comp, e, F.map_comp,
        F.map_tensor]

end CategoryTheory.DG.SupportedMap

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open OAI.Geometry.Skein.EnhancedSewing OAI.Geometry.Skein.FramedFamily
  OAI.Geometry.Skein.PhasedTangle OAI.Geometry.Skein.Cylinder OAI.Geometry.Skein.CylinderReparam
  OAI.Geometry.Skein.CylinderMovie
open OAI.Geometry.Skein.CouponArray OAI.Geometry.Skein.SpatialAlgebra
universe u

namespace Geometry.Skein.DiskEnhancement

variable {P Q : Topology.Prism}

abbrev Feasible (x y : VertexLabel P) : Prop := (LabelPair.Feasible (x, y))

abbrev familyColor {x y : VertexLabel P} (p : Feasible x y) : EdgeColor P :=
  LabelPair.toColor _ (x, y) p

lemma feasible_comp [IntervalOperations] {x y z : VertexLabel P} (p : Feasible x y)
    (q : Feasible y z) :
    Feasible x z :=
  fun t =>
    let ⟨a⟩ := p t
    let ⟨b⟩ := q t

    ⟨concat (e := boundaryPair (x.conf t) (y.conf t)) (d := boundaryPair (y.conf t) (z.conf t)) a b rfl .half⟩

def stackedOutput {x y : VertexLabel P} (p : Feasible x y) : Layout P (1, 1) where
  frame _ j :=
    ⟨fun t => Fin.cases (motive := fun _ => FrameRow) (x.conf t) (fun _ => y.conf t) j,
      by fin_cases j; exact x.pp; exact y.pp⟩
  feasible := by rintro ⟨i,j⟩; fin_cases j; exact p
  pp _ := LabelPair.pp _

def stackInputs {x y z : VertexLabel P} (p : Feasible x y) (q : Feasible y z) :
    Layout P (1, 2) where
  frame _ j :=
    ⟨fun t => Fin.cases (motive := fun _ => FrameRow) (x.conf t)
        (Fin.cases (motive := fun _ => FrameRow) (y.conf t) (fun _ => z.conf t)) j,
      by fin_cases j; exact x.pp; exact y.pp; exact z.pp⟩
  feasible := by rintro ⟨i,j⟩; fin_cases j; exact p; exact q
  pp _ := LabelPair.pp _

lemma stackInputs_all (a : Layout P (1, 2)) :
    ∃ x y z : VertexLabel P, ∃ p : Feasible x y, ∃ q : Feasible y z, stackInputs p q = a := by
  refine ⟨a.frame 0 0, a.frame 0 1, a.frame 0 2, a.feasible (0, 0), a.feasible (0, 1), ?_⟩
  apply Layout.ext; funext i j
  fin_cases i; fin_cases j <;> rfl

def binarySubdivision (g : OrderedPair) : OrderedTuple (LittleDisks.LittleDisk ℝ) 2 where
  get := Fin.cases g.l (fun _ => g.r)
  ordered := by
    intro i j h
    fin_cases i <;> fin_cases j
    all_goals first | exact g.le | contradiction

def binaryStack (P : Topology.Prism) : BarFamily P (1, 2) (1, 1) :=
  (DisjointTuple.alone 1).hitBar ((binarySubdivision .half).stationary P)

/-- The half-stack as a bar. -/
inductive StackGenerator : ∀ (a b : ArrayIdx), BarFamily Topology.Prism.unit a b → Prop where
| elementary : StackGenerator _ _ (binaryStack Topology.Prism.unit)

lemma both_orderedSystem (k : Cell (1, 2)) : k = (0, 0) ∨ k = (0, 1) := by
  obtain ⟨k, j⟩ := k; fin_cases k; fin_cases j
  exact .inl rfl
  exact .inr rfl

variable [IntervalOperations]

/-- `ArrayAction` reads the half bar correctly on frames. -/
structure StackLayout (v : ArrayAction) : Prop where
  realizesStacking {P : Topology.Prism} {x y z : VertexLabel P} (p : Feasible x y) (q : Feasible y z) :
    v.Acts (binaryStack P) (stackInputs p q) (stackedOutput (feasible_comp p q))

namespace StackLayout

variable {v : ArrayAction} (j : StackLayout v)
variable (A B : BarAlgebra v)
variable {x y z : VertexLabel P} (p : Feasible x y) (q : Feasible y z)

lemma cuts :
    DisjointUnion (A.barAction (j.realizesStacking p q) (0, 0)).support {(0, 0)} {(0, 1)} := by
  rw [A.scope]
  constructor
  · rw [Set.disjoint_singleton]
    decide
  · ext k
    exact iff_of_true (both_orderedSystem k) (DisjointTuple.hit ..)

def half :
    A.cat (familyColor p) ⊗ A.cat (familyColor q) ⟶ A.cat (familyColor (feasible_comp p q)) := by
  have s := (A.barAction (j.realizesStacking p q) (0, 0)).double (j.cuts A p q)
  exact s

lemma half_pull (r : Q ⟶ P) :
    j.half A p q ≫ A.pull (familyColor (feasible_comp p q)) r =
      (A.pull (familyColor p) r ⊗ₘ A.pull (familyColor q) r) ≫
        j.half A (x := x.pull r) (y := y.pull r) (z := z.pull r)
          (p.pull r) (q.pull r) := by
  have h := (SupportedMap.commSquare_double_iff (j.cuts A p q)
    (j.cuts (x := x.pull r) (y := y.pull r) (z := z.pull r) A (p.pull r) (q.pull r)) both_orderedSystem).mp
      (A.pull_barAction (j.realizesStacking p q) r (0, 0))
  exact h

end StackLayout

abbrev constantBoundary (x : FrameRow) : VertexLabel Topology.Prism.unit :=
  VertexLabel.stationary _ x

omit [IntervalOperations] in
lemma constantBoundary_at (x : VertexLabel Topology.Prism.unit) :
    constantBoundary (x.conf Topology.Prism.unit.point) = x :=
  VertexLabel.ext fun t => congrArg x.conf (Topology.Prism.unit_eq _ t)

/-- Feasible pair at a point. -/
abbrev NonemptyFiber (x y : FrameRow) : Prop := Nonempty (Tangle x y)

lemma nonemptyFiberComp {x y z : FrameRow} (p : NonemptyFiber x y) (q : NonemptyFiber y z) :
    NonemptyFiber x z :=
  feasible_comp (x := constantBoundary x) (y := constantBoundary y) (z := constantBoundary z)
    (fun _ => p) (fun _ => q) Topology.Prism.unit.point

omit [IntervalOperations] in section

lemma feasibleOf {x y : FrameRow} (p : NonemptyFiber x y) :
    Feasible (constantBoundary x) (constantBoundary y) :=
  fun _ => p

abbrev pointColor {x y : FrameRow} (p : NonemptyFiber x y) : EdgeColor Topology.Prism.unit :=
  familyColor (feasibleOf p)

lemma pointColor_all (c : EdgeColor Topology.Prism.unit) :
    ∃ x y, ∃ p : NonemptyFiber x y, pointColor p = c := by
  obtain ⟨⟨⟨x, y⟩, f⟩, rfl⟩ := (LabelPair.colorEquiv _ _).surjective c
  obtain ⟨x, rfl⟩ : ∃ x', constantBoundary x' = x := ⟨_, constantBoundary_at _⟩
  obtain ⟨y, rfl⟩ : ∃ y', constantBoundary y' = y := ⟨_, constantBoundary_at _⟩
  exact ⟨x, y, f Topology.Prism.unit.point, rfl⟩

lemma pointColor_inj {x y x' y' : FrameRow} {p : NonemptyFiber x y} {q : NonemptyFiber x' y'}
    (e : pointColor p = pointColor q) : x = x' ∧ y = y' := by
  have k : (constantBoundary x, constantBoundary y) = (constantBoundary x', constantBoundary y') :=
    congrArg Subtype.val
    ((LabelPair.colorEquiv _ _).injective (a₁ := ⟨_, feasibleOf p⟩) (a₂ := ⟨_, feasibleOf q⟩) e)
  exact ⟨congrArg (fun z => z.1.conf Topology.Prism.unit.point) k,
    congrArg (fun z => z.2.conf Topology.Prism.unit.point) k⟩

/-- Set values at all vertex colors via row pairs. -/
lemma assign_pointColor {Z : EdgeColor Topology.Prism.unit → Sort*}
    (z : ∀ x y (p : NonemptyFiber x y), Z (pointColor p)) :
    ∃ f : ∀ c, Z c, ∀ x y p, f (pointColor p) = z x y p := by
  suffices ∀ c, ∃ a : Z c,
      ∀ x y p, pointColor p = c → HEq a (z x y p) by
    choose f h using this
    exact ⟨f, fun _ _ _ => eq_of_heq (h _ _ _ _ rfl)⟩
  intro c
  obtain ⟨x, y, p, rfl⟩ := pointColor_all c
  refine ⟨z x y p, ?_⟩
  intro x' y' q e
  obtain ⟨rfl, rfl⟩ := pointColor_inj e
  rfl

end

namespace StackLayout

variable {v : ArrayAction} (j : StackLayout v)
variable (A B : BarAlgebra v)
variable {x y z : FrameRow}

abbrev stack (p : NonemptyFiber x y) (q : NonemptyFiber y z) :
    A.cat (pointColor p) ⊗ A.cat (pointColor q) ⟶ A.cat (pointColor (nonemptyFiberComp p q)) :=
  j.half A (feasibleOf p) (feasibleOf q)

def Fits (f : ∀ c : EdgeColor Topology.Prism.unit, A.cat c ⟶ B.cat c) : Prop :=
  ∀ x y z (p : NonemptyFiber x y) (q : NonemptyFiber y z),
    j.stack A p q ≫ f _ = (f _ ⊗ₘ f _) ≫ j.stack B p q

lemma fits_iff (f : ∀ c : EdgeColor Topology.Prism.unit, A.cat c ⟶ B.cat c) :
    j.Fits A B f ↔
      ∀ ⦃a b⦄ ⦃g : BarFamily Topology.Prism.unit a b⦄ ⦃l r⦄ (e : v.Acts g l r) (i),
        StackGenerator _ _ g → (A.barAction e i).CommSquare (B.barAction e i)
          (fun k => f (l.edgeColor k)) (f (r.edgeColor i)) := by
  constructor
  · intro h a b g l r e i u
    cases u
    obtain ⟨x, y, z, p, q, rfl⟩ := stackInputs_all l
    obtain ⟨x, rfl⟩ : ∃ x', constantBoundary x' = x := ⟨_, constantBoundary_at _⟩
    obtain ⟨y, rfl⟩ : ∃ y', constantBoundary y' = y := ⟨_, constantBoundary_at _⟩
    obtain ⟨z, rfl⟩ : ∃ z', constantBoundary z' = z := ⟨_, constantBoundary_at _⟩

    have er := (j.realizesStacking p q).symm.trans e
    cases er
    obtain rfl : i = (0, 0) := Subsingleton.elim ..
    exact (SupportedMap.commSquare_double_iff (j.cuts A p q) (j.cuts B p q) both_orderedSystem).mpr
      (h x y z (p Topology.Prism.unit.point) (q Topology.Prism.unit.point))
  · intro h x y z p q
    have hh := (SupportedMap.commSquare_double_iff
      (j.cuts A (feasibleOf p) (feasibleOf q)) (j.cuts B (feasibleOf p) (feasibleOf q)) both_orderedSystem).mp
        (h (j.realizesStacking (feasibleOf p) (feasibleOf q)) _ .elementary)
    exact hh

end StackLayout

variable {C : CylinderAlgebra .bare} {o : PrismExtension C}
variable {v : ArrayAction} (j : StackLayout v) (A : (point C).Lift)
variable {X Y : BarAlgebra v} (E : Trace o X.toEnhancedFamily) (D : Trace o Y.toEnhancedFamily)

/-- Compare half-stack at a roof with the chosen point lift. -/
structure VerticalComparison where
  step {x y : FrameRow} (p : NonemptyFiber x y) : X.cat (pointColor p) ⟶ A.cat x y
  «over» {x y : FrameRow} (p : NonemptyFiber x y) :
    (step p).cohomology ≫ (A.cell x y).link.hom = E.evaluateAt (pointColor p) Topology.Prism.unit.point
  square {x y z : FrameRow} (p : NonemptyFiber x y) (q : NonemptyFiber y z) :
    j.stack X p q ≫ step (nonemptyFiberComp p q) =
      (step p ⊗ₘ step q) ≫ A.mul x y z

variable {A j} {x y z : FrameRow}

omit [IntervalOperations] in
lemma iso_of_mat {R S : MarkedDG} (f : R ⟶ S) (h : IsIso f.cohomology) : IsIso f :=
  ((MarkedDG.cohomology_qff_iff f).mp (CohomologyCat.qff_of_iso _)).isIso
    (CohomologyCat.obj_bij_of_iso f.cohomology)

namespace VerticalComparison

variable {E D} (r : VerticalComparison j A E)

instance (p : NonemptyFiber x y) : IsIso (r.step p) := by
  apply iso_of_mat
  have h :
      (r.step p).cohomology = E.evaluateAt (pointColor p) Topology.Prism.unit.point ≫
        (A.cell x y).link.inv :=
    (cancel_mono (A.cell x y).link.hom).mp (by
      rw [r.over, Category.assoc, Iso.inv_hom_id, comp_id])
  rw [h]
  infer_instance

lemma step_obj (p : NonemptyFiber x y) (n : ObjectFamily (pointColor p)) :
    (r.step p).obj n = n.get Topology.Prism.unit.point := by
  have e := congrArg (fun g => g.obj n) (r.over p)
  rw [CohomologyCat.comp_obj, (A.cell x y).label] at e
  exact e

/-- Port iff compatible vertex comparison to any other `VerticalComparison`. -/
lemma compare (s : VerticalComparison j A D) :
    ∃ f : ∀ c : EdgeColor Topology.Prism.unit, X.cat c ⟶ Y.cat c,
      j.Fits X Y f ∧
      (∀ c, (f c).cohomology ≫ D.link c = E.link c) ∧
      ∀ x y (p : NonemptyFiber x y), f (pointColor p) ≫ s.step p = r.step p := by
  obtain ⟨f, h⟩ := assign_pointColor (Z := fun c => X.cat c ⟶ Y.cat c)
    (fun _ _ p => r.step p ≫ inv (s.step p))

  have eq (x y) (p : NonemptyFiber x y) : f (pointColor p) ≫ s.step p = r.step p := by
    rw [h, Category.assoc, IsIso.inv_hom_id, comp_id]
  refine ⟨f, ?_, ?_, eq⟩
  · intro x y z p q
    apply (cancel_mono (s.step (nonemptyFiberComp p q))).mp
    rw [Category.assoc, eq, r.square, Category.assoc, s.square,
      ← Category.assoc, tensorHom_comp_tensorHom, eq, eq]
  · intro c
    obtain ⟨x, y, p, rfl⟩ := pointColor_all c
    let := o.iso (pointColor p).out Topology.Prism.unit.point
    rw [← cancel_mono (o.eval (pointColor p).out Topology.Prism.unit.point), Category.assoc]
    change _ ≫ D.evaluateAt (pointColor p) Topology.Prism.unit.point =
      E.evaluateAt (pointColor p) Topology.Prism.unit.point
    rw [← s.over, ← Category.assoc, ← MarkedDG.comp_cohomology, eq, r.over]

def via {f : ∀ c : EdgeColor Topology.Prism.unit, Y.cat c ⟶ X.cat c}
    (k : j.Fits Y X f) (e : ∀ c, (f c).cohomology ≫ E.link c = D.link c) :
    VerticalComparison j A D where
  step p := f _ ≫ r.step p
  «over» p := by
    rw [MarkedDG.comp_cohomology, Category.assoc, r.over]
    unfold PointComparison.evaluateAt
    rw [← e, Category.assoc]
  square p q := by rw [← Category.assoc,k,Category.assoc,r.square,← Category.assoc,
    tensorHom_comp_tensorHom]

end VerticalComparison

end Geometry.Skein.DiskEnhancement

namespace Geometry.Skein.SpatialAlgebra.Algebra

lemma double_eq {h : PhaseMode} {U : Signatures h} {T : Decorations U}
    (A : SpatialAlgebra.Algebra T)
    {P : Topology.Prism} {I : Type} [Finite I] {b : I → Color T P}
    {c : Color T P} (n : Operation b c)
    {i j : I} (all : ∀ k, k = i ∨ k = j)
    (d : DisjointUnion (A.partialAction n).support {i} {j})
    {l : Bool → Color T P} (m : OperationFamily l c)
    (w : ∀ k, Operation b (l k)) (a : DisjointUses w)
    (e : n = m.useOperations w a)
    (f : A.cat (b i) ⟶ A.cat (l false))
    (g : A.cat (b j) ⟶ A.cat (l true))
    (u : A.partialAction (w false) = ((A.tensorInputs b).var i).post f)
    (v : A.partialAction (w true) = ((A.tensorInputs b).var j).post g) :
    (A.partialAction n).double d = (f ⊗ₘ g) ≫ A.binaryAction m := by
  apply Multimap.pair_ext
  intro F x y
  obtain ⟨t, rfl, rfl⟩ := SupportedMap.eq_univ_of_pair
    (Z := fun i => F.obj (A.cat (b i))) d all x y
  rw [SupportedMap.double_evalLabels, e, A.partialAction_useOperations, SupportedMap.evalLabels,
      Multimap.substituteSupported_eval, F.map_comp, F.map_tensor,
    binaryAction, Multimap.binary_eval]
  congr 1
  funext k
  cases k
  · rw [u]; simp
  · rw [v]; simp

end Geometry.Skein.SpatialAlgebra.Algebra

end

end OAI
