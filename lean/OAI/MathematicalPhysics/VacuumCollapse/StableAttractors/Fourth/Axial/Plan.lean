module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.AxialShape
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Axial.Block

/-!
# Axial plans

Packaging finite circuits for the full triangular reduction.
The `Plan` data are *universal* (do not depend on the particular optical
box or application). They describe circuits for **a single copy** of the
equations. We also provide operations with two copies as in the dual-number
argument of Part IV.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Axial

set_option autoImplicit false

noncomputable section

@[expose] public section

/-- A field in physical components, with each component of type M. -/
abbrev Physical (k : Shape) (M : Type) := k.Idx → M

/-- A field in axial components. -/
abbrev Ax (k : Shape) (M : Type) := (b : k.Block) → Fin (k.dim b) → M

/-- Slots for circuits in the sources (physical) and axial blocks. -/
abbrev Inputs (k : Shape) :=
  k.Idx ⊕ Σ b : k.Block, Fin (k.dim b)

/-- A candidate reduction: the blocks, feed terms, changes of variables,
and physical operator. Use by evaluating on an `Ops` implementation via
`feed`, `dec`, `enc`, `phys` below. To constitute a solution to the reduction
problem it will also have to satisfy conditions such as `Plan.Forward` and
`Plan.Backward` (see `Reduction` in `Axial.Spec`). -/
structure Plan (k : Shape) where
  diag : (b : k.Block) → Block (k.dim b)
  feeder : Ax k (Circuit (Inputs k))
  decoder : Physical k (Circuit (Inputs k))
  encoder : Ax k (Circuit k.Idx)
  /-- The physical operator represented as circuits. -/
  operator : Physical k (Circuit k.Idx)

variable {k : Shape} {M : Type}

def inputs (f : Physical k M) (q : Ax k M) : Inputs k → M :=
  Sum.elim f (fun p => q p.1 p.2)

def before [Zero M] (b : k.Block) (q : Ax k M) : Ax k M :=
  fun a => if a < b then q a else 0

namespace Plan

variable [AddCommGroup M] (P : Plan k) (O : Ops M)

def enc (h : Physical k M) : Ax k M :=
  fun b i => O.eval h (P.encoder b i)

def phys (h : Physical k M) : Physical k M :=
  fun i => O.eval h (P.operator i)

def dec (f : Physical k M) (q : Ax k M) : Physical k M :=
  fun i => O.eval (inputs f q) (P.decoder i)

/-- Source of the block equation, from external source and earlier blocks. -/
def feed (f : Physical k M) (q : Ax k M) : Ax k M :=
  fun b i => O.eval (inputs f (before b q)) (P.feeder b i)

/-- Residual of the axial system. -/
def resid (f : Physical k M) (q : Ax k M) : Ax k M :=
  fun b => (P.diag b).op O (q b) - P.feed O f q b

end Plan

/-! ## Two copies

Given a coupling operator T and physical operator P, consider the pair

    P h₁ = f₁
    P h₂ = f₂ + T h₁

where subscripts 1 and 2 mean `false` and `true`, respectively. -/

abbrev Physical2 (k : Shape) (M : Type) := Bool × k.Idx → M

abbrev Ax2 (k : Shape) (M : Type) := (b : k.Pair) → Fin (k.dim b.2) → M

abbrev Coupling (k : Shape) (M : Type) := Physical k M → Physical k M

/-- Restrict a field to one copy. -/
def physicalCopy (h : Physical2 k M) (b : Bool) : Physical k M := fun i => h (b, i)

def axCopy (q : Ax2 k M) (b : Bool) : Ax k M := fun a => q (k.pair b a)

namespace Plan

variable [AddCommGroup M] (P : Plan k) (O : Ops M) (T : Coupling k M)

def enc2 (h : Physical2 k M) : Ax2 k M :=
  fun b => P.enc O (physicalCopy h b.1) b.2

def phys2 (h : Physical2 k M) : Physical2 k M := fun
  | (false, i) => P.phys O (physicalCopy h false) i
  | (true, i) => P.phys O (physicalCopy h true) i - T (physicalCopy h false) i

variable (f : Physical2 k M) (q : Ax2 k M)

/-- Effective source. In the second copy this includes the term driving it
from the first copy, evaluated via the decoder. -/
def src : Bool → Physical k M
  | false => physicalCopy f false
  | true => physicalCopy f true +
      T (P.dec O (physicalCopy f false) (axCopy q false))

def dec2 : Physical2 k M :=
  fun i => P.dec O (P.src O T f q i.1) (axCopy q i.1) i.2

/-- Feed for the twin system. Component `b` uses only earlier blocks
of `q` in our lexicographic ordering. -/
def feed2 : Ax2 k M :=
  fun b => P.feed O (P.src O T f q b.1) (axCopy q b.1) b.2

def resid2 : Ax2 k M :=
  fun b => (P.diag b.2).op O (q b) - P.feed2 O T f q b

end Plan

/-! ## Substitution -/

open Circuit
namespace Ops
variable {ι : Type} [AddCommGroup M] (O : Ops M) (u : ι → M) (P : Plan k)
    (f : Physical k (Circuit ι)) (q : Ax k (Circuit ι))

@[simp] theorem eval_inputs a :
    O.eval u (inputs f q a) =
      inputs (fun i => O.eval u (f i)) (fun b j => O.eval u (q b j)) a := by cases a <;> rfl

@[simp] theorem eval_before (b a : k.Block) j :
    O.eval u (before b q a j) = before b (fun c i => O.eval u (q c i)) a j := by
  unfold before; split
  · rfl
  · simp

@[simp] theorem eval_enc b j :
    O.eval u (P.enc (ops ι) f b j) =
      P.enc O (fun i => O.eval u (f i)) b j := by
  simp [Plan.enc]

@[simp] theorem eval_phys j :
    O.eval u (P.phys (ops ι) f j) =
      P.phys O (fun i => O.eval u (f i)) j := by
  simp [Plan.phys]

@[simp] theorem eval_dec j :
    O.eval u (P.dec (ops ι) f q j) =
      P.dec O (fun i => O.eval u (f i)) (fun c i => O.eval u (q c i)) j := by
  simp [Plan.dec]

@[simp] theorem eval_feed b j :
    O.eval u (P.feed (ops ι) f q b j) =
      P.feed O (fun i => O.eval u (f i)) (fun c i => O.eval u (q c i)) b j := by
  simp [Plan.feed]

@[simp] theorem eval_resid b j :
    O.eval u (P.resid (ops ι) f q b j) =
      P.resid O (fun i => O.eval u (f i)) (fun c i => O.eval u (q c i)) b j := by
  simp [Plan.resid]

end Ops

/-! ## Error calculus

We use an inductive notion of *fault*, a circuit formally zero. Its
derivation is finite and stays fixed throughout all the arguments with
approximate errors. In particular the needed accuracies to transfer
these identities are independent of parametrix depths.
-/

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- On the open set `U` in a valid box `B`, the implementation `O`
respects the coefficient and derivative interpretation. No conditions
on `sol` here. -/
structure Ops.On (O : Ops (X 4 → V)) (B : Box) (U : Set (X 4)) : Prop where
  valid : B.Valid
  isOpen : IsOpen U
  sub : U ⊆ B.dom
  mul (c : Coef) f : Set.EqOn (O.mul c f) (fun x => c.val B x • f x) U
  reg i f : ∀ x ∈ U, DifferentiableAt ℝ f x → O.reg i f x = B.reg i f x
  der i f : ∀ x ∈ U, DifferentiableAt ℝ f x → O.der i f x = B.der i f x

variable {ι : Type}

/-- Exact local identity: evaluates to zero on an open set in the
box, for a realization as in `Ops.On` and provided finitely many
indicated circuits evaluate to C² fields on that open set.
Used for elementary identities like the Leibniz rule. -/
def LocalZero (x : Circuit ι) : Prop :=
  ∃ s : Finset (Circuit ι),
  ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {O : Ops (X 4 → V)} {B U}, O.On B U →
  ∀ (u : ι → X 4 → V), (∀ y ∈ s, COn 2 (O.eval u y) U) →
    Set.EqOn (O.eval u x) 0 U

/-- D minus matrix. -/
def Ops.long [AddCommGroup M] (O : Ops M) {n : ℕ} (A : DMat n)
    (x : Fin n → M) (j : Fin n) : M :=
  O.D (x j) - A.mv O x j

@[simp] theorem Ops.eval_long [AddCommGroup M] (O : Ops M) (u : ι → M)
    {n : ℕ} (A : DMat n) (x : Fin n → Circuit ι) (j : Fin n) :
    O.eval u ((ops ι).long A x j) =
      O.long A (fun i => O.eval u (x i)) j := by
  simp [long]

/-- Error circuits. `d` is the set of defect coefficients,
`s` the hypotheses (circuits to be set to zero). -/
inductive Fault (d : Set Coef) (s : Set (Circuit ι)) : Circuit ι → Prop
  | hyp {x} : x ∈ s → Fault d s x
  | exact {x} : LocalZero x → Fault d s x
  | defect {c} (hc : c ∈ d) (x) : Fault d s ((ops ι).mul c x)
  | left {n : ℕ} (A : DMat n) (x) (j) :
      Fault d s ((ops ι).sol A ((ops ι).long A x) j - x j)
  | right {n : ℕ} (A : DMat n) (x) (j) :
      Fault d s ((ops ι).long A ((ops ι).sol A x) j - x j)
  | sub {x y} : Fault d s x → Fault d s y → Fault d s (x - y)
  | mul (i) {x y} : Fault d s (x - y) → Fault d s ((ops ι).mul i x - (ops ι).mul i y)
  | reg (i) {x y} : Fault d s (x - y) → Fault d s ((ops ι).reg i x - (ops ι).reg i y)
  | der (i) {x y} : Fault d s (x - y) → Fault d s ((ops ι).der i x - (ops ι).der i y)
  | sol {n : ℕ} (A : DMat n) {x y : Fin n → Circuit ι} (j : Fin n) :
      (∀ i, Fault d s (x i - y i)) →
      Fault d s ((ops ι).sol A x j - (ops ι).sol A y j)

/-! ## Compatibility

The following two tests express the compatibility: given any physical
field and source, or any axial field and source, if the corresponding
equations hold then encoding or decoding gives a solution of the other
equations with the same source; moreover one recovers the original field
upon applying the reverse map. Each test uses variables for the given field
and requires Fault certificates. In Forward the source is determined; in
Backward we use variables for the source and impose the axial equations.
-/

namespace Plan

def Forward (P : Plan k) (d : Set Coef) : Prop :=
  let O := ops k.Idx
  let h := var (ι := k.Idx)
  let f := P.phys O h
  let q := P.enc O h
  (∀ b j, Fault d ∅ (P.resid O f q b j)) ∧
  (∀ i, Fault d ∅ (P.dec O f q i - h i))

def Backward (P : Plan k) (d : Set Coef) : Prop :=
  let O := ops (Inputs k)
  let f := fun i => var (.inl i : Inputs k)
  let q := fun b j => var (.inr ⟨b, j⟩ : Inputs k)
  let h := P.dec O f q
  let s := {x | ∃ b j, P.resid O f q b j = x}
  (∀ i, Fault d s (P.phys O h i - f i)) ∧
  (∀ b j, Fault d s (P.enc O h b j - q b j))

end Plan
end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Axial
