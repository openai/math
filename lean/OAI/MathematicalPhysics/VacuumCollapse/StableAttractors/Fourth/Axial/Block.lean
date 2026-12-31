module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.AxialCoef
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Circuits: finite linear recipes

`Circuit ι` is the type of finite expressions
generated from variables indexed by ι, abelian group operations, and the
operators in `Ops`. Use `Ops.eval` to evaluate, `Circuit.induction` for proofs.
All coefficients are universal (`Coef`).

By design, to evaluate a circuit one supplies an arbitrary implementation
of `Ops`; there is no requirement of e.g. additivity or inverse laws, which
in applications may hold only approximately or on suitable arguments. We
quotient the syntax just by equality in all such interpretations. Thus we
can write e.g. sums of circuits.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Axial

set_option autoImplicit false

noncomputable section
section

@[expose] public section

/-- Matrix of coefficients with a class bound. -/
structure CMat (k : Flag) (ι κ : Type) where
  ent : ι → κ → Coef
  good (i : ι) (j : κ) : (ent i j).In k

instance {k : Flag} {ι κ : Type} : Zero (CMat k ι κ) :=
  ⟨⟨fun _ _ => 0, fun _ _ => Coef.zero_in k⟩⟩

/-- Square matrix in class d. -/
abbrev DMat (n : ℕ) := CMat .d (Fin n) (Fin n)

/-- Implementation of the primitive operations on fields of type `M`. -/
structure Ops (M : Type) where
  /-- Multiplication by a coefficient. -/
  mul : Coef → M → M
  /-- Regular coordinate derivative. -/
  reg : Fin 4 → M → M
  /-- Frame derivative. -/
  der : Fin 4 → M → M
  /-- Longitudinal integral: inverse to D minus matrix. -/
  sol : {n : ℕ} → DMat n → (Fin n → M) → Fin n → M

variable {M : Type}

abbrev Ops.D (O : Ops M) := O.der 0
abbrev Ops.L (O : Ops M) := O.der 1
abbrev Ops.E (O : Ops M) (a : Fin 2) := O.der (screen a)

/-- Plain longitudinal integral (scalar, matrix zero). -/
def Ops.int (O : Ops M) (x : M) : M :=
  O.sol (n := 1) 0 (fun _ => x) 0

end

variable {M ι : Type}

/- Implementation. -/

inductive Expr (ι : Type)
  | var (i : ι)
  | zero
  | add (x y : Expr ι)
  | neg (x : Expr ι)
  | mul (c : Coef) (x : Expr ι)
  | reg (i : Fin 4) (x : Expr ι)
  | der (i : Fin 4) (x : Expr ι)
  | sol {n : ℕ} (A : DMat n) (x : Fin n → Expr ι) (i : Fin n)

-- Use the recursor directly so constructor evaluation is definitional.

def run [AddCommGroup M] (O : Ops M) (u : ι → M) : Expr ι → M :=
  Expr.rec (motive := fun _ => M)
    (var := u)
    (zero := 0)
    (add := fun _ _ x y => x + y)
    (neg := fun _ x => -x)
    (mul := fun c _ => O.mul c)
    (reg := fun i _ => O.reg i)
    (der := fun i _ => O.der i)
    (sol := fun A _ i x => O.sol A x i)

instance : Setoid (Expr ι) where
  r x y := ∀ {M : Type} [AddCommGroup M] (O : Ops M) u, run O u x = run O u y
  iseqv := {
    refl := fun _ _ _ _ _ => rfl
    symm := fun h _ _ O u => (h O u).symm
    trans := fun h g _ _ O u => (h O u).trans (g O u)
  }

/-- Finite recipes in variables indexed by `ι`. -/
public def Circuit (ι : Type) := Quotient (inferInstance : Setoid (Expr ι))

def mkQ (x : Expr ι) : Circuit ι := ⟦x⟧
def rep (x : Circuit ι) : Expr ι := Quotient.out x

/-- Evaluation as a function. -/
public def Ops.eval [AddCommGroup M] (O : Ops M) (u : ι → M) : Circuit ι → M :=
  Quotient.lift (run O u) (fun _ _ h => h O u)

namespace Circuit

public def var (i : ι) : Circuit ι := mkQ (.var i)

instance : Zero (Circuit ι) := ⟨mkQ .zero⟩

instance : Add (Circuit ι) :=
  ⟨Quotient.map₂ Expr.add fun _ _ h _ _ k _ _ O u => congrArg₂ (· + ·) (h O u) (k O u)⟩

instance : Neg (Circuit ι) :=
  ⟨Quotient.map Expr.neg fun _ _ h _ _ O u => congrArg Neg.neg (h O u)⟩

/-- Constructors for circuits. -/
public def ops (ι : Type) : Ops (Circuit ι) where
  mul c := Quotient.map (.mul c) fun _ _ h _ _ O u => congrArg (O.mul c) (h O u)
  reg i := Quotient.map (.reg i) fun _ _ h _ _ O u => congrArg (O.reg i) (h O u)
  der i := Quotient.map (.der i) fun _ _ h _ _ O u => congrArg (O.der i) (h O u)
  -- Finite arity variable here; for convenience use representatives.
  sol A x i := mkQ (.sol A (fun j => rep (x j)) i)

public theorem ext {x y : Circuit ι}
    (h : ∀ {M : Type} [AddCommGroup M] (O : Ops M) u, O.eval u x = O.eval u y) :
    x = y := by
  induction x using Quotient.inductionOn
  induction y using Quotient.inductionOn
  exact Quotient.sound h

variable [AddCommGroup M] (O : Ops M) (u : ι → M)

theorem evrep (x : Circuit ι) : run O u (rep x) = O.eval u x :=
  congrArg (O.eval u) (Quotient.out_eq x)

-- On representatives the group operations reduce through the evaluator.

@[no_expose] public instance : AddCommGroup (Circuit ι) where
  add_assoc x y z := Quotient.inductionOn₃ x y z fun _ _ _ => ext fun _ _ => add_assoc _ _ _
  add_comm x y := Quotient.inductionOn₂ x y fun _ _ => ext fun _ _ => add_comm _ _
  zero_add x := Quotient.inductionOn x fun _ => ext fun _ _ => zero_add _
  add_zero x := Quotient.inductionOn x fun _ => ext fun _ _ => add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel x := Quotient.inductionOn x fun _ => ext fun _ _ => neg_add_cancel _

end Circuit

open Circuit
namespace Ops
public section
variable [AddCommGroup M] (O : Ops M) (u : ι → M) (x y : Circuit ι)

@[simp] theorem eval_var (i : ι) : O.eval u (var i) = u i := by rfl

@[simp] theorem eval_zero : O.eval u 0 = 0 := by rfl

@[simp] theorem eval_add : O.eval u (x + y) = O.eval u x + O.eval u y := by
  induction x, y using Quotient.inductionOn₂; rfl

@[simp] theorem eval_neg : O.eval u (-x) = -O.eval u x := by
  induction x using Quotient.inductionOn; rfl

@[simp] theorem eval_sub : O.eval u (x - y) = O.eval u x - O.eval u y := by
  rw [sub_eq_add_neg, eval_add, eval_neg, sub_eq_add_neg]

@[expose] def evalHom : Circuit ι →+ M where
  toFun := O.eval u
  map_zero' := eval_zero ..
  map_add' := eval_add O u

@[simp] theorem eval_sum {α : Type*} (s : Finset α) (t : α → Circuit ι) :
    O.eval u (∑ a ∈ s, t a) = ∑ a ∈ s, O.eval u (t a) :=
  map_sum (O.evalHom u) t s

@[simp] theorem eval_mul (i : Coef) :
    O.eval u ((ops ι).mul i x) = O.mul i (O.eval u x) := by
  induction x using Quotient.inductionOn; rfl

@[simp] theorem eval_reg (i : Fin 4) :
    O.eval u ((ops ι).reg i x) = O.reg i (O.eval u x) := by
  induction x using Quotient.inductionOn; rfl

@[simp] theorem eval_der (i : Fin 4) :
    O.eval u ((ops ι).der i x) = O.der i (O.eval u x) := by
  induction x using Quotient.inductionOn; rfl

@[simp] theorem eval_sol {n : ℕ} (A : DMat n) (x : Fin n → Circuit ι) (i : Fin n) :
    O.eval u ((ops ι).sol A x i) = O.sol A (fun j => O.eval u (x j)) i := by
  change O.sol A (fun j => run O u (rep (x j))) i = _
  simp only [evrep]

@[simp] theorem eval_int : O.eval u ((ops ι).int x) = O.int (O.eval u x) :=
  eval_sol ..

end
end Ops

public section
namespace Circuit

/-- Induction over finite recipes. The cases need not be disjoint. -/
@[elab_as_elim] theorem induction {P : Circuit ι → Prop} (x : Circuit ι)
    (var : ∀ i, P (var i))
    (zero : P 0)
    (add : ∀ x y, P x → P y → P (x + y))
    (neg : ∀ x, P x → P (-x))
    (mul : ∀ i x, P x → P ((ops ι).mul i x))
    (reg : ∀ i x, P x → P ((ops ι).reg i x))
    (der : ∀ i x, P x → P ((ops ι).der i x))
    (sol : ∀ {n : ℕ} (A : DMat n) x i, (∀ j, P (x j)) → P ((ops ι).sol A x i)) :
    P x := by
  obtain ⟨x, rfl⟩ : ∃ x', mkQ x' = x := ⟨rep x, Quotient.out_eq x⟩
  induction x with
  | var i => exact var i
  | zero => exact zero
  | add x y hx hy => exact add (mkQ x) (mkQ y) hx hy
  | neg x hx => exact neg (mkQ x) hx
  | mul i x hx => exact mul i (mkQ x) hx
  | reg i x hx => exact reg i (mkQ x) hx
  | der i x hx => exact der i (mkQ x) hx
  | sol A x i hx =>
    have : mkQ (.sol A x i) = (ops ι).sol A (fun j => mkQ (x j)) i :=
      ext fun _ _ => by rw [Ops.eval_sol]; rfl
    rw [this]; exact sol _ _ _ hx

end Circuit

namespace Ops

variable {κ : Type}

@[simp] theorem eval_id (x : Circuit ι) : (ops ι).eval var x = x := by
  induction x using Circuit.induction <;> simp [*]

/-- Evaluate a circuit whose variables were replaced by circuits. -/
@[simp] theorem eval_subst [AddCommGroup M] (O : Ops M) (u : κ → M)
    (t : ι → Circuit κ) (x : Circuit ι) :
    O.eval u ((ops κ).eval t x) = O.eval (fun i => O.eval u (t i)) x := by
  induction x using Circuit.induction <;> simp [*]

end Ops
end
end

/-!
# The block equation

Form of the diagonal blocks from axial reduction, Eq. (A1) of EAxial.

In place of the manuscript's infinite expansions, we use finite circuits
with a small grammar. On the variable q, the form is
```
2 L q = I(∑ Eᵢ Eᵢ q) + b q + I(mild + tail) + feed
```
Here I is plain longitudinal integration. Mild terms come from multiplying
layers 0,1 by class s,b coefficients respectively. Tail terms come from
applying a generalized longitudinal integral (`Ops.sol`) to layers 1,2 then
multiplying by B,d respectively. Layers 0,1,2 are for terms with excess
that high. They contain q, E q, E E q respectively and are closed under
generalized longitudinal integrals. Multipliers d,B,S add excess 0,1,2.
All layers allow sums.

This allows estimates by induction. For example in ERough think
of layers 0,1,2 as screen regularities 1,0,-1; mild terms are in L²;
tails are at -1 but with a longitudinal gain. This is intuition,
not precise estimates (one can use weaker control on layer 0).
-/

@[expose] public section

inductive Layer
  | w0 | w1 | w2
  /-- Integral of w1. -/
  | i1
  /-- Integral of w2. -/
  | i2
  | mild | tail
  deriving DecidableEq

namespace Layer

/-- Allowed transitions at a multiplication. -/
inductive Mul : Flag → Layer → Layer → Prop
  | d0 : Mul .d .w0 .w0
  | d1 : Mul .d .w1 .w1
  | d2 : Mul .d .w2 .w2
  | B0 : Mul .B .w0 .w1
  | B1 : Mul .B .w1 .w2
  | S0 : Mul .S .w0 .w2
  | mild0 : Mul .s .w0 .mild
  | mild1 : Mul .b .w1 .mild
  | tail1 : Mul .B .i1 .tail
  | tail2 : Mul .d .i2 .tail

/-- Allowed transitions at a generalized integral. -/
inductive Sol : Layer → Layer → Prop
  | w0 : Sol .w0 .w0
  | w1 : Sol .w1 .w1
  | w2 : Sol .w2 .w2
  | i1 : Sol .w1 .i1
  | i2 : Sol .w2 .i2

end Layer

open Circuit

/-- Circuits in the grammar. -/
inductive Fits {ι : Type} : Layer → Circuit ι → Prop
  | var (i : ι) : Fits .w0 (var i)
  | screen (a : Fin 2) (i : ι) : Fits .w1 ((ops ι).E a (var i))
  | screen2 (a b : Fin 2) (i : ι) : Fits .w2 ((ops ι).E a ((ops ι).E b (var i)))
  | zero (l : Layer) : Fits l 0
  | add {l x y} : Fits l x → Fits l y → Fits l (x + y)
  | neg {l x} : Fits l x → Fits l (-x)
  | mul {k l l' c x} (r : Layer.Mul k l l') (hc : Coef.In c k) (h : Fits l x) :
      Fits l' ((ops ι).mul c x)
  | sol {l l'} (r : Layer.Sol l l') {n : ℕ} (A : DMat n) {x}
      (h : ∀ j, Fits l (x j)) (i : Fin n) :
      Fits l' ((ops ι).sol A x i)

/-- A diagonal block on n components. The variable of all circuits
is the n-component field q. -/
structure Block (n : ℕ) where
  direct : CMat .b (Fin n) (Fin n)
  mild : Fin n → Circuit (Fin n)
  tail : Fin n → Circuit (Fin n)
  fits_mild i : Fits .mild (mild i)
  fits_tail i : Fits .tail (tail i)

variable {M : Type} [AddCommGroup M]

/-- Screen sum of squares (not in divergence form). -/
def Ops.lap (O : Ops M) (x : M) : M := ∑ a, O.E a (O.E a x)

/-- Multiplier matrix application. -/
def CMat.mv {k : Flag} {ι κ : Type} [Fintype κ] (A : CMat k ι κ)
    (O : Ops M) (q : κ → M) (i : ι) : M :=
  ∑ j, O.mul (A.ent i j) (q j)

namespace Block

variable {n : ℕ} (B : Block n) (O : Ops M) (q : Fin n → M)

/-- Nonprincipal terms. -/
def lower (i : Fin n) : M :=
  B.direct.mv O q i + O.int (O.eval q (B.mild i) + O.eval q (B.tail i))

def rhs (i : Fin n) : M := O.int (O.lap (q i)) + B.lower O q i

/-- Doubled (A1) operator `2 L − rhs`. -/
def op (i : Fin n) : M := (O.L (q i) + O.L (q i)) - B.rhs O q i

end Block

namespace Ops

variable {ι : Type} (O : Ops M) (u : ι → M)

@[simp] theorem eval_lap (x : Circuit ι) :
    O.eval u ((ops ι).lap x) = O.lap (O.eval u x) := by
  simp [lap]

@[simp] theorem eval_mv {k : Flag} {α κ : Type} [Fintype κ] (A : CMat k α κ)
    (x : κ → Circuit ι) (i : α) :
    O.eval u (A.mv (ops ι) x i) = A.mv O (fun j => O.eval u (x j)) i := by
  simp [CMat.mv]

variable {n : ℕ} (B : Block n) (x : Fin n → Circuit ι) (i : Fin n)

@[simp] theorem eval_lower :
    O.eval u (B.lower (ops ι) x i) = B.lower O (fun j => O.eval u (x j)) i := by
  simp [Block.lower]

@[simp] theorem eval_rhs :
    O.eval u (B.rhs (ops ι) x i) = B.rhs O (fun j => O.eval u (x j)) i := by
  simp [Block.rhs]

@[simp] theorem eval_op :
    O.eval u (B.op (ops ι) x i) = B.op O (fun j => O.eval u (x j)) i := by
  simp [Block.op]

end Ops

end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Axial
