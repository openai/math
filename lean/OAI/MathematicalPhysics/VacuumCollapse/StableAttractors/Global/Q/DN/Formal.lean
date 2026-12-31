module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.DN.State

/-!
# Formal lifted jets

A second presentation of our PDE and constraints
(`State`, `Components`, `Residual`, `Defs`).
Equations now expressed as vanishing of formal expressions,
polynomial in the slots of lifted jets.

* `PolyProof`: the basic language — `Exp V` polynomials, `Eqs V`
  batches of equations, `Proves` consequence by ideal membership.
* `Formal`: jets `First`, `Second`; total frame derivative `D`;
  our equations and components.

Used with a custom tactic for polynomial consequences (`Reflect`).
Rather than generate real equations by decoding formal ones (or
automate quotation in the opposite direction), we write down the
equations twice, transparently. The interpretation in `FrameCalc`
verifies that the two presentations agree.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.DN

set_option autoImplicit false

@[expose] public section

/-! ## Polynomial language -/

section
namespace PolyProof

variable {V W : Type}

/-- Rational literal: `(pos - neg) / (d+1)`. -/
structure Lit where
  pos : Nat
  neg : Nat
  d : Nat

noncomputable def Lit.val (c : Lit) : ℝ :=
  ((c.pos : ℝ) - c.neg) / (c.d+1 : ℝ)

/-- Polynomial expressions (syntax, not modulo equalities). -/
inductive Exp (V : Type) where
  | var (v : V)
  | lit (n : Lit)
  | neg (p : Exp V)
  | add (p q : Exp V)
  | mul (p q : Exp V)

instance : Add (Exp V) := ⟨Exp.add⟩
instance : Mul (Exp V) := ⟨Exp.mul⟩
instance : Neg (Exp V) := ⟨Exp.neg⟩
instance : Sub (Exp V) := ⟨fun p q => p + -q⟩
instance (n : Nat) : OfNat (Exp V) n := ⟨Exp.lit ⟨n, 0, 0⟩⟩

noncomputable def Exp.eval (ρ : V → ℝ) : Exp V → ℝ :=
  Exp.rec ρ Lit.val (fun _ a => -a) (fun _ _ a b => a+b) (fun _ _ a b => a*b)

namespace Exp

section
variable {T : Type} (v : V → T) (l : Lit → T)
    (n : Exp V → T → T) (a m : Exp V → Exp V → T → T → T)

/-- Use the recursor for speed in kernel reductions,
with a definition for compiled evaluation below. -/
noncomputable def visit : Exp V → T := Exp.rec v l n a m

def visitImpl : Exp V → T
  | var x => v x
  | lit c => l c
  | neg p => n p (visitImpl p)
  | add p q => a p q (visitImpl p) (visitImpl q)
  | mul p q => m p q (visitImpl p) (visitImpl q)

end

@[csimp] theorem visit_impl : @visit = @visitImpl := by
  funext V T v l n a m p
  induction p with
  | var | lit => rfl
  | neg p h => exact congrArg (n p) h
  | add p q h k => exact congrArg₂ (a p q) h k
  | mul p q h k => exact congrArg₂ (m p q) h k

/-- Substitute for variables. -/
def bind (f : V → Exp W) : Exp V → Exp W :=
  visit f lit (fun _ => neg) (fun _ _ => add) (fun _ _ => mul)

section
variable (ρ : V → ℝ)

@[simp] theorem eval_var (v : V) : (var v).eval ρ = ρ v := rfl
@[simp] theorem eval_lit (c : Lit) : (lit c).eval ρ = c.val := rfl
@[simp] theorem eval_neg (p : Exp V) : (-p).eval ρ = -(p.eval ρ) := rfl
@[simp] theorem eval_add (p q : Exp V) : (p+q).eval ρ = p.eval ρ + q.eval ρ := rfl
@[simp] theorem eval_sub (p q : Exp V) : (p-q).eval ρ = p.eval ρ - q.eval ρ :=
  (sub_eq_add_neg _ _).symm
@[simp] theorem eval_mul (p q : Exp V) : (p*q).eval ρ = p.eval ρ * q.eval ρ := rfl

theorem eval_nat (n : Nat) : eval ρ (OfNat.ofNat n) = n := by
  change Lit.val ⟨n, 0, 0⟩ = _
  simp [Lit.val]

@[simp] theorem eval_zero : eval ρ 0 = 0 := (eval_nat _ _).trans (Nat.cast_zero)
@[simp] theorem eval_one : eval ρ 1 = 1 := (eval_nat _ _).trans (Nat.cast_one)

@[simp] theorem eval_ofNat (n : Nat) [n.AtLeastTwo] :
    eval ρ (OfNat.ofNat n) = OfNat.ofNat n := eval_nat _ _
end

theorem eval_bind (p : Exp V) (ρ : W → ℝ) (f : V → Exp W) :
    (p.bind f).eval ρ = p.eval fun v => (f v).eval ρ := by
  induction p with
  | var | lit => rfl
  | neg p ih => exact congrArg Neg.neg ih
  | add p q ih j => exact congrArg₂ (· + ·) ih j
  | mul p q ih j => exact congrArg₂ (· * ·) ih j

end Exp

/-! ## Finite equation lists

Tree shapes rather than flat lists for kernel depth and random
access during certificate checking. -/

variable {α β : Type}

inductive Tree (α : Type)
  | nil
  | leaf (a : α)
  | node (l r : Tree α)

namespace Tree

def All (P : α → Prop) : Tree α → Prop
  | nil => True
  | leaf a => P a
  | node l r => l.All P ∧ r.All P

theorem All.imp {P Q : α → Prop} {t : Tree α} (h : ∀ a, P a → Q a) :
    t.All P → t.All Q := by
  induction t with
  | nil => exact fun _ => trivial
  | leaf a => exact h a
  | node _ _ ih j => exact fun h => ⟨ih h.1, j h.2⟩

def bind (f : α → Tree β) : Tree α → Tree β
  | nil => nil
  | leaf a => f a
  | node l r => node (l.bind f) (r.bind f)

def map (f : α → β) : Tree α → Tree β := bind (fun a => leaf (f a))

theorem all_bind (t : Tree α) (P : β → Prop) (f : α → Tree β) :
    (t.bind f).All P ↔ t.All (fun a => (f a).All P) := by
  induction t with
  | nil | leaf => rfl
  | node _ _ ih j => exact and_congr ih j

theorem all_map (t : Tree α) (P : β → Prop) (f : α → β) :
    (t.map f).All P ↔ t.All (P ∘ f) := t.all_bind ..

end Tree

/-- Binary enumeration (for equations) and numbering (for
variables) of a finite type. -/
class Choices (α : Type) where
  tree : Tree α
  all (P : α → Prop) : tree.All P ↔ ∀ a, P a
  count : Nat
  number : α → Nat
  lt (a) : number a < count
  inj : Function.Injective number

namespace Choices

-- The following constructors build trees by the structure of the
-- type. The numbering is kept simple (e.g. Nat operations for
-- kernel-friendly reduction) rather than going through general
-- finite equivalences.

def finTree : (n : Nat) → Tree (Fin n)
  | 0 => .nil
  | n+1 => .node (.leaf 0) ((finTree n).map Fin.succ)

theorem all_finTree (n : Nat) (P : Fin n → Prop) :
    (finTree n).All P ↔ ∀ i, P i := by
  induction n with
  | zero => exact ⟨fun _ i => Fin.elim0 i, fun _ => trivial⟩
  | succ n ih =>
    rw [finTree, Tree.All, Tree.All, Tree.all_map, ih]
    exact Fin.forall_fin_succ.symm

instance (n : Nat) : Choices (Fin n) :=
  ⟨finTree n, all_finTree n, n, Fin.val, Fin.isLt, Fin.val_injective⟩

@[instance_reducible]
def via [Choices α] (e : α ≃ β) : Choices β where
  tree := tree.map e.toFun
  all _ := (Tree.all_map ..).trans ((all _).trans e.surjective.forall.symm)
  count := count α
  number := fun b => number (e.invFun b)
  lt _ := lt _
  inj := inj.comp e.symm.injective

instance : Choices Unit where
  tree := .leaf ()
  all _ := ⟨fun h _ => h, fun h => h ()⟩
  count := 1
  number _ := 0
  lt _ := Nat.zero_lt_one
  inj := fun _ _ _ => rfl

variable [Choices α] [Choices β]

instance : Choices (α ⊕ β) where
  tree := .node (tree.map .inl) (tree.map .inr)
  all _ := by
    rw [Tree.All, Tree.all_map, Tree.all_map, all, all]
    exact Sum.forall.symm
  count := count α + count β
  number := Sum.elim number (fun b => Nat.add (count α) (number b))
  lt
    | .inl a => Nat.lt_of_lt_of_le (lt a) (Nat.le_add_right _ _)
    | .inr b => Nat.add_lt_add_left (lt b) (count α)
  inj := by
    rintro (a|b) (a'|b') e <;> simp only [Sum.elim_inl, Sum.elim_inr, Nat.add_eq] at e
    · exact congrArg _ (inj e)
    · exact ((lt a).not_ge (e.symm ▸ Nat.le_add_right _ _)).elim
    · exact ((lt a').not_ge (e ▸ Nat.le_add_right _ _)).elim
    · exact congrArg _ (inj (Nat.add_left_cancel e))

theorem digits {i j : Nat} {a a' : α}
    (e : i * count α + number a = j * count α + number a') :
    i = j ∧ a = a' := by
  have h := congrArg (· % count α) e
  rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
      Nat.mod_eq_of_lt (lt a), Nat.mod_eq_of_lt (lt a')] at h
  obtain rfl := inj h
  have hp := Nat.zero_lt_of_lt (lt a)
  exact ⟨Nat.eq_of_mul_eq_mul_right hp (Nat.add_right_cancel e), rfl⟩

instance : Choices (α × β) where
  tree := tree.bind (fun a => tree.map (Prod.mk a))
  all _ := by
    rw [Tree.all_bind, all]
    simp only [Tree.all_map, all]
    exact Prod.forall.symm
  count := count α * count β
  number p := Nat.add (Nat.mul (number p.1) (count β)) (number p.2)
  lt p := by
    apply Nat.lt_of_lt_of_le (Nat.add_lt_add_left (lt p.2) _)
    rw [Nat.mul_eq, ← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (lt p.1)
  inj := by
    intro a b e
    obtain ⟨e₁, e₂⟩ := digits e
    exact Prod.ext (inj e₁) e₂

instance : Choices ((_ : α) × β) := via (Equiv.sigmaEquivProd _ _).symm

@[noinline, nospecialize] def encoder : α ↪ Nat := ⟨number, inj⟩

end Choices

/-- Families of equations represented both as a predicate and a tree.
The predicate component is for convenient use in other proofs.
`Eqs.sem P` says that every expression in the family satisfies P. -/
structure Eqs (V : Type) where
  sem : (Exp V → Prop) → Prop
  tree : Tree (Exp V)
  all (P) : tree.All P ↔ sem P

namespace Eqs

def empty : Eqs V :=
  ⟨fun _ => True, .nil, fun _ => .rfl⟩

def single (p : Exp V) : Eqs V :=
  ⟨fun P => P p, .leaf p, fun _ => .rfl⟩

def and (a b : Eqs V) : Eqs V :=
  ⟨fun P => a.sem P ∧ b.sem P, .node a.tree b.tree,
    fun P => and_congr (a.all P) (b.all P)⟩

def each [Choices α] (f : α → Eqs V) : Eqs V :=
  ⟨fun P => ∀ a, (f a).sem P,
    Choices.tree.bind fun a => (f a).tree,
    fun P => (Tree.all_bind ..).trans ((Choices.all _).trans
      (forall_congr' fun a => (f a).all P))⟩

def map (f : Exp V → Exp W) (a : Eqs V) : Eqs W :=
  ⟨fun P => a.sem (P ∘ f), a.tree.map f, fun _ => (Tree.all_map ..).trans (a.all _)⟩

theorem imp {P Q : Exp V → Prop} {a : Eqs V} (h : ∀ p, P p → Q p) :
    a.sem P → a.sem Q := fun hp => (a.all Q).mp (((a.all P).mpr hp).imp h)

end Eqs

/-! ## Polynomial consequences -/

/-- A predicate on polynomial expressions stable under polynomial
linear combinations. -/
structure IsIdeal (P : Exp V → Prop) : Prop where
  zero : P 0
  add {p q} : P p → P q → P (p+q)
  mul (c) {p} : P p → P (c*p)
  congr {p q} : (∀ ρ, p.eval ρ = q.eval ρ) → P p → P q

/-- Every equation of Δ is implied by Γ. Strong notion: can reason
modulo any ideal. -/
def Proves (Γ Δ : Eqs V) : Prop :=
  ∀ {P}, IsIdeal P → Γ.sem P → Δ.sem P

def ZeroAt (ρ : V → ℝ) (p : Exp V) : Prop := p.eval ρ = 0

theorem zeroAt_isIdeal (ρ : V → ℝ) : IsIdeal (ZeroAt ρ) where
  zero := Exp.eval_zero _
  add h k := (congrArg₂ (· + ·) h k).trans (add_zero _)
  mul _ _ h := mul_eq_zero_of_right _ h
  congr h hv := (h _).symm.trans hv

theorem Proves.point {Γ Δ : Eqs V} (h : Proves Γ Δ) (ρ : V → ℝ) :
    Γ.sem (ZeroAt ρ) → Δ.sem (ZeroAt ρ) := h (zeroAt_isIdeal ρ)

end PolyProof
end

/-! ## Jets -/

namespace Formal

open PolyProof

/-- All entries of the state. -/
abbrev Slot := ix ⊕ iz

/-- Screen and null legs and vertical. -/
inductive Dir where
  | e (i : Fin 2) | L | N | V
deriving DecidableEq, Fintype

/-- Index for first-order jet variables. The extra variables are
the coordinate `y`, `f = exp F` and `fi = f⁻¹`. -/
inductive First where
  | y | f | fi
  | slot (i : Slot)
  | d (a : Dir) (i : Slot)

/-- Index for second-order jet variables, first index on `dd`
outermost. -/
inductive Second where
  | low (k : First)
  | dd (a b : Dir) (i : Slot)

-- Constructor order matters to the polynomial solver.
-- We number constructors in order (then lex within a constructor),
-- so e.g. d after slot, V after e. Thus the solver tends to eliminate
-- derivatives before undifferentiated variables, and vertical
-- derivatives before screen ones.

instance : Choices Pair := Choices.via (proxy_equiv% _)
instance : Choices ix := Choices.via (proxy_equiv% _)
instance : Choices iz := Choices.via (proxy_equiv% _)
instance : Choices Dir := Choices.via (proxy_equiv% _)
instance : Choices First := Choices.via (proxy_equiv% _)
instance : Choices Second := Choices.via (proxy_equiv% _)

/-! ## Operations on expressions -/

variable {V : Type}

def half (x : Exp V) : Exp V := x * .lit ⟨1, 0, 1⟩

def nat (n : Nat) : Exp V := .lit ⟨n, 0, 0⟩

def sum2 (f : Fin 2 → Exp V) := f 0 + f 1
def sum3 (f : Fin 3 → Exp V) := f 0 + f 1 + f 2
def sum4 (f : Fin 4 → Exp V) := f 0 + f 1 + f 2 + f 3

structure C (V : Type) where
  re : Exp V
  im : Exp V

namespace C

def ofPair (v : Fin 2 → Exp V) : C V := ⟨v 0, v 1⟩

instance : Zero (C V) := ⟨⟨0, 0⟩⟩

instance : Add (C V) := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
instance : Neg (C V) := ⟨fun x => ⟨- x.re, - x.im⟩⟩
instance : Sub (C V) := ⟨fun x y => x + -y⟩

instance : Mul (C V) :=
  ⟨fun x y => ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩⟩

def mulR (r : Exp V) (x : C V) : C V := ⟨r * x.re, r * x.im⟩
def i (x : C V) : C V := ⟨-x.im, x.re⟩
def conj (x : C V) : C V := ⟨x.re, -x.im⟩
def halfC (x : C V) : C V := ⟨half x.re, half x.im⟩

def part (x : C V) (a : Fin 2) : Exp V := if a = 0 then x.re else x.im

def stf (x : C V) : Pair → Exp V
  | .xx => x.re
  | .xy => x.im
  | .yy => -x.re

def eqs (x : C V) : Eqs V := (.and (.single x.re) (.single x.im))

end C

abbrev Ex := Exp First
abbrev Ex2 := Exp Second

def y : Ex := .var .y
def f : Ex := .var .f
def fi : Ex := .var .fi
def val (i : Slot) : Ex := .var (.slot i)
def d (a : Dir) (i : Slot) : Ex := .var (.d a i)
def dd (a b : Dir) (i : Slot) : Ex2 := .var (.dd a b i)

/-- Embed a first order expression into second order. -/
def up := Exp.bind (fun v => .var (Second.low v))

def dVar (a : Dir) : First → Ex2
  | .y => if a = .L then -1 else 0
  | .f => up (f * d a (.inr .F))
  | .fi => up (-fi * d a (.inr .F))
  | .slot i => up (d a i)
  | .d b i => dd a b i

/-- Total frame derivative. -/
def D (a : Dir) : Ex → Ex2 :=
  Exp.visit (dVar a) (fun _ => 0) (fun _ => .neg) (fun _ _ => .add)
    (fun p q s t => s * up q + up p * t)

/-! ## Expressions

Compare `State` and `Residual`. `rowN` and `rowL` are components of
the evolution system. `w` corresponds to `weyl`. -/

def sLL := val (.inl .sLL)
def sL (i : Fin 2) := val (.inl (.sL i))
def ss (i j : Fin 2) := val (.inl (.ss (pair i j)))
def P (i : Fin 2) := val (.inr (.P i))
def χ (i j : Fin 2) := val (.inr (.chi (pair i j)))
def E (i : Fin 2) (j : Fin 3) := val (.inr (.E i j))
def b (j : Fin 3) := val (.inr (.b j))

def k := -y * sLL
def q (i : Fin 2) := -y * sL i
def μ (i j : Fin 2) := -y * ss i j

def dx (r : Slot → Exp V) (i : Fin 4) := C.ofPair fun a => r (.inl (.d i a))
def dz (r : Slot → Exp V) (i : Fin 4) := C.ofPair fun a => r (.inr (.d i a))

def w : Nat → C First
  | 0 => dx val 0
  | 1 => dx val 1
  | 2 => dz val 1
  | 3 => dz val 2
  | 4 => dz val 3
  | _ => 0

local infixr:73 " •ᶜ " => C.mulR

def conn (t : Ex) (h r : Fin 2 → Ex) (i : Nat) : C First :=
  ((2 - nat i) * t) •ᶜ w i
  + (half (4 - nat i) •ᶜ C.ofPair h) * w (i+1)
  + (nat i •ᶜ (C.ofPair r).conj) * w (i-1)

def connL := conn k (fun _ => 0) q
def connN := conn 0 P (fun _ => 0)
def connE (i : Fin 2) := conn (q i) (χ i) (μ i)

def wedge (a b : Fin 2 → Ex) := a 0 * b 1 - a 1 * b 0

def eps (i j : Fin 2) : Ex := if i = j then 0 else if i = 0 then 1 else -1

def coul (i j : Fin 2) :=
  half ((if i = j then (w 2).re else 0) + eps i j * (w 2).im)

def incoming (j : Fin 2) :=
  half (if j = 0 then (w 3).im else (w 3).re)

def cLN := y * (w 2).im - wedge q P

def cLE (i : Fin 2) :=
  (if i = 0 then y * (w 1).im - sL 1 else -y * (w 1).re + sL 0)
    - wedge q (χ i)

def cNE (i : Fin 2) :=
  -y * incoming i - wedge P (μ i)

def cEE :=
  -y * (w 2).re + ss 0 0 + ss 1 1 -
    (wedge (χ 0) (μ 1) + wedge (μ 0) (χ 1))

def rhsN : ix → Ex
  | .sLL => (w 2).re + y * sum2 (fun i => sL i * sL i) +
      2 * sum2 (fun i => P i * sL i)
  | .sL i => half ((w 3).conj.part i) +
      y * sum2 (fun j => sL j * ss i j) + sum2 (fun j => P j * ss i j)
  | .ss ij => half (half ((w 4).conj.stf ij)) +
      y * sum2 (fun a => ss ij.fst a * ss ij.snd a)
  | .d i a =>
    (connN i.val -
      (connE 0 (i.val+1) + (connE 1 (i.val+1)).i).halfC).part a

def rhsL : iz → Ex
  | .F => k
  | .b j => f * (sum2 (fun i => (q i - P i) * E i j) + if j = 2 then cLN else 0)
  | .E i j => -sum2 (fun a => χ i a * E a j) + if j = 2 then cLE i else 0
  | .chi ij =>
    let i := ij.fst
    let j := ij.snd
    k * χ i j - sum2 (fun a => χ i a * χ a j)
      - y * (w 0).stf ij - if i = j then sLL else 0
  | .P i =>
    -y * (w 1).part i - sL i + sum2 (fun j => χ i j * (q j - P j))
  | .d i a =>
    (connL (i.val+1) - connE 0 i.val + (connE 1 i.val).i).part a

def scrN : ix → Ex
  | .d i a => (dz (d (.e 0)) i + (dz (d (.e 1)) i).i).halfC.part a
  | _ => 0

def scrL : iz → Ex
  | .d i a => (dx (d (.e 0)) i - (dx (d (.e 1)) i).i).part a
  | _ => 0

def rowN (i : ix) := d .N (.inl i) - (rhsN i + scrN i)
def rowL (i : iz) := d .L (.inr i) - (rhsL i + scrL i)

def rot (v : Fin 2 → Ex) (i : Fin 2) := if i = 0 then v 1 else -v 0

def rot3 (v : Fin 3 → Ex) (i : Fin 3) := if i = 0 then v 1 else if i = 1 then -v 0 else 0

def rot2 (v : Fin 2 → Fin 2 → Ex) (ij : Pair) :=
  rot (fun i => v i ij.snd) ij.fst + rot (v ij.fst) ij.snd

def vA : ix → Ex
  | .sLL => 0
  | .sL i => rot sL i
  | .ss ij => rot2 ss ij
  | .d i a => ((nat i.val - 2) •ᶜ (dx val i).i).part a

def vB : iz → Ex
  | .F => 0
  | .b j => rot3 b j
  | .E i j => rot (fun i => E i j) i + rot3 (E i) j
  | .chi ij => rot2 χ ij
  | .P i => rot P i
  | .d i a => ((nat i.val - 1) •ᶜ (dz val i).i).part a

def spinA (i : ix) := d .V (.inl i) - vA i
def spinB (i : iz) := d .V (.inr i) - vB i

def dupOf (r : Slot → Exp V) (i : Fin 3) :=
  dx r i.succ - dz r i.castSucc

def cross3 (v w : Fin 3 → Ex) (j : Fin 3) :=
  v (j+1) * w (j+2) - v (j+2) * w (j+1)

def lapse (i : Fin 2) :=
  d (.e i) (.inr .F) - P i - q i

def twist (i : Fin 2) (j : Fin 3) :=
  d .N (.inr (.E i j)) + (cross3 b (E i) j - d (.e i) (.inr (.b j))) * fi
    + sum2 (fun a => μ i a * E a j) - if j = 2 then cNE i else 0

def ric (i j : Fin 2) :=
  d .N (.inr (.chi (pair i j))) - d (.e i) (.inr (.P j))
    + sum2 (fun a => μ i a * χ a j) - P i * P j
    - (y * coul i j + ss i j)

def cop (i : Fin 2) :=
  d .L (.inl (.sL i)) - d (.e i) (.inl .sLL)
    - k * sL i + q i * sLL
    + 2 * sum2 (fun j => χ i j * sL j) + (w 1).part i

def cot (i j : Fin 2) :=
  d .L (.inl (.ss (pair i j))) - d (.e i) (.inl (.sL j))
    + sum2 (fun a => χ i a * ss a j)
    - q j * sL i + μ i j * sLL + coul j i

def gauss (j : Fin 3) :=
  d (.e 0) (.inr (.E 1 j)) - d (.e 1) (.inr (.E 0 j)) + cross3 (E 0) (E 1) j
    - if j = 2 then cEE else 0

def codazzi (j : Fin 2) :=
  d (.e 0) (.inr (.chi (pair 1 j))) - d (.e 1) (.inr (.chi (pair 0 j)))
    + q 1 * χ 0 j - q 0 * χ 1 j
    + y * rot (w 1).part j - rot sL j

def col :=
  d (.e 0) (.inl (.sL 1)) - d (.e 1) (.inl (.sL 0))
    - q 0 * sL 1 + q 1 * sL 0
    - sum2 (fun j => χ 0 j * ss 1 j - χ 1 j * ss 0 j) + (w 2).im

def coeScr (j : Fin 2) :=
  d (.e 0) (.inl (.ss (pair 1 j))) - d (.e 1) (.inl (.ss (pair 0 j)))
    - μ 0 j * sL 1 + μ 1 j * sL 0 + incoming j

/-! ## Equations

Compare `Defs`. Face/corner equation lists correspond to `OutAt`,
`InAt`, `CornerAt`, omitting determinant positivity. -/

open PolyProof.Eqs (single each)

def each1 {α : Type} [Choices α] (f : α → Exp V) : Eqs V :=
  each fun i => single (f i)

def each2 {α β : Type} [Choices α] [Choices β] (f : α → β → Exp V) : Eqs V :=
  each fun i => each1 (f i)

scoped infixr:35 " ⋏' " => Eqs.and

def unit := single (f * fi - 1)
def rowsL := each1 rowL
def rowsN := each1 rowN
def spin := each1 spinA ⋏' each1 spinB
def dup := each fun i => (dupOf val i).eqs
def incomingRes := each1 lapse ⋏' each2 twist ⋏' each2 ric
def symCot := each2 fun i j => cot i j + cot j i
def outRes := each1 cop ⋏' symCot
def sectionRes := each1 gauss ⋏' each1 codazzi
def sectionCot := single col ⋏' each1 coeScr
def corner := sectionRes ⋏' sectionCot

def outFace := spin ⋏' dup ⋏' rowsL ⋏' outRes
def inFace := spin ⋏' dup ⋏' rowsN ⋏' incomingRes

/-! ## Commutation -/

def skew : Dir → Dir → Dir → Ex
  | .L, .N, .N => -k
  | .L, .N, .e a => q a - P a
  | .L, .N, .V => cLN
  | .L, .e a, .e j => -χ a j
  | .L, .e a, .V => cLE a
  | .N, .e a, .N => P a + q a
  | .N, .e a, .e j => -μ a j
  | .N, .e a, .V => cNE a
  | .e 0, .e 1, .V => cEE
  | .V, .e a, .e j => eps a j
  | _, _, _ => 0

/-- Prescribed structure coefficients of the lifted frame. -/
def bracket (r s t : Dir) := skew r s t - skew s r t

def sumDir (g : Dir → Exp V) := g .L + g .N + g (.e 0) + g (.e 1) + g .V

/-- Commutation rule on the state using this bracket. -/
def commDiff (r s : Dir) (i : Slot) :=
  dd r s i - dd s r i - up (sumDir fun t => bracket r s t * d t i)

/-- Index of background frame: U, Y, Ωj. -/
abbrev Key := Fin 2 ⊕ Fin 3

/-- Components of each lifted vector in background frame. -/
def component : Dir → Key → Ex
  | .L, .inl a => if a = 0 then 0 else -1
  | .N, .inl a => if a = 0 then fi else 0
  | .N, .inr j => fi * b j
  | .e i, .inr j => E i j
  | .V, .inr j => if j = 2 then 1 else 0
  | _, _ => 0

def dComponent (r : Dir) : Dir → Key → Ex
  | .N, .inl a => if a = 0 then -fi * d r (.inr .F) else 0
  | .N, .inr j => -fi * d r (.inr .F) * b j + fi * d r (.inr (.b j))
  | .e i, .inr j => d r (.inr (.E i j))
  | _, _ => 0

def strike (r s : Dir) : Key → Ex
  | .inl _ => 0
  | .inr j => cross3 (component r ∘ Sum.inr) (component s ∘ Sum.inr) j

def rawBracket (r s : Dir) (k : Key) :=
  dComponent r s k - dComponent s r k + strike r s k

/-- Actual minus prescribed bracket, in background components. -/
def delta (r s : Dir) (k : Key) :=
  rawBracket r s k - sumDir (fun t => bracket r s t * component t k)

/-- Equations of the full system. -/
def complete := outFace ⋏' inFace ⋏' corner

/-- Vanishing of all frame-bracket defects. -/
def flatBracket := each fun r => each2 (delta r)

end Formal
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.DN
