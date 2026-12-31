module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Price: certificates and data types

The `K` namespace contains primitives used to construct the proof terms. Other code
here defines the data types for normalization and search, and methods to construct
corresponding proofs from those primitives.

Sections:

* Sparse polynomial arithmetic with proofs (`K.Adds`, `K.Muls`, `Poly`).
* Representing normalized inequalities and the formulas that supply them (`K.Pos`,
  `Lit`, `Form`).
* Logarithmic coordinates for multiplicative reasoning (`K.Log`, `Witness`).
* Further special-purpose lemmas for preprocessing.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price

set_option autoImplicit false

public section

/-!
## Price polynomial normalization primitives

Normal forms are sums of monomials with rational coefficients, using
`term c m t` for `c*m + t`, `fac x n m` for `x^n * m`. Lemmas below prove additions by sorted
merge (and similarly multiplication). The kernel sees applications of fixed-arity lemmas and
a few closed natural-number computations checking rationals by cross multiplication.
-/

@[expose] noncomputable section
namespace K

/-- Rational encoded as `(pos - neg) / (d + 1)`. -/
structure Co where
  pos : Nat
  neg : Nat
  d   : Nat

def Co.val (c : Co) : ℝ :=
  (c.pos - (c.neg : ℝ)) / (c.d + 1 : ℝ)

def Co.addOK (a b c : Co) : Bool :=
  let i := Nat.add a.d 1
  let j := Nat.add b.d 1
  let k := Nat.add c.d 1
  (a.pos * j + b.pos * i) * k + c.neg * (i * j) ==
  (a.neg * j + b.neg * i) * k + c.pos * (i * j)

def Co.mulOK (a b c : Co) : Bool :=
  let i := Nat.add a.d 1
  let j := Nat.add b.d 1
  let k := Nat.add c.d 1
  (a.pos * b.pos + a.neg * b.neg) * k + c.neg * (i * j) ==
  (a.pos * b.neg + a.neg * b.pos) * k + c.pos * (i * j)

theorem Co.add (a b c : Co) (h : a.addOK b c = true) : a.val + b.val = c.val := by
  unfold Co.addOK at h
  simp only [Nat.add_eq, beq_iff_eq] at h
  have H := congrArg (Nat.cast (R := ℝ)) h
  push_cast at H
  unfold val
  field_simp
  linarith only [H]

theorem Co.mul (a b c : Co) (h : a.mulOK b c = true) : a.val * b.val = c.val := by
  unfold Co.mulOK at h
  simp only [Nat.add_eq, beq_iff_eq] at h
  have H := congrArg (Nat.cast (R := ℝ)) h
  push_cast at H
  unfold val
  field_simp
  linarith only [H]

@[simp] theorem Co.val_zero : Co.val ⟨0, 0, 0⟩ = 0 := by simp [Co.val]
@[simp] theorem Co.val_one : Co.val ⟨1, 0, 0⟩ = 1 := by simp [Co.val]

def term (c : Co) (m t : ℝ) : ℝ := c.val * m + t
def fac (x : ℝ) (n : Nat) (m : ℝ) : ℝ := x ^ n * m
def Adds (x y z : ℝ) : Prop := x + y = z
def Muls (x y z : ℝ) : Prop := x * y = z

-- Encode negation on coefficients just by flipping fields.

def Co.flip (a : Co) : Co := ⟨a.neg, a.pos, a.d⟩

namespace Adds

theorem nilL (x : ℝ) : Adds 0 x x := zero_add _
theorem nilR (x : ℝ) : Adds x 0 x := add_zero _

theorem skipL (a : Co) (m x y z : ℝ) (h : Adds x y z) :
    Adds (term a m x) y (term a m z) := by
  unfold Adds term at *
  rw [add_assoc, h]

theorem skipR (a : Co) (m x y z : ℝ) (h : Adds x y z) :
    Adds x (term a m y) (term a m z) := by
  unfold Adds term at *
  rw [add_left_comm, h]

theorem combine (a b c : Co) (m x y z : ℝ) (hc : a.addOK b c = true) (h : Adds x y z) :
    Adds (term a m x) (term b m y) (term c m z) := by
  unfold Adds term at *
  rw [add_add_add_comm, ← add_mul, Co.add _ _ _ hc, h]

theorem cancel (a : Co) (m x y z : ℝ) (h : Adds x y z) :
    Adds (term a m x) (term a.flip m y) z := by
  unfold Adds term at *
  have e : a.val + a.flip.val = 0 := by
    unfold Co.val
    simp only [Co.flip]
    rw [← add_div, sub_add_sub_cancel, sub_self, zero_div]
  rw [add_add_add_comm, ← add_mul, e, zero_mul, zero_add, h]

end Adds

namespace Muls

theorem unitL (x : ℝ) : Muls 1 x x := one_mul _
theorem unitR (x : ℝ) : Muls x 1 x := mul_one _

theorem skipL (a : ℝ) (n : Nat) (x y z : ℝ) (h : Muls x y z) :
    Muls (fac a n x) y (fac a n z) := by
  unfold Muls fac at *
  rw [mul_assoc, h]

theorem skipR (a : ℝ) (n : Nat) (x y z : ℝ) (h : Muls x y z) :
    Muls x (fac a n y) (fac a n z) := by
  unfold Muls fac at *
  rw [mul_left_comm, h]

theorem combine (a : ℝ) (i j : Nat) (x y z : ℝ) (h : Muls x y z) :
    Muls (fac a i x) (fac a j y) (fac a (Nat.add i j) z) := by
  unfold Muls fac at *
  rw [mul_mul_mul_comm, h, ← pow_add]
  rfl

theorem zeroL (x : ℝ) : Muls 0 x 0 := zero_mul _
theorem zeroR (x : ℝ) : Muls x 0 0 := mul_zero _

theorem byTerm (a b c : Co) (m n k x y : ℝ) (hc : a.mulOK b c = true)
    (hk : Muls m n k) (h : Muls (term a m 0) x y) :
    Muls (term a m 0) (term b n x) (term c k y) := by
  unfold Muls term at *
  rw [mul_add, h, add_zero, mul_mul_mul_comm, Co.mul _ _ _ hc, hk]

theorem times (a : Co) (m x y s t z : ℝ) (hs : Muls (term a m 0) y s)
    (ht : Muls x y t) (hz : Adds s t z) : Muls (term a m x) y z := by
  unfold Muls term Adds at *
  rw [add_zero] at hs
  rw [add_mul, hs, ht, hz]

theorem swap (x y z : ℝ) (h : Muls x y z) : Muls y x z := by
  unfold Muls
  rw [mul_comm]
  exact h

end Muls

/-- The raw expression `x` normalizes to polynomial `y`. -/
def N (x y : ℝ) : Prop := x = y

namespace N

theorem atom (x : ℝ) : N x (term ⟨1, 0, 0⟩ (fac x 1 1) 0) := by simp [N, term, fac]
theorem zero : N 0 0 := rfl
theorem one : N 1 (term ⟨1, 0, 0⟩ 1 0) := by simp [N, term]
theorem castNat (n : ℕ) : N n (term ⟨n, 0, 0⟩ 1 0) := by simp [N, term, Co.val]
theorem castZero : N (0 : ℕ) 0 := Nat.cast_zero

theorem rewrite (x y a : ℝ) (e : x = y) (h : N y a) : N x a := Eq.trans e h

theorem add (x y a b c : ℝ) (hx : N x a) (hy : N y b) (h : Adds a b c) :
    N (x + y) c := by cases hx; cases hy; exact h

theorem sub (x y a b c : ℝ) (hx : N x a) (hy : N y b) (h : Adds b c a) :
    N (x - y) c := by cases hx; cases hy; exact sub_eq_iff_eq_add'.mpr (Eq.symm h)

theorem neg (x a b : ℝ) (hx : N x a) (h : Adds a b 0) : N (-x) b := by
  cases hx
  exact neg_eq_of_add_eq_zero_right h

theorem mul (x y a b c : ℝ) (hx : N x a) (hy : N y b) (h : Muls a b c) :
    N (x * y) c := by cases hx; cases hy; exact h

theorem powZero (x : ℝ) : N (x ^ 0) (term ⟨1, 0, 0⟩ 1 0) := by rw [pow_zero]; exact one

theorem powOne (x a : ℝ) (h : N x a) : N (x ^ 1) a := by rw [pow_one]; exact h

theorem powDouble (x a b : ℝ) (i : ℕ) (hx : N (x ^ i) a) (h : Muls a a b) :
    N (x ^ (2 * i)) b := by
  rw [two_mul, pow_add]
  exact mul _ _ _ _ _ hx hx h

theorem powSucc (x a b c : ℝ) (i : ℕ) (hx : N x a) (hy : N (x ^ i) b) (h : Muls b a c) :
    N (x ^ (i + 1)) c := by
  rw [pow_succ]
  exact mul _ _ _ _ _ hy hx h

theorem invZero (x : ℝ) (hx : N x 0) : N x⁻¹ 0 := by
  unfold N at *
  rw [hx, inv_zero]

theorem inv (x : ℝ) (a b : Co) (hx : N x (term a 1 0))
    (e : a.mulOK b ⟨1, 0, 0⟩ = true) : N x⁻¹ (term b 1 0) := by
  unfold N at *
  rw [hx]
  simp only [term, mul_one, add_zero]
  exact inv_eq_of_mul_eq_one_right (by simpa using Co.mul _ _ _ e)

theorem powAtom (x : ℝ) (i : ℕ) : N (x ^ i) (term ⟨1, 0, 0⟩ (fac x i 1) 0) := by
  simp [N, term, fac]

end N

end K
end

/-!
## Sparse polynomial datatype and normalization proof expressions

Atoms are numbered, with a fixed representative expression per ID for a tactic run.
Monomials are (atom, exponent) lists, strictly decreasing atom IDs, positive exponents.
Polynomials are (monomial, rational) lists, strictly decreasing monomials
(lexicographically, largest variable most significant), nonzero coefficients.
So both multiplication by a nonzero term and merge-addition preserve normal form.

We want the arithmetic to run independently of (the potentially substantial cost of)
rendering the proof. `addsCert` and `mulsCert` replay operations as needed to get their
`K.Adds` and `K.Muls` proofs. In particular higher-level code can keep these proof
computations under thunks; see e.g. `Fact.add` below.
-/

meta section
open Lean Qq

structure Atom where
  id : Nat
  e : Expr
  deriving Inhabited

instance : BEq Atom := ⟨fun a b => a.id == b.id⟩
instance : Hashable Atom := ⟨fun a => hash a.id⟩
instance : Ord Atom := ⟨fun a b => compare a.id b.id⟩

-- Largest atom first.

abbrev Mon := List (Atom × Nat)
abbrev Poly := List (Mon × Rat)

def Mon.poly (m : Mon) : Poly := [(m, 1)]

def Mon.degree (m : Mon) : Nat := m.foldl (fun t i => t + i.2) 0

def Mon.cmp : Mon → Mon → Ordering :=
  List.compareLex fun (a, i) (b, j) => (compare a b).then (compare i j)

private partial def mergeExps (f : Nat → Nat → Nat) (x y : Mon) : Mon :=
  match x, y with
  | [], _ => y
  | _, [] => x
  | (a, i) :: as, (b, j) :: bs =>
    match compare a b with
    | .gt => (a, i) :: mergeExps f as y
    | .lt => (b, j) :: mergeExps f x bs
    | .eq => (a, f i j) :: mergeExps f as bs

def Mon.mul (x y : Mon) : Mon := mergeExps (· + ·) x y
def Mon.lcm (x y : Mon) : Mon := mergeExps max x y

partial def Mon.div? (x y : Mon) : Option Mon :=
  match x, y with
  | _, [] => some x
  | [], _ => none
  | (a, i) :: as, (b, j) :: bs =>
    match compare a b with
    | .gt => (div? as y).map ((a, i) :: ·)
    | .lt => none
    | .eq =>
      if i == j then div? as bs
      else if i < j then none
      else (div? as bs).map ((a, i - j) :: ·)

namespace Poly

def const (c : Rat) : Poly := if c == 0 then [] else [([], c)]

def const? : Poly → Option Rat
  | [] => some 0
  | [([], c)] => some c
  | _ => none

def neg (p : Poly) : Poly := p.map fun (m, c) => (m, -c)
def scale (c : Rat) (p : Poly) : Poly :=
  if c == 1 then p
  else if c == 0 then []
  else p.map fun (m, d) => (m, c * d)

partial def add (x y : Poly) : Poly :=
  match x, y with
  | [], _ => y
  | _, [] => x
  | (m, a) :: as, (n, b) :: bs =>
    match Mon.cmp m n with
    | .gt => (m, a) :: add as y
    | .lt => (n, b) :: add x bs
    | .eq =>
      let c := a + b
      if c == 0 then add as bs else (m, c) :: add as bs

def byTerm (m : Mon) (a : Rat) (p : Poly) : Poly :=
  p.map fun (n, b) => (m.mul n, a * b)

def mulAux : Poly → Poly → Poly
  | [], _ => []
  | (m, a) :: xs, y => add (byTerm m a y) (mulAux xs y)

def mul (x y : Poly) := if x.length ≤ y.length then mulAux x y else mulAux y x

end Poly

-- Expression helpers.

def zeroE : Expr := q((0 : ℝ))
def oneE : Expr := q((1 : ℝ))
def realE : Expr := q(ℝ)
def yesE : Expr := q((rfl : true = true))
abbrev nE := mkRawNatLit

def coE (x : Rat) : Expr :=
  mkApp3 (mkConst ``K.Co.mk) (nE x.num.toNat) (nE (-x.num).toNat) (nE (x.den - 1))

def termE (c m t : Expr) := mkApp3 (mkConst ``K.term) c m t
private def factorE (x : Atom) (i : Nat) (m : Expr) :=
  mkApp3 (mkConst ``K.fac) x.e (nE i) m

def Mon.expr : Mon → Expr
  | [] => oneE
  | (x, i) :: xs => factorE x i (Mon.expr xs)

def Poly.expr : Poly → Expr
  | [] => zeroE
  | (m, c) :: ts => termE (coE c) m.expr (Poly.expr ts)

/-- `proof` of `K.Adds x y z` or `K.Muls x y z`, with the three expressions themselves;
carry those up the recursion so we can reuse instead of repeatedly quoting. -/
structure BinCert where
  x : Expr
  y : Expr
  z : Expr
  proof : Expr
  deriving Inhabited

partial def addsCert (x y : Poly) : BinCert :=
  match x, y with
  | [], _ => let b := y.expr; ⟨zeroE, b, b, mkApp (mkConst ``K.Adds.nilL) b⟩
  | _, [] => let a := x.expr; ⟨a, zeroE, a, mkApp (mkConst ``K.Adds.nilR) a⟩
  | (m, a) :: as, (n, b) :: bs =>
    match Mon.cmp m n with
    | .gt =>
      let r := addsCert as y
      let a := coE a; let m := m.expr
      ⟨termE a m r.x, r.y, termE a m r.z,
       mkApp6 (mkConst ``K.Adds.skipL) a m r.x r.y r.z r.proof⟩
    | .lt =>
      let r := addsCert x bs
      let b := coE b; let n := n.expr
      ⟨r.x, termE b n r.y, termE b n r.z,
       mkApp6 (mkConst ``K.Adds.skipR) b n r.x r.y r.z r.proof⟩
    | .eq =>
      let r := addsCert as bs
      let c := a + b
      let a := coE a; let b := coE b; let m := m.expr
      let x := termE a m r.x; let y := termE b m r.y
      if c == 0 then
        ⟨x, y, r.z, mkApp6 (mkConst ``K.Adds.cancel) a m r.x r.y r.z r.proof⟩
      else
        let c := coE c
        ⟨x, y, termE c m r.z,
         mkApp9 (mkConst ``K.Adds.combine) a b c m r.x r.y r.z yesE r.proof⟩

private partial def monCert (x y : Mon) : BinCert :=
  match x, y with
  | [], _ => let b := y.expr; ⟨oneE, b, b, mkApp (mkConst ``K.Muls.unitL) b⟩
  | _, [] => let a := x.expr; ⟨a, oneE, a, mkApp (mkConst ``K.Muls.unitR) a⟩
  | (a, i) :: as, (b, j) :: bs =>
    match compare a b with
    | .gt =>
      let r := monCert as y
      ⟨factorE a i r.x, r.y, factorE a i r.z,
       mkApp6 (mkConst ``K.Muls.skipL) a.e (nE i) r.x r.y r.z r.proof⟩
    | .lt =>
      let r := monCert x bs
      ⟨r.x, factorE b j r.y, factorE b j r.z,
       mkApp6 (mkConst ``K.Muls.skipR) b.e (nE j) r.x r.y r.z r.proof⟩
    | .eq =>
      let r := monCert as bs
      ⟨factorE a i r.x, factorE b j r.y, factorE a (i + j) r.z,
       mkApp7 (mkConst ``K.Muls.combine) a.e (nE i) (nE j) r.x r.y r.z r.proof⟩

-- Multiply by zero.

private def byZero (x : Expr) : BinCert := ⟨x, zeroE, zeroE, mkApp (mkConst ``K.Muls.zeroR) x⟩

-- Distribute a term against a polynomial.

private def byTerm (m : Mon) (a : Rat) : Poly → BinCert
  | [] => byZero (termE (coE a) m.expr zeroE)
  | (n, b) :: bs =>
    let r := byTerm m a bs
    let c := coE (a * b)
    let b := coE b
    let f := monCert m n
    ⟨r.x, termE b f.y r.y, termE c f.z r.z,
     mkApp (mkApp10 (mkConst ``K.Muls.byTerm) (coE a) b c f.x f.y f.z r.y r.z yesE f.proof)
       r.proof⟩

private def mulBoth : Poly → Poly → Poly × BinCert
  | [], y =>
    let b := y.expr
    ([], ⟨zeroE, b, zeroE, mkApp (mkConst ``K.Muls.zeroL) b⟩)
  | (m, a) :: xs, y =>
    let t := byTerm m a y
    let u := Poly.byTerm m a y
    if xs.isEmpty then (u, t)
    else
      let (v, h) := mulBoth xs y
      let r := addsCert u v
      let a := coE a; let m := m.expr
      (u.add v, ⟨termE a m h.x, h.y, r.z,
       mkApp10 (mkConst ``K.Muls.times) a m h.x h.y r.x r.y r.z t.proof h.proof r.proof⟩)

def mulsCert (x y : Poly) : BinCert :=
  if y.isEmpty then byZero x.expr
  else if x.length ≤ y.length then (mulBoth x y).2
  else
    let r := (mulBoth y x).2
    ⟨r.y, r.x, r.z, mkApp4 (mkConst ``K.Muls.swap) r.x r.y r.z r.proof⟩

end

/-!
## Price literals and formulas

Input is reduced to positive Boolean combinations of (strict or weak) polynomial inequalities.
Formula nodes remember their raw proposition to abstract over when branching and how to derive the
children from it. Search maintains proved literals with lazy proof expressions.
-/

@[expose] noncomputable section
namespace K

def Pos (strict : Bool) (x : ℝ) : Prop := if strict then 0 < x else 0 ≤ x

namespace Pos

theorem one : Pos true (term ⟨1, 0, 0⟩ 1 0) := by simp [Pos, term]

theorem le (x y a b p : ℝ) (hx : N x a) (hy : N y b)
    (e : Adds a p b) (h : x ≤ y) : Pos false p := by
  cases hx; cases hy; cases e
  exact nonneg_of_le_add_right h

theorem lt (x y a b p : ℝ) (hx : N x a) (hy : N y b)
    (e : Adds a p b) (h : x < y) : Pos true p := by
  cases hx; cases hy; cases e
  exact pos_of_lt_add_right h

theorem scale (s : Bool) (a b : ℝ) (c : Co)
    (e : c.neg.blt c.pos = true) (h : Pos s a) (m : Muls (term c 1 0) a b) : Pos s b := by
  have g : (c.neg : ℝ) < c.pos := by exact_mod_cast Nat.blt_eq.mp e
  have p : 0 < term c 1 0 := by
    simp only [term, Co.val, mul_one, add_zero]
    exact div_pos (sub_pos.mpr g) (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one)
  cases m
  cases s
  · exact mul_nonneg p.le h
  · exact mul_pos p h

theorem add (s t : Bool) (a b c : ℝ) (ha : Pos s a) (hb : Pos t b) (e : Adds a b c) :
    Pos (s || t) c := by
  cases e
  cases s <;> cases t
  · exact add_nonneg ha hb
  · exact add_pos_of_nonneg_of_pos ha hb
  · exact add_pos_of_pos_of_nonneg ha hb
  · exact add_pos ha hb

theorem mul (s t : Bool) (a b c : ℝ) (ha : Pos s a) (hb : Pos t b) (e : Muls a b c) :
    Pos (s && t) c := by
  cases e
  cases s <;> cases t <;> simp only [Pos, Bool.false_and, Bool.true_and,
    Bool.false_eq_true, ↓reduceIte] at *
  · exact mul_nonneg ha hb
  · exact mul_nonneg ha hb.le
  · exact mul_nonneg ha.le hb
  · exact mul_pos ha hb

theorem square (a b : ℝ) (e : Muls a a b) : Pos false b := by cases e; exact mul_self_nonneg _

theorem conflict (h : Pos true 0) : False := lt_irrefl (0 : ℝ) h

theorem weaken (x : ℝ) (h : Pos true x) : Pos false x := le_of_lt h

end Pos

end K
end

meta section
open Lean

structure Lit where
  p : Poly
  strict : Bool
  deriving Inhabited, BEq, Hashable

def Lit.expr (l : Lit) := mkApp2 (mkConst ``K.Pos) (toExpr l.strict) l.p.expr

/-- Proof of the `K.Pos` expression denoted by the literal. -/
structure Fact extends Lit where
  proof : Thunk Expr
  deriving Inhabited

namespace Fact

def one : Fact := ⟨⟨Poly.const 1, true⟩, Thunk.mk fun _ => mkConst ``K.Pos.one⟩

/-- `c` positive. -/
def scale (c : Rat) (a : Fact) : Fact :=
  if c == 1 then a else
    let b := a.p.scale c
    ⟨⟨b, a.strict⟩, Thunk.mk fun _ =>
      let r := mulsCert (Poly.const c) a.p
      mkApp7 (mkConst ``K.Pos.scale)
        (toExpr a.strict) r.y r.z (coE c) yesE a.proof.get r.proof⟩

def add (a b : Fact) : Fact :=
  ⟨⟨a.p.add b.p, a.strict || b.strict⟩, Thunk.mk fun _ =>
    let r := addsCert a.p b.p
    mkApp8 (mkConst ``K.Pos.add) (toExpr a.strict) (toExpr b.strict)
      r.x r.y r.z a.proof.get b.proof.get r.proof⟩

def mul (a b : Fact) : Fact :=
  let c := a.p.mul b.p
  ⟨⟨c, a.strict && b.strict⟩, Thunk.mk fun _ =>
    let r := mulsCert a.p b.p
    mkApp8 (mkConst ``K.Pos.mul) (toExpr a.strict) (toExpr b.strict)
      r.x r.y r.z a.proof.get b.proof.get r.proof⟩

def square (p : Poly) : Fact :=
  let q := p.mul p
  ⟨⟨q, false⟩, Thunk.mk fun _ =>
    let r := mulsCert p p
    mkApp3 (mkConst ``K.Pos.square) r.x r.z r.proof⟩

def conflict (f : Fact) : Expr := mkApp (mkConst ``K.Pos.conflict) f.proof.get

end Fact

/-- Encoding a consequence of `raw`.
`mk` maps a proof of `raw` to that of a literal or the child. For `both`/`either`, `raw`
itself is (definitionally) a conjunction/disjunction of the child propositions.
`skip` means no constraint (the `raw` proof won't be used). -/
inductive Form where
  | skip (raw : Expr)
  | leaf (raw : Expr) (l : Lit) (mk : Expr → Expr)
  | step (raw : Expr) (p : Form) (mk : Expr → Expr)
  | both (raw : Expr) (p q : Form)
  | either (raw : Expr) (p q : Form)
  deriving Inhabited

def Form.raw : Form → Expr
  | .skip r | .leaf r .. | .step r .. | .both r .. | .either r .. => r

def Form.eval (ev : Lit → Bool) : Form → Bool
  | .skip _ => true
  | .leaf _ l _ => ev l
  | .step _ p _ => p.eval ev
  | .both _ p q => p.eval ev && q.eval ev
  | .either _ p q => p.eval ev || q.eval ev

structure Assertion where
  form : Form
  proof : Expr

end

/-!
## Price log coordinates

Every nonzero real has a logarithm of its absolute value. A witness `Log x l`
asserts that if x is nonzero, this logarithm is l. These witnesses compose
under multiplication entirely linearly and **without** sign or nonzero guards.
The same goes for division, absolute value, and natural or integer powers.
Real powers need just one guard, that the base be nonnegative.

Thus we can compute such a witness for every term seen during parsing. When
comparing two terms of the same (strict) sign, a rule allows us to infer a
corresponding inequality on their log coordinates.

We also realize that there are *nonlinear* interactions, e.g. a variable
exponent multiplies a log coordinate. So we keep everything in the same
polynomial solver; it may try to multiply inequalities it knows by that
exponent.
-/

namespace K

def Log (x l : ℝ) : Prop := x ≠ 0 → Real.log x = l

namespace Log

theorem atom (x l : ℝ) (h : N (Real.log x) l) : Log x l := fun _ => h

theorem rewrite (x y l : ℝ) (h : x = y) (e : Log y l) : Log x l := by subst x; exact e

theorem normalize (x a l : ℝ) (h : N x a) (e : Log x l) : Log a l := by cases h; exact e

theorem one : Log 1 0 := fun _ => Real.log_one

theorem mul (x y l m n : ℝ) (hx : Log x l) (hy : Log y m) (e : Adds l m n) :
    Log (x * y) n := by
  intro h
  obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.mp h
  rw [Real.log_mul h₁ h₂, hx h₁, hy h₂]
  exact e

theorem neg (x l : ℝ) (hx : Log x l) : Log (-x) l := by
  intro h; rw [Real.log_neg_eq_log]; exact hx (neg_ne_zero.mp h)

theorem absVal (x l : ℝ) (hx : Log x l) : Log |x| l := by
  intro h; rw [Real.log_abs]; exact hx (abs_ne_zero.mp h)

theorem inv (x l m : ℝ) (hx : Log x l) (e : Adds l m 0) : Log x⁻¹ m := by
  intro h
  rw [Real.log_inv, hx (by simpa using h)]
  exact neg_eq_of_add_eq_zero_right e

theorem pow (x : ℝ) (y : ℕ) (l b m : ℝ) (hx : Log x l) (hy : N y b) (e : Muls b l m) :
    Log (x ^ y) m := by
  cases hy; cases e
  intro h
  by_cases hy : y = 0
  · simp [hy]
  rw [Real.log_pow, hx (by rintro rfl; exact h (zero_pow hy))]

theorem zpow (x : ℝ) (y : ℤ) (l b m : ℝ) (hx : Log x l) (hy : N y b) (e : Muls b l m) :
    Log (x ^ y) m := by
  cases hy; cases e
  intro h
  by_cases hy : y = 0
  · simp [hy]
  rw [Real.log_zpow, hx (by rintro rfl; exact h (zero_zpow _ hy))]

theorem exp (x l : ℝ) (h : N x l) : Log (Real.exp x) l := by
  intro; rw [Real.log_exp]; exact h

theorem sqrt (x l m : ℝ) (h : Log x l) (e : Adds m m l) : Log (Real.sqrt x) m := by
  intro g
  have p : 0 < x := Real.sqrt_pos.mp ((Real.sqrt_nonneg x).lt_of_ne' g)
  cases e
  rw [Real.log_sqrt p.le, h p.ne', add_self_div_two]

theorem rpow (x y l a b m : ℝ) (hx : Log x l) (hx' : N x a) (hy : N y b) (e : Muls b l m)
    (g : Pos false a) : Log (x ^ y) m := by
  cases hx'; cases hy; cases e
  intro h
  by_cases hy : y = 0
  · simp [hy]
  have p : 0 < x := lt_of_le_of_ne' g (by rintro rfl; exact h (Real.zero_rpow hy))
  rw [Real.log_rpow p, hx p.ne']

theorem cmp (s : Bool) (x y l m d e : ℝ) (hx : Log x l) (hy : Log y m)
    (v : Adds x d y) (w : Adds l e m) (p : Pos true x) (q : Pos s d) : Pos s e := by
  change 0 < x at p
  cases v; cases w
  cases s
  · have c : x ≤ x + d := le_add_of_nonneg_right q
    have g := Real.log_le_log p c
    rw [hx p.ne', hy (p.trans_le c).ne'] at g
    exact nonneg_of_le_add_right g
  · have c : x < x + d := lt_add_of_pos_right _ q
    have g := Real.log_lt_log p c
    rw [hx p.ne', hy (p.trans c).ne'] at g
    exact pos_of_lt_add_right g

-- negative counterpart via negation and cmp

theorem flipped (x y l : ℝ) (e : Adds x y 0) (h : Log x l) : Log y l := by
  rw [← neg_eq_of_add_eq_zero_right e]
  exact neg x l h

end Log

end K

meta section
open Lean

/-- A normalized value, with proof of `N e p`. -/
structure Normal where
  p : Poly
  proof : Thunk Expr
  deriving Inhabited

/-- A premise stored along with its placeholder variable. -/
structure Guard where
  l : Lit
  v : Expr

instance : BEq Guard := ⟨fun a b => a.v == b.v⟩

/-- A conditional cut. -/
structure Rule where
  premises : List Lit
  conclusion : Lit
  derive : (Lit → Expr) → Expr

/-- Proof of `Log e l` under guard hypotheses. -/
structure Witness where
  l : Poly
  guards : List Guard
  proof : Thunk Expr
  deriving Inhabited

namespace Witness

def atom (x : Expr) (z : Normal) : Witness :=
  ⟨z.p, [], Thunk.mk fun _ => mkApp3 (mkConst ``K.Log.atom) x z.p.expr z.proof.get⟩

def rewrite (x y h : Expr) (w : Witness) : Witness :=
  {w with proof := Thunk.mk fun _ =>
    mkApp5 (mkConst ``K.Log.rewrite) x y w.l.expr h w.proof.get}

def normalize (x : Expr) (a : Normal) (w : Witness) : Witness :=
  {w with proof := Thunk.mk fun _ =>
    mkApp5 (mkConst ``K.Log.normalize) x a.p.expr w.l.expr a.proof.get w.proof.get}

def one : Witness := ⟨[], [], Thunk.mk fun _ => mkConst ``K.Log.one⟩

def mul (x y : Expr) (v w : Witness) : Witness :=
  ⟨v.l.add w.l, v.guards ∪ w.guards, Thunk.mk fun _ =>
    let r := addsCert v.l w.l
    mkApp8 (mkConst ``K.Log.mul) x y r.x r.y r.z v.proof.get w.proof.get r.proof⟩

def negOrAbs (thm : Name) (x : Expr) (w : Witness) : Witness :=
  {w with proof := Thunk.mk fun _ =>
    mkApp3 (mkConst thm) x w.l.expr w.proof.get}

def inv (x : Expr) (w : Witness) : Witness :=
  let m := w.l.neg
  ⟨m, w.guards, Thunk.mk fun _ =>
    let r := addsCert w.l m
    mkApp5 (mkConst ``K.Log.inv) x r.x r.y w.proof.get r.proof⟩

def pow (thm : Name) (x y : Expr) (w : Witness) (b : Normal) : Witness :=
  let m := b.p.mul w.l
  ⟨m, w.guards, Thunk.mk fun _ =>
    let r := mulsCert b.p w.l
    mkApp8 (mkConst thm) x y r.y r.x r.z w.proof.get b.proof.get r.proof⟩

def exp (x : Expr) (a : Normal) : Witness :=
  ⟨a.p, [], Thunk.mk fun _ => mkApp3 (mkConst ``K.Log.exp) x a.p.expr a.proof.get⟩

def sqrt (x : Expr) (w : Witness) : Witness :=
  let m := w.l.scale (1 / 2)
  ⟨m, w.guards, Thunk.mk fun _ =>
    let r := addsCert m m
    mkApp5 (mkConst ``K.Log.sqrt) x r.z r.x w.proof.get r.proof⟩

def rpow (x y : Expr) (w : Witness) (a b : Normal) (var : Expr) : Witness :=
  let m := b.p.mul w.l
  ⟨m, ⟨⟨a.p, false⟩, var⟩ :: w.guards, Thunk.mk fun _ =>
    let r := mulsCert b.p w.l
    mkApp (mkApp10 (mkConst ``K.Log.rpow) x y r.y a.p.expr r.x r.z
      w.proof.get a.proof.get b.proof.get r.proof) var⟩

def flipped (a : Poly) (w : Witness) : Witness :=
  {w with proof := Thunk.mk fun _ =>
    let r := addsCert a a.neg
    mkApp5 (mkConst ``K.Log.flipped) r.x r.y w.l.expr r.proof w.proof.get}

def instantiate (w : Witness) (pr : Lit → Expr) : Expr :=
  if w.guards.isEmpty then w.proof.get else
    let gs := w.guards.toArray
    w.proof.get.replaceFVars (gs.map (·.v)) (gs.map fun g => pr g.l)

def cmp (s : Bool) (a b : Poly) (v w : Witness) : Rule :=
  let p := (⟨a, true⟩ : Lit)
  let q := (⟨b.add a.neg, s⟩ : Lit)
  let e := w.l.add v.l.neg
  ⟨q :: p :: (v.guards ++ w.guards).map (·.l), ⟨e, s⟩, fun pr =>
    let r := addsCert a q.p
    let t := addsCert v.l e
    mkAppN (mkConst ``K.Log.cmp)
      #[toExpr s, r.x, r.z, t.x, t.z, r.y, t.y,
        v.instantiate pr, w.instantiate pr, r.proof, t.proof, pr p, pr q]⟩

end Witness
end

/-!
## Price preprocessing lemmas

Rewrites on real terms, reductions to real arithmetic, and inequalities for standard operations.
-/

namespace K

-- Natural-number casts

theorem natSucc (a : ℕ) : ((a + 1 : ℕ) : ℝ) = a + 1 := Nat.cast_succ _
theorem natAdd (a b : ℕ) : ((a + b : ℕ) : ℝ) = a + b := Nat.cast_add ..
theorem natMul (a b : ℕ) : ((a * b : ℕ) : ℝ) = (a : ℝ) * b := Nat.cast_mul ..
theorem natPow (a b : ℕ) : ((a ^ b : ℕ) : ℝ) = (a : ℝ) ^ b := Nat.cast_pow ..
theorem natMin (a b : ℕ) : ((min a b : ℕ) : ℝ) = min (a : ℝ) b := Nat.cast_min ..
theorem natMax (a b : ℕ) : ((max a b : ℕ) : ℝ) = max (a : ℝ) b := Nat.cast_max ..

theorem natSub (a b : ℕ) : ((a - b : ℕ) : ℝ) = max ((a : ℝ) - b) 0 := by
  rcases le_total b a with h | h
  · rw [max_eq_left (sub_nonneg.mpr (by exact_mod_cast h)), Nat.cast_sub h]
  · rw [max_eq_right (sub_nonpos.mpr (by exact_mod_cast h)), Nat.sub_eq_zero_of_le h, Nat.cast_zero]

theorem natMod (a b : ℕ) :
    ((a % b : ℕ) : ℝ) = (a : ℝ) - b * ((a / b : ℕ) : ℝ) := by
  rw [eq_sub_iff_add_eq]
  exact_mod_cast Nat.mod_add_div a b

theorem natNN (a : ℕ) : 0 ≤ (a : ℝ) := Nat.cast_nonneg _

theorem natDiv (a b : ℕ) : b * (a / b) ≤ a ∧ (a < b * (a / b + 1) ∨ b = 0 ∧ a / b = 0) := by
  refine ⟨Nat.mul_div_le .., ?_⟩
  rcases Nat.eq_zero_or_pos b with h | h
  · simp [h]
  · left; rw [mul_comm]
    exact (Nat.div_lt_iff_lt_mul h).mp (Nat.lt_succ_self _)

-- Integer casts

theorem intNat (a : ℕ) : ((a : ℤ) : ℝ) = (a : ℝ) := Int.cast_natCast _
theorem intAdd (a b : ℤ) : ((a + b : ℤ) : ℝ) = a + b := Int.cast_add ..
theorem intMul (a b : ℤ) : ((a * b : ℤ) : ℝ) = a * b := Int.cast_mul ..
theorem intNeg (a : ℤ) : ((-a : ℤ) : ℝ) = -a := Int.cast_neg ..
theorem intSub (a b : ℤ) : ((a - b : ℤ) : ℝ) = a - b := Int.cast_sub ..
theorem intPow (a : ℤ) (b : ℕ) : ((a ^ b : ℤ) : ℝ) = (a : ℝ) ^ b := Int.cast_pow ..
theorem intMin (a b : ℤ) : ((min a b : ℤ) : ℝ) = min (a : ℝ) b := Int.cast_min
theorem intMax (a b : ℤ) : ((max a b : ℤ) : ℝ) = max (a : ℝ) b := Int.cast_max
theorem intAbs (a : ℤ) : ((|a| : ℤ) : ℝ) = |(a : ℝ)| := Int.cast_abs
theorem toNat (a : ℤ) : (a.toNat : ℝ) = max (a : ℝ) 0 := by exact_mod_cast Int.toNat_eq_max a

-- Real rewrites

theorem divR (a b : ℝ) : a / b = a * b⁻¹ := div_eq_mul_inv ..
theorem invInv (a : ℝ) : a⁻¹⁻¹ = a := inv_inv _
theorem invNeg (a : ℝ) : (-a)⁻¹ = - a⁻¹ := inv_neg
theorem invMul (a b : ℝ) : (a * b)⁻¹ = a⁻¹ * b⁻¹ := mul_inv ..
theorem invDiv (a b : ℝ) : (a / b)⁻¹ = b / a := inv_div ..
theorem invPow (a : ℝ) (n : ℕ) : (a ^ n)⁻¹ = a⁻¹ ^ n := (inv_pow ..).symm
theorem minR (a b : ℝ) : min a b = - max (-a) (-b) := neg_eq_iff_eq_neg.mp (neg_inf a b)
theorem absR (a : ℝ) : |a| = max a (-a) := rfl
theorem normR (a : ℝ) : ‖a‖ = |a| := Real.norm_eq_abs _
theorem zpowN (a : ℝ) (n : ℕ) : a ^ (n : ℤ) = a ^ n := zpow_natCast ..
theorem zpowNeg (a : ℝ) (n : ℤ) : a ^ (-n) = (a ^ n)⁻¹ := zpow_neg ..

theorem sciTrue (m d : ℕ) : (OfScientific.ofScientific m true d : ℝ) = m / 10 ^ d := by
  rw [NNRatCast.ofScientific_eq_ite, ite_eq_left rfl]
  simp

theorem sciFalse (m d : ℕ) : (OfScientific.ofScientific m false d : ℝ) = m * 10 ^ d := by
  rw [NNRatCast.ofScientific_eq_ite, ite_eq_right Bool.false_ne_true]
  simp

-- Real facts

theorem maxF (a b : ℝ) : a ≤ max a b ∧ b ≤ max a b ∧ (max a b ≤ a ∨ max a b ≤ b) :=
  ⟨le_max_left .., le_max_right .., (max_choice a b).imp le_of_eq le_of_eq⟩

theorem invF (a : ℝ) : a * a⁻¹ = 1 ∨ a = 0 ∧ a⁻¹ = 0 := by
  rcases eq_or_ne a 0 with h | h
  · simp [h]
  · exact Or.inl (mul_inv_cancel₀ h)

theorem sqrtF (a : ℝ) : 0 ≤ Real.sqrt a ∧ Real.sqrt a ^ 2 = max a 0 :=
  ⟨Real.sqrt_nonneg _, Real.sq_sqrt'⟩

theorem floorF (a : ℝ) : (⌊a⌋ : ℝ) ≤ a ∧ a < ⌊a⌋ + 1 :=
  ⟨Int.floor_le _, Int.lt_floor_add_one _⟩

theorem ceilF (a : ℝ) : a ≤ (⌈a⌉ : ℝ) ∧ (⌈a⌉ : ℝ) < a + 1 :=
  ⟨Int.le_ceil _, Int.ceil_lt_add_one _⟩

theorem natFloorF (a : ℝ) : a < ⌊a⌋₊ + 1 ∧ ((⌊a⌋₊ : ℝ) ≤ a ∨ ⌊a⌋₊ = 0) := by
  refine ⟨Nat.lt_floor_add_one _, ?_⟩
  rcases le_total 0 a with h | h
  · exact Or.inl (Nat.floor_le h)
  · exact Or.inr (Nat.floor_of_nonpos h)

theorem natCeilF (a : ℝ) : a ≤ (⌈a⌉₊ : ℝ) ∧ ((⌈a⌉₊ : ℝ) < a + 1 ∨ ⌈a⌉₊ = 0) := by
  refine ⟨Nat.le_ceil _, ?_⟩
  rcases le_total 0 a with h | h
  · exact Or.inl (Nat.ceil_lt_add_one h)
  · exact Or.inr (Nat.ceil_eq_zero.mpr h)

-- Implications to simpler premises.

theorem leN (a b : ℕ) : a ≤ b → (a : ℝ) ≤ b := Nat.cast_le.mpr
theorem ltN (a b : ℕ) (h : a < b) : (a : ℝ) + 1 ≤ b := by exact_mod_cast h
theorem leI (a b : ℤ) : a ≤ b → (a : ℝ) ≤ b := Int.cast_le.mpr
theorem ltI (a b : ℤ) (h : a < b) : (a : ℝ) + 1 ≤ b := by exact_mod_cast h

theorem notLeR (a b : ℝ) : ¬ a ≤ b → b < a := lt_of_not_ge
theorem notLtR (a b : ℝ) : ¬ a < b → b ≤ a := le_of_not_gt
theorem eqR (a b : ℝ) : a = b → a ≤ b ∧ b ≤ a := fun h => ⟨h.le, h.ge⟩
theorem neR (a b : ℝ) : ¬ a = b → a < b ∨ b < a := lt_or_gt_of_ne

theorem notLeN (a b : ℕ) : ¬ a ≤ b → b < a := lt_of_not_ge
theorem notLtN (a b : ℕ) : ¬ a < b → b ≤ a := le_of_not_gt
theorem eqN (a b : ℕ) : a = b → a ≤ b ∧ b ≤ a := fun h => ⟨h.le, h.ge⟩
theorem neN (a b : ℕ) : ¬ a = b → a < b ∨ b < a := lt_or_gt_of_ne

theorem notLeI (a b : ℤ) : ¬ a ≤ b → b < a := lt_of_not_ge
theorem notLtI (a b : ℤ) : ¬ a < b → b ≤ a := le_of_not_gt
theorem eqI (a b : ℤ) : a = b → a ≤ b ∧ b ≤ a := fun h => ⟨h.le, h.ge⟩
theorem neI (a b : ℤ) : ¬ a = b → a < b ∨ b < a := lt_or_gt_of_ne

theorem notAnd (a b : Prop) : ¬ (a ∧ b) → ¬a ∨ ¬b := not_and_or.mp
theorem notOr (a b : Prop) : ¬ (a ∨ b) → ¬a ∧ ¬b := not_or.mp
theorem dbl (a : Prop) : ¬¬a → a := of_not_not
theorem absurdE : False → (0 : ℝ) < 0 := False.elim

theorem split (a b : Prop) (h : a ∨ b) (ha : ¬a) (hb : ¬b) : False := h.elim ha hb
theorem contra (a : Prop) (h : ¬a → False) : a := of_not_not h

theorem logF (x : ℝ) : x ≠ 0 ∨ Real.log x = 0 :=
  (ne_or_eq x 0).imp_right (fun h => by rw [h, Real.log_zero])

theorem rpowF (x y : ℝ) :
    (x < 0 ∨ 0 ≤ x ^ y) ∧ (x ≤ 0 ∨ 0 < x ^ y) ∧
      (x ≠ 0 ∨ (y = 0 ∧ x ^ y = 1) ∨ (y ≠ 0 ∧ x ^ y = 0)) := by
  refine ⟨(lt_or_ge x 0).imp_right (fun h => Real.rpow_nonneg h y),
    (le_or_gt x 0).imp_right (fun h => Real.rpow_pos_of_pos h y), ?_⟩
  rcases ne_or_eq x 0 with hx | rfl
  · left; exact hx
  · right; rcases eq_or_ne y 0 with rfl | hy
    · left; exact ⟨rfl, Real.rpow_zero _⟩
    · right; exact ⟨hy, Real.zero_rpow hy⟩

theorem powF (x : ℝ) (n : ℕ) :
    (x < 0 ∨ 0 ≤ x ^ n) ∧ (x ≤ 0 ∨ 0 < x ^ n) ∧
      (n = 0 ∧ x ^ n = 1 ∨ 0 < n ∧ ((x ≠ 0 ∧ x ^ n ≠ 0) ∨ x = 0 ∧ x ^ n = 0)) := by
  refine ⟨(lt_or_ge x 0).imp_right (fun h => pow_nonneg h n),
    (le_or_gt x 0).imp_right (fun h => pow_pos h n), ?_⟩
  rcases n.eq_zero_or_pos with rfl | hn
  · left; exact ⟨rfl, pow_zero _⟩
  · right; refine ⟨hn, ?_⟩
    rcases ne_or_eq x 0 with hx | rfl
    · left; exact ⟨hx, pow_ne_zero n hx⟩
    · right; exact ⟨rfl, zero_pow hn.ne'⟩

theorem powEven (x : ℝ) (n : ℕ) (h : n % 2 = 0) (g : Nat.blt 0 n = true) :
    0 ≤ x ^ n ∧ ((0 < x ^ n ∧ x ≠ 0) ∨ x = 0 ∧ x ^ n = 0) := by
  have p := (Nat.even_iff.mpr h).pow_nonneg x
  rcases ne_or_eq x 0 with hx | rfl
  · exact ⟨p, Or.inl ⟨p.lt_of_ne' (pow_ne_zero n hx), hx⟩⟩
  · exact ⟨p, Or.inr ⟨rfl, zero_pow (Nat.blt_eq.mp g).ne'⟩⟩

theorem powOdd (x : ℝ) (n : ℕ) (h : n % 2 = 1) :
    (x < 0 ∨ 0 ≤ x ^ n) ∧ (x ≤ 0 ∨ 0 < x ^ n) ∧
      (0 < x ∨ x ^ n ≤ 0) ∧ (0 ≤ x ∨ x ^ n < 0) :=
  let hn := Nat.odd_iff.mpr h
  ⟨(lt_or_ge x 0).imp_right (fun g => pow_nonneg g n),
    (le_or_gt x 0).imp_right (fun g => pow_pos g n),
    (lt_or_ge 0 x).imp_right hn.pow_nonpos,
    (le_or_gt 0 x).imp_right hn.pow_neg⟩

theorem invSign (x : ℝ) :
    (x < 0 ∨ 0 ≤ x⁻¹) ∧ (x ≤ 0 ∨ 0 < x⁻¹) ∧
      (0 < x ∨ x⁻¹ ≤ 0) ∧ (0 ≤ x ∨ x⁻¹ < 0) :=
  ⟨(lt_or_ge x 0).imp_right inv_nonneg.mpr, (le_or_gt x 0).imp_right inv_pos.mpr,
   (lt_or_ge 0 x).imp_right inv_nonpos.mpr, (le_or_gt 0 x).imp_right inv_neg''.mpr⟩

theorem zpowF (x : ℝ) (n : ℤ) : (x < 0 ∨ 0 ≤ x ^ n) ∧ (x ≤ 0 ∨ 0 < x ^ n) :=
  ⟨(lt_or_ge x 0).imp_right (fun h => zpow_nonneg h n),
   (le_or_gt x 0).imp_right (fun h => zpow_pos h n)⟩

open Classical in
noncomputable def indicator (p : Prop) : ℝ := if p then 1 else 0

theorem holds (p : Prop) (h : p) : 0 < indicator p := by simp [indicator, h]
theorem fails (p : Prop) (h : ¬p) : indicator p ≤ 0 := by simp [indicator, h]
theorem imp (p q : Prop) : (p → q) → ¬p ∨ q := imp_iff_not_or.mp
theorem notImp (p q : Prop) : ¬ (p → q) → p ∧ ¬q := Classical.not_imp.mp
theorem iffElim (p q : Prop) (h : p ↔ q) : (p → q) ∧ (q → p) := ⟨h.mp, h.mpr⟩
theorem notIff (p q : Prop) (h : ¬ (p ↔ q)) : ¬ ((p → q) ∧ (q → p)) :=
  fun g => h ⟨g.1, g.2⟩
theorem notTrue (h : ¬ True) : False := h trivial

theorem rpowRaw (x y : ℝ) : Real.rpow x y = x ^ y := rfl
theorem smul (x y : ℝ) : x • y = x * y := smul_eq_mul ..
theorem nsmul (n : ℕ) (x : ℝ) : n • x = n * x := nsmul_eq_mul ..
theorem zsmul (n : ℤ) (x : ℝ) : n • x = n * x := zsmul_eq_mul ..

theorem absNN (x : ℝ) : 0 ≤ |x| := abs_nonneg _
theorem absMul (x y : ℝ) : |x * y| = |x| * |y| := abs_mul ..
theorem absDiv (x y : ℝ) : |x / y| = |x| / |y| := abs_div ..
theorem absInv (x : ℝ) : |x⁻¹| = |x|⁻¹ := abs_inv _

end K

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
