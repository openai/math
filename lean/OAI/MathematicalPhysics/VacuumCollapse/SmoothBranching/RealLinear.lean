module

public import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Data.Rat.Cast.OfScientific
meta import Lean.Data.RArray

/-!
# Piecewise linear real arithmetic

`rlinear`: a tactic e.g. for checking ranges, chasing through
overlaps of various domains, and comparing exponents in estimates.
It aims to be fast for its fragment and to need little guidance
besides specifying which facts to use. See the tactic docstring
at the bottom for syntax, scope, and limitations.

```lean
example (x y : ℝ) (h : |x| ≤ y / 2) (hy : y > 0) :
    -y < x ∧ x < y := by
  rlinear [h, hy]

example (x y z : ℝ) :
    x ∈ Set.Ioc 0 y → dist x z ≤ 1 →
    -1 < z ∧ max z y ≤ 1 + y := by
  rlinear

noncomputable def bowl (a : ℝ) : Set ℝ := {x | |x| < a}

example (x : ℝ) (hx : x ∈ bowl 1) : 0.75 * x ∈ bowl 0.8 := by
  rlinear (expand := [bowl]) [hx]
```

We combine:
* Propositional branch search (including splits for piecewise linear
  operations);
* a simplex tableau over the rationals producing tentative models
  and participating in branching;
* certificates for quickly checking the resulting linear combinations,
  packing an integer vector as (a difference of) big naturals.

Like `rarith` (see `SmoothBranching.RealArith`), specialize to ℝ
and directly construct proof terms. Unlike `rarith`, this doesn't
attempt nonlinear reasoning (not even commutativity of products
of variables).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealLinear

set_option autoImplicit false

@[expose] public section

noncomputable section

/-! ### Packing an affine form

With real weights `ξ : ℕ → ℝ` and integer base `b`, represent
`∑ cᵢ ξᵢ` (`cᵢ` integer) by `z = ∑ cᵢ b ^ i` (one integer).
If `b` **strictly** exceeds the bound on `|cᵢ|`, zero testing is sound.

This lets us check a linear combination for zero using only arithmetic,
no traversal/sorting/merging of coefficient lists in the kernel.
Use one common denominator at each node of the expression, compute a
crude coefficient bound, choose a sufficient base at the root and
verify vanishing by kernel Nat arithmetic.
-/

inductive Packed (ξ : ℕ → ℝ) (b : ℤ) (d : ℕ) : ℕ → ℤ → ℝ → Prop where
  | nil {i} : Packed ξ b d i 0 0
  | cons {i z x} (a : ℤ) (ha : |a| ≤ d) (tail : Packed ξ b d (i + 1) z x) :
      Packed ξ b d i (a + b * z) (a * ξ i + x)

namespace Packed

variable {ξ : ℕ → ℝ} {b : ℤ} {d e i : ℕ} {z z' : ℤ} {x y : ℝ}

lemma zero (hb : (d : ℤ) < b) (p : Packed ξ b d i z x) (hz : z = 0) : x = 0 := by
  induction p with
  | nil => rfl
  | @cons i z x a ha _ ih =>
    have h : b ∣ |a| := (dvd_abs _ _).mpr ⟨-z, by rw [mul_neg]; exact eq_neg_of_add_eq_zero_left hz⟩
    have ha0 : a = 0 := by
      by_contra hn
      exact (ha.trans_lt hb).not_ge (Int.le_of_dvd (abs_pos.mpr hn) h)
    subst a
    have hb0 := (Int.natCast_nonneg d).trans_lt hb
    rw [zero_add] at hz
    rw [Int.cast_zero, zero_mul, zero_add, ih (mul_eq_zero.mp hz |>.resolve_left hb0.ne')]

lemma mono (p : Packed ξ b d i z x) (le : d ≤ e) : Packed ξ b e i z x := by
  induction p with
  | nil => exact .nil
  | cons a ha _ ih => exact .cons a (ha.trans (Int.ofNat_le.mpr le)) ih

lemma add (p : Packed ξ b d i z x) (q : Packed ξ b e i z' y) :
    Packed ξ b (d + e) i (z + z') (x + y) := by
  induction p generalizing z' y with
  | nil =>
    rw [zero_add, zero_add]
    exact q.mono (Nat.le_add_left ..)
  | cons a ha tail ih =>
    cases q with
    | nil =>
      rw [add_zero, add_zero]
      exact (cons a ha tail).mono (Nat.le_add_right ..)
    | cons a' ha' tail' =>
      rw [add_add_add_comm a, ← mul_add, add_add_add_comm ((a : ℝ) * _),
          ← add_mul, ← Int.cast_add]
      exact cons _ (by rw [Int.natCast_add]; exact (abs_add_le ..).trans (add_le_add ha ha'))
        (ih tail')

lemma neg (p : Packed ξ b d i z x) : Packed ξ b d i (-z) (-x) := by
  induction p with
  | nil =>
    rw [neg_zero, neg_zero]
    exact .nil
  | cons a ha _ ih =>
    rw [neg_add, ← mul_neg, neg_add, ← neg_mul, ← Int.cast_neg]
    exact .cons _ (by rwa [abs_neg]) ih

lemma scale (n : ℕ) (p : Packed ξ b d i z x) : Packed ξ b (n * d) i (n * z) (n * x) := by
  induction p with
  | nil =>
    rw [mul_zero, mul_zero]
    exact .nil
  | cons a ha _ ih =>
    rw [mul_add, mul_left_comm (n : ℤ) b, mul_add, ← mul_assoc (n : ℝ)]
    simpa only [Int.cast_mul, Int.cast_natCast] using
      cons ((n : ℤ) * a) (by
        rw [abs_mul, Int.natCast_mul, abs_of_nonneg (Int.natCast_nonneg n)]
        exact mul_le_mul_of_nonneg_left ha (Int.natCast_nonneg _)) ih

lemma atom (k : ℕ) : Packed ξ b 1 i (b ^ k) (ξ (k + i)) := by
  induction k generalizing i with
  | zero =>
    simpa using cons 1 (by simp) (nil (ξ := ξ) (b := b) (d := 1) (i := i + 1))
  | succ k ih =>
    simpa [pow_succ', Nat.succ_add, Nat.add_assoc] using cons 0 (by simp) (ih (i := i + 1))

end Packed

/- Store the atoms in an RArray for fast kernel access. Wrap so
weak-head-reducing the result needn't compute with the atom itself. -/

structure Box where
  x : ℝ

abbrev Env := Lean.RArray Box

def weight (E : Env) : ℕ → ℝ
  | 0 => 1
  | i + 1 => (E.get i).x

/-- Code for an affine form. Numerator packed as pos minus negPart
(using two Nats for kernel computation), correct for any base,
with the given absolute bound on coefficients. Common denominator den. -/
structure Code where
  den : ℕ
  bound : ℕ
  pos : ℕ → ℕ
  negPart : ℕ → ℕ

namespace Code

def test (c : Code) : Bool :=
  let b := Nat.add c.bound 1
  Nat.beq (c.pos b) (c.negPart b)

def lit (p q : ℕ) : Code := ⟨q, p, fun _ => p, fun _ => 0⟩

def atom (i : ℕ) : Code := ⟨1, 1, fun b => Nat.pow b (Nat.add i 1), fun _ => 0⟩

def neg (c : Code) : Code := ⟨c.den, c.bound, c.negPart, c.pos⟩

def add (c d : Code) : Code :=
  ⟨Nat.mul d.den c.den,
    Nat.add (Nat.mul d.den c.bound) (Nat.mul c.den d.bound),
    fun b => Nat.add (Nat.mul d.den (c.pos b)) (Nat.mul c.den (d.pos b)),
    fun b => Nat.add (Nat.mul d.den (c.negPart b)) (Nat.mul c.den (d.negPart b))⟩

def scale (p q : ℕ) (c : Code) : Code :=
  ⟨Nat.mul q c.den, Nat.mul p c.bound,
    fun b => Nat.mul p (c.pos b), fun b => Nat.mul p (c.negPart b)⟩

end Code

structure Rep (E : Env) (c : Code) (x : ℝ) : Prop where
  pos : 0 < c.den
  pack : ∀ b : ℕ, Packed (weight E) b c.bound 0 ((c.pos b : ℤ) - c.negPart b) (c.den * x)

namespace Rep

variable (E : Env)

lemma eq_zero (c : Code) (x : ℝ) (p : Rep E c x) (t : c.test = true) : x = 0 := by
  have h := Nat.eq_of_beq_eq_true t
  have z := (p.pack (c.bound + 1)).zero (Int.ofNat_lt.mpr (Nat.lt_succ_self _))
    (sub_eq_zero.mpr (congrArg _ h))
  exact (mul_eq_zero.mp z).resolve_left (Nat.cast_pos.mpr p.pos).ne'

lemma atom (i : ℕ) (x : ℝ) (h : E.get i = ⟨x⟩) : Rep E (.atom i) x := by
  refine ⟨Nat.zero_lt_one, fun b => ?_⟩
  have p := Packed.atom (ξ := weight E) (b := b) (i := 0) (i + 1)
  rw [add_zero, weight, h] at p
  change Packed _ _ 1 0 (↑(b ^ (i + 1)) - ↑(0 : ℕ)) (↑(1 : ℕ) * x)
  rwa [Int.natCast_pow, Int.natCast_zero, sub_zero, Nat.cast_one, one_mul]

lemma lit (p q : ℕ) (hq : 0 < q) : Rep E (.lit p q) ((p : ℝ) / q) := by
  refine ⟨hq, fun b => ?_⟩
  have hne := ((Nat.cast_pos.mpr hq) : (0 : ℝ) < q).ne'
  simp only [Code.lit, Int.natCast_zero, sub_zero, mul_div_cancel₀ _ hne]
  simpa [weight] using Packed.cons (p : ℤ) (by rw [abs_of_nonneg (Int.natCast_nonneg _)])
    (Packed.nil (ξ := weight E) (b := b) (d := p) (i := 0 + 1))

lemma numeral (n : ℕ) : Rep E (.lit n 1) (n : ℝ) := by
  simpa only [Nat.cast_one, div_one] using lit E n 1 Nat.zero_lt_one

lemma zero : Rep E (.lit 0 1) 0 := Nat.cast_zero (R := ℝ) ▸ numeral E 0
lemma one : Rep E (.lit 1 1) 1 := Nat.cast_one (R := ℝ) ▸ numeral E 1

lemma powNumeral (n k : ℕ) : Rep E (.lit (n ^ k) 1) ((n : ℝ) ^ k) := by
  simpa only [Nat.cast_pow] using numeral E (n ^ k)

lemma sciNeg (n k : ℕ) :
    Rep E (.lit n (10 ^ k)) (OfScientific.ofScientific n true k) := by
  rw [Lean.Grind.LawfulOfScientific.ofScientific_def, ite_eq_left rfl]
  simpa using lit E n (10 ^ k) (Nat.pow_pos (by decide))

lemma sciPos (n k : ℕ) :
    Rep E (.lit (n * 10 ^ k) 1) (OfScientific.ofScientific n false k) := by
  rw [Lean.Grind.LawfulOfScientific.ofScientific_def, ite_eq_right (by decide)]
  simpa using numeral E (n * 10 ^ k)

variable {E} {c d : Code} {x y : ℝ}

lemma neg (p : Rep E c x) : Rep E c.neg (-x) :=
  ⟨p.pos, fun b => by simpa only [Code.neg, neg_sub, ← mul_neg] using (p.pack b).neg⟩

lemma add (p : Rep E c x) (q : Rep E d y) : Rep E (c.add d) (x + y) := by
  refine ⟨Nat.mul_pos q.pos p.pos, fun b => ?_⟩
  simp only [Code.add, Nat.mul_eq, Nat.add_eq, Nat.cast_add, Nat.cast_mul]
  rw [add_sub_add_comm, ← mul_sub, ← mul_sub,
    mul_add, mul_assoc, mul_comm (↑d.den : ℝ) ↑c.den, mul_assoc]
  exact ((p.pack b).scale _).add ((q.pack b).scale _)

lemma sub (p : Rep E c x) (q : Rep E d y) : Rep E (c.add d.neg) (x - y) :=
  (sub_eq_add_neg x y).symm ▸ p.add q.neg

lemma scale (n d : ℕ) (hd : 0 < d) (p : Rep E c x) :
    Rep E (c.scale n d) (((n : ℝ) / d) * x) := by
  refine ⟨Nat.mul_pos hd p.pos, fun b => ?_⟩
  simp only [Code.scale, Nat.mul_eq, Nat.cast_mul]
  rw [← mul_sub, mul_mul_mul_comm, mul_div_cancel₀ _ (Nat.cast_pos.mpr hd).ne']
  exact (p.pack b).scale n

/- When one factor is affine-*constant* we can safely multiply.
Check by a zero test that it equals the claimed signed rational.
Similarly for division by a nonzero constant: check that the claimed
reciprocal times the denominator is 1. -/

def val (s : Bool) (n k : ℕ) : ℝ :=
  let x := (n : ℝ) / (↑(k + 1) : ℝ)
  if s then -x else x

def act (s : Bool) (n k : ℕ) (c : Code) : Code :=
  let h := c.scale n (Nat.add k 1)
  if s then h.neg else h

variable (s : Bool) (n k : ℕ)

lemma action (p : Rep E c x) : Rep E (act s n k c) (val s n k * x) := by
  have h := p.scale n _ (Nat.succ_pos k)
  cases s
  · exact h
  · unfold val
    rw [ite_eq_left rfl, neg_mul]
    exact h.neg

lemma mul (p : Rep E c x) (q : Rep E d y)
    (t : (c.add (act s n k (.lit 1 1)).neg).test = true) :
    Rep E (act s n k d) (x * y) := by
  have hx := sub_eq_zero.mp (eq_zero _ _ _ (p.sub (action s n k (one E))) t)
  rw [hx, mul_one]
  exact action s n k q

lemma mul_comm (p : Rep E c x) (q : Rep E d y)
    (t : (d.add (act s n k (.lit 1 1)).neg).test = true) :
    Rep E (act s n k c) (x * y) := _root_.mul_comm y x ▸ mul s n k q p t

lemma div (p : Rep E c x) (q : Rep E d y)
    (t : ((act s n k d).add (Code.lit 1 1).neg).test = true) :
    Rep E (act s n k c) (x / y) := by
  have h := sub_eq_zero.mp (eq_zero _ _ _ ((action s n k q).sub (one E)) t)
  rw [div_eq_inv_mul, inv_eq_of_mul_eq_one_left h]
  exact action s n k p

lemma inv (p : Rep E c (1 / x)) : Rep E c x⁻¹ := one_div x ▸ p

end Rep

/-! ### Combining strict / weak rows -/

def cmp (strict : Bool) : ℝ → ℝ → Prop := if strict then (· < ·) else (· ≤ ·)

def Row (E : Env) (s : Bool) (c : Code) : Prop :=
  ∃ x, Rep E c x ∧ cmp s 0 x

namespace Row

variable (E : Env) (s t : Bool) (c d : Code)

lemma one : Row E true (.lit 1 1) := ⟨1, .one E, zero_lt_one⟩

lemma of_cmp (x y : ℝ) (p : Rep E c x) (q : Rep E d y) (h : cmp s x y) :
    Row E s (d.add c.neg) := by
  refine ⟨_, q.sub p, ?_⟩
  cases s
  · exact sub_nonneg.mpr h
  · exact sub_pos.mpr h

lemma add (p : Row E s c) (q : Row E t d) : Row E (s || t) (c.add d) := by
  obtain ⟨_, p, hp⟩ := p
  obtain ⟨_, q, hq⟩ := q
  refine ⟨_, p.add q, ?_⟩
  cases s <;> cases t
  · exact add_nonneg hp hq
  · exact add_pos_of_nonneg_of_pos hp hq
  · exact add_pos_of_pos_of_nonneg hp hq
  · exact add_pos hp hq

lemma mul (n : ℕ) (p : Row E s c) : Row E s (c.scale (Nat.add n 1) 1) := by
  obtain ⟨_, p, hp⟩ := p
  refine ⟨_, p.scale _ _ Nat.zero_lt_one, ?_⟩
  rw [Nat.cast_one, div_one]
  cases s
  · exact mul_nonneg (Nat.cast_nonneg _) hp
  · exact mul_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) hp

lemma clash (p : Row E true c) (h : c.test = true) : False := by
  obtain ⟨_, p, hp⟩ := p
  exact ne_of_gt hp (Rep.eq_zero _ _ _ p h)

end Row

/-! ### Logical rules -/

namespace Logic

variable (p q : Prop) (x y : ℝ)

lemma notNot : ¬¬p → p := Classical.byContradiction
lemma notTrue : ¬True → False := fun h => h trivial

lemma notAnd : ¬(p ∧ q) → ¬p ∨ ¬q := not_and_or.mp
lemma notOr : ¬(p ∨ q) → ¬p ∧ ¬q := not_or.mp
lemma imp : (p → q) → ¬p ∨ q := imp_iff_not_or.mp
lemma notImp : ¬(p → q) → p ∧ ¬q := Classical.not_imp.mp
lemma iffPos : (p ↔ q) → (p → q) ∧ (q → p) := iff_iff_implies_and_implies.mp
lemma notIff : ¬(p ↔ q) → (¬p ↔ q) := not_iff.mp

lemma eq : x = y → x ≤ y ∧ y ≤ x := fun h => ⟨h.le, h.ge⟩
lemma notEq : ¬x = y → x < y ∨ y < x := lt_or_gt_of_ne
lemma notLt : ¬x < y → y ≤ x := le_of_not_gt
lemma notLe : ¬x ≤ y → y < x := lt_of_not_ge

lemma split (h : p ∨ q) : ¬p → ¬q → False := h.elim (fun hp np _ => np hp) (fun hq _ nq => nq hq)

lemma maximum :
    x ≤ max x y ∧ y ≤ max x y ∧ (max x y ≤ x ∨ max x y ≤ y) :=
  ⟨le_max_left .., le_max_right .., le_max_iff.mp le_rfl⟩

lemma minimum :
    min x y ≤ x ∧ min x y ≤ y ∧ (x ≤ min x y ∨ y ≤ min x y) :=
  ⟨min_le_left .., min_le_right .., min_le_iff.mp le_rfl⟩

lemma absolute :
    x ≤ |x| ∧ -x ≤ |x| ∧ (|x| ≤ x ∨ |x| ≤ -x) :=
  maximum x (-x)

lemma norm : ‖x‖ = |x| := rfl
lemma distEq : dist x y = |x - y| := rfl

lemma conditional [Decidable p] :
    (p ∧ (if p then x else y) = x) ∨ (¬p ∧ (if p then x else y) = y) := by
  by_cases h : p
  · exact .inl ⟨h, ite_eq_left h⟩
  · exact .inr ⟨h, ite_eq_right h⟩

end Logic

end
end

meta section

open Lean Meta Qq

/-! Sparse rational vectors in increasing index, nonzero entries only.
Lengths are small (at most 2 + number of real atoms even during pivots). -/

abbrev Vec := List (Nat × Rat)

namespace Vec

def constant (c : Rat) : Vec := if c == 0 then [] else [(0, c)]

def constant? : Vec → Option Rat
  | [] => some 0
  | [(0, c)] => some c
  | _ => none

partial def add (xs ys : Vec) : Vec :=
  match xs, ys with
  | [], _ => ys
  | _, [] => xs
  | (i, a) :: xs', (j, b) :: ys' =>
    match compare i j with
    | .lt => (i, a) :: add xs' ys
    | .gt => (j, b) :: add xs ys'
    | .eq =>
      let c := a + b
      let zs := add xs' ys'
      if c == 0 then zs else (i, c) :: zs

def neg (xs : Vec) : Vec := xs.map fun (i, a) => (i, -a)

def scale (xs : Vec) (c : Rat) : Vec :=
  if c == 0 then [] else if c == 1 then xs else xs.map fun (i, a) => (i, c * a)

def dot (xs : Vec) (v : Array Rat) : Rat :=
  xs.foldl (fun s (i, a) => s + a * v[i]!) 0

end Vec

/-! ### Proof constructors

`Stamp` contains a closed term of type `Code`, with rough size
estimate (bit bound for `den`, `bound`); `Form` and `Fact` have
associated proof terms of `Rep` and `Row` respectively.
-/

def app (f : Name) (args : Array Expr) := mkAppN (mkConst f) args
def num := mkRawNatLit
def refl (ty v : Expr) := mkApp2 (mkConst ``Eq.refl [.one]) ty v
def passed := refl (mkConst ``Bool) (mkConst ``Bool.true)

structure Stamp where
  code : Expr
  size : Nat
  deriving Inhabited

namespace Stamp

def check (a : Stamp) : CoreM Unit := do
  if a.size > 6144 || a.code.approxDepth > 128 then throwError "expression too large"

def lit (n d : Nat) : Stamp :=
  ⟨app ``Code.lit #[num n, num d], (max n d).log2 + 1⟩

def neg (a : Stamp) : Stamp := ⟨app ``Code.neg #[a.code], a.size + 1⟩

def add (a b : Stamp) : Stamp :=
  ⟨app ``Code.add #[a.code, b.code], a.size + b.size + 1⟩

end Stamp

structure Form where
  vec : Vec
  stamp : Stamp
  pf : Expr
  deriving Inhabited

namespace Form

def lit (n d : Nat) (pf : Expr) : Form :=
  ⟨Vec.constant (n / d : Rat), Stamp.lit n d, pf⟩

def atom (env x : Expr) (i : Nat) : Form :=
  let h := refl (mkConst ``Box) (app ``Box.mk #[x])
  ⟨[(i + 1, 1)], ⟨app ``Code.atom #[num i], 1⟩, app ``Rep.atom #[env, num i, x, h]⟩

def neg (env x : Expr) (a : Form) : Form :=
  ⟨a.vec.neg, a.stamp.neg, app ``Rep.neg #[env, a.stamp.code, x, a.pf]⟩

def addSub (sub : Bool) (env x y : Expr) (a b : Form) : Form :=
  ⟨a.vec.add (if sub then b.vec.neg else b.vec),
    a.stamp.add (if sub then b.stamp.neg else b.stamp),
    app (if sub then ``Rep.sub else ``Rep.add)
      #[env, a.stamp.code, b.stamp.code, x, y, a.pf, b.pf]⟩

def mulDiv? (div : Bool) (env x y : Expr) (a b : Form) : Option Form := do
  if div then
    let r ← b.vec.constant?
    guard (r != 0)
    return mkScale ``Rep.div r⁻¹ a
  if let some r := a.vec.constant? then return mkScale ``Rep.mul r b
  return mkScale ``Rep.mul_comm (← b.vec.constant?) a
where
  mkScale (rule : Name) (r : Rat) (f : Form) : Form :=
    let s := toExpr (decide (r.num < 0))
    let n := num r.num.natAbs
    let k := num (r.den - 1)
    -- Size: bit bound on the constant operand already covers r's num and den.
    ⟨f.vec.scale r,
      ⟨app ``Rep.act #[s, n, k, f.stamp.code], a.stamp.size + b.stamp.size + 1⟩,
      app rule #[env, a.stamp.code, b.stamp.code, x, y, s, n, k, a.pf, b.pf, passed]⟩

end Form

structure Fact where
  strict : Bool
  stamp : Stamp
  pf : Expr
  deriving Inhabited

namespace Fact

def one (env : Expr) : Fact := ⟨true, Stamp.lit 1 1, app ``Row.one #[env]⟩

def ofCmp (env : Expr) (strict : Bool) (x y : Expr) (a b : Form) (proof : Expr) : Fact :=
  ⟨strict, b.stamp.add a.stamp.neg, app ``Row.of_cmp
    #[env, toExpr strict, a.stamp.code, b.stamp.code, x, y, a.pf, b.pf, proof]⟩

def add (env : Expr) (a b : Fact) : Fact :=
  ⟨a.strict || b.strict, a.stamp.add b.stamp, app ``Row.add
    #[env, toExpr a.strict, toExpr b.strict, a.stamp.code, b.stamp.code, a.pf, b.pf]⟩

-- n positive

def scale (env : Expr) (n : Nat) (a : Fact) : Fact :=
  if n == 1 then a else
    ⟨a.strict,
      ⟨app ``Code.scale #[num n, num 1, a.stamp.code], a.stamp.size + n.log2 + 1⟩,
      app ``Row.mul #[env, toExpr a.strict, a.stamp.code, num (n - 1), a.pf]⟩

def clash (env : Expr) (a : Fact) : CoreM Expr := do
  unless a.strict do throwError "internal error: no strict multiplier"
  a.stamp.check
  return app ``Row.clash #[env, a.stamp.code, a.pf, passed]

end Fact

/-! ### Incremental LP

Homogenize with a strictly positive variable (coordinate 0,
representing 1). Give each comparison its own slack variable.
We need all weak slacks ≥ 0 and strict slacks > 0; by scaling,
we may as well require the latter ≥ 1 (including coordinate 0).

Dual simplex tableau: every basic variable equals a linear combination
of nonbasic variables. Assign nonbasic slacks their lower bound,
nonbasic free variables 0. While there's a violated basic bound,
pivot to swap that variable out for some eligible nonbasic variable.
Use least-index choices.

A violation with no eligible variable means a basic slack equals a
nonpositive linear combination of nonbasic slacks, with at least one
participant strict: that's a Farkas certificate, used here to produce
a proof of False.
-/

structure Variable where
  slack : Option Fact := none
  basic : Option Vec := none
  deriving Inhabited

abbrev LP := Array Variable

namespace LP

def start (env : Expr) (atoms : Nat) : LP :=
  #[{ slack := some (.one env) }] ++ Array.replicate atoms ⟨none, none⟩

def lower (v : Variable) : Bool := v.slack.any Fact.strict

def eval (t : LP) (xs : Vec) : Rat :=
  xs.foldl (fun s (i, a) => if lower t[i]! then s + a else s) 0

def model (t : LP) : Array Rat := t.map fun v =>
  match v.basic with
  | some xs => eval t xs
  | none => if lower v then 1 else 0

def violation? (t : LP) : Option (Nat × Vec) := Id.run do
  for i in [:t.size] do
    if let ⟨some h, some xs⟩ := t[i]! then
      if eval t xs < (if h.strict then 1 else 0) then return some (i, xs)
  return none

def addSlack (t : LP) (xs : Vec) (h : Fact) : LP :=
  let zs := xs.foldl (fun (zs : Vec) (i, a) =>
    match t[i]!.basic with
    | none => zs.add [(i, a)]
    | some ys => zs.add (ys.scale a)) []
  t.push ⟨some h, some zs⟩

def pivot (t : LP) (i : Nat) (xs : Vec) (j : Nat) (a : Rat) : LP :=
  -- Out i, in j. Here i = xs, where xs[j] = a. Thus
  -- relation rel := (i - xs) / a vanishes, rel[j] = -1.
  let rel := (xs.add [(i, -1)]).scale (-a⁻¹)
  t.mapIdx fun k v =>
    if k == i then { v with basic := none }
    else if k == j then { v with basic := some (rel.add [(j, 1)]) }
    else match v.basic with
      | none => v
      | some ys =>
        match ys.lookup j with
        | none => v
        | some b => { v with basic := some (ys.add (rel.scale b)) }

partial def merge (env : Expr) (facts : Array Fact) (i j : Nat) : Fact :=
  if j ≤ i + 1 then facts[i]!
  else
    let m := (i + j) / 2
    Fact.add env (merge env facts i m) (merge env facts m j)

def conflict (t : LP) (env : Expr) (i : Nat) (xs : Vec) : CoreM Expr := do
  let d := xs.foldl (fun d (_, a) => Nat.lcm d a.den) 1
  let facts := ((i, -1) :: xs).toArray.map fun (j, a) =>
    Fact.scale env ((d / a.den) * a.num.natAbs) (t[j]!.slack.get!)
  Fact.clash env (merge env facts 0 facts.size)

def solve (t : LP) (env : Expr) : CoreM (Expr ⊕ LP) := do
  if t.size > 512 then throwError "LP too large"
  let mut t := t
  for _ in [:1024] do
    checkSystem "rlinear"
    let some (i, xs) := violation? t | return .inr t
    let some (j, a) := xs.find? (fun (j, a) => t[j]!.slack.isNone || 0 < a)
      | return .inl (← conflict t env i xs)
    t := pivot t i xs j a
  throwError "too many LP pivots"

end LP

/-! ### Propositional search

Parse into a DAG of formulas, in negation normal form save for
one-premise logical steps with a proof transformer (`via`).
Each node kind can be read as a rule consuming proof(s), or as
a formula constructor for evaluation in a tentative model.

Starting with negated goal, hints and piecewise-linear facts as
assumptions, propagate all non-branching rules and solve current LP.
If consistent, evaluate in the model to find a violated assumption:
the first one (topological order, children before parents) must
be a disjunction neither side of which was assumed yet; split on
that disjunction. No clause learning, but we backjump when a branch
proof doesn't depend on that branch assumption.
-/

inductive Rule where
  | top
  | bot
  | via (i : Nat) (step : Expr)
  | and (i j : Nat)
  | or (i j : Nat) (p q : Expr)
  | prop (i : Nat) (pos : Bool)
  | row (xs : Vec) (strict : Bool) (prove : Expr → Fact)
  deriving Inhabited

structure Problem where
  nodes : Array Rule := #[]
  showModel : Bool := false
  props : Array Expr := #[]
  reals : Array Expr := #[]
  -- Placeholder fvar for the RArray of atoms in proofs
  env : Expr

structure Branch where
  lp : LP
  proofs : Array (Option Expr)
  bools : Array (Option (Bool × Expr))

def start (s : Problem) : Branch :=
  ⟨LP.start s.env s.reals.size, Array.replicate s.nodes.size none, Array.replicate s.props.size none⟩

def propagate (s : Problem) (b : Branch) (todo : List (Nat × Expr)) : CoreM (Expr ⊕ Branch) := do
  let mut todo := todo
  let mut b := b
  repeat
    checkSystem "rlinear"
    let (i, h) :: rest := todo | break
    todo := rest
    if b.proofs[i]!.isSome then continue
    b := { b with proofs := b.proofs.set! i (some h) }
    match s.nodes[i]! with
    | .top | .or .. => pure ()
    | .bot => return .inl h
    | .via j step => todo := (j, mkApp step h) :: todo
    | .and j k => todo := (j, .proj ``And 0 h) :: (k, .proj ``And 1 h) :: todo
    | .prop j pos =>
      if let some (sign, proof) := b.bools[j]! then
        if pos != sign then return .inl (if pos then mkApp proof h else mkApp h proof)
      else
        b := { b with bools := b.bools.set! j (some (pos, h)) }
    | .row xs _ prove => b := { b with lp := b.lp.addSlack xs (prove h) }
  match ← b.lp.solve s.env with
  | .inl h => return .inl h
  | .inr lp => return .inr { b with lp }

def boolVal (b : Branch) (j : Nat) : Bool := b.bools[j]!.any Prod.fst

def report (s : Problem) (b : Branch) (r : Array Rat) : MessageData :=
  let xs := s.reals.mapIdx fun i x =>
    let v := r[i + 1]! / r[0]!
    let value := if (max v.den v.num.natAbs).log2 > 512 then "large" else toString v
    m!"{x} ↦ {value}"
  let ps := s.props.mapIdx fun i p => m!"{p} ↦ {boolVal b i}"
  MessageData.joinSep (xs ++ ps).toList "\n"

def decision (s : Problem) (b : Branch) : MetaM (Nat × Nat × Expr × Expr × Expr) := do
  let r := b.lp.model
  let mut v : Array Bool := #[]
  for n in s.nodes do
    let val := match n with
      | .top => true
      | .bot => false
      | .via j _ => v[j]!
      | .and j k => v[j]! && v[k]!
      | .or j k _ _ => v[j]! || v[k]!
      | .prop j pos => boolVal b j == pos
      | .row xs strict _ => if strict then 0 < xs.dot r else 0 ≤ xs.dot r
    if !val then
      if let some proof := b.proofs[v.size]! then
        let .or j k p q := n | throwError "internal error: inconsistent model"
        return (j, k, p, q, proof)
    v := v.push val
  unless s.showModel do
    throwError "found a model in the linear relaxation (use 'rlinear report' to see)"
  throwError "found a model in the linear relaxation:\n{report s b r}"

def lam (p body : Expr) := Expr.lam `h p body .default

abbrev SearchM := StateRefT Nat MetaM

partial def search (s : Problem) (b : Branch) (todo : List (Nat × Expr)) : SearchM Expr :=
  withIncRecDepth do
    let b ← match ← propagate s b todo with
      | .inl h => return h
      | .inr b => pure b
    let (i, j, p, q, h) ← decision s b
    if (← get) ≥ 256 then throwError "too many splits"
    modify (· + 1)
    let l ← sub b i
    if !l.hasLooseBVars then return l
    let r ← sub b j
    if !r.hasLooseBVars then return r
    return app ``Logic.split #[p, q, h, lam p l, lam q r]
where
  -- Proof of False with potentially one loose bvar: the branch assumption
  sub (b : Branch) (i : Nat) : SearchM Expr := do
    let h := mkFVar (← mkFreshFVarId)
    let proof ← search s b [(i, h)]
    return proof.abstract #[h]

/-! ### Parsing

Cache by syntax, match final atoms by defeq with instances
transparency. Check real operations against canonical ones.
Besides beta/zeta (not zetaDelta), do some selective head
unfolding, e.g. for membership in intervals. -/

structure State extends Problem where
  unfoldNames : Array Name := #[]
  extra : Array Expr := #[]
  propCache : Std.HashMap (Expr × Bool) Nat := ∅
  realCache : Std.HashMap Expr Form := ∅

abbrev M := StateRefT State MetaM

def builtinProp : Array Name := #[
  ``Ne, ``GE.ge, ``GT.gt,
  ``Set.Mem, ``Set.ofPred, ``Set.univ, ``Set.prod,
  ``Set.Iio, ``Set.Iic, ``Set.Ioi, ``Set.Ici,
  ``Set.Ioo, ``Set.Ioc, ``Set.Ico, ``Set.Icc,
  ``Metric.ball, ``Metric.closedBall,
  ``Inter.inter, ``Union.union, ``SDiff.sdiff, ``Compl.compl, ``Singleton.singleton,
  ``Set.inter, ``Set.union, ``Set.diff, ``Set.singleton
]

def step? (prop : Bool) (e : Expr) : M (Option Expr) := do
  let f := e.getAppFn
  match f with
  | .lam .. => if e.isApp then return some e.headBeta
  | .letE _ _ v b _ => return some (mkAppN (b.instantiate1 v) e.getAppArgs)
  | .mdata _ g => return some (mkAppN g e.getAppArgs)
  | .proj .. =>
    if let some g ← reduceProj? f then return some (mkAppN g e.getAppArgs)
  | .const n _ =>
    let setMem := e.isAppOfArity ``Membership.mem 5 &&
      (e.getArg! 2).isAppOf ``Set.instMembership
    if (prop && (setMem || builtinProp.contains n)) || (← get).unfoldNames.contains n then
      return ← withTransparency .default (unfoldDefinition? e)
  | _ => pure ()
  return none

def findAtom (xs : Array Expr) (x : Expr) : MetaM (Option Nat) :=
  xs.findIdxM? (isDefEq x)

def atom (x : Expr) : M Form := do
  let xs := (← get).reals
  let env := (← get).env
  if let some i ← findAtom xs x then return Form.atom env xs[i]! i
  if xs.size ≥ 128 then throwError "too many real atoms"
  modify fun s => { s with reals := s.reals.push x }
  return Form.atom env x xs.size

def hinted (x pf : Expr) : M Form := do
  modify fun s => { s with extra := s.extra.push pf }
  atom x

def numeral? (e : Expr) : Option Nat :=
  if e.isAppOfArity ``OfNat.ofNat 3 then (e.getArg! 1).rawNatLit? else none

def matchesCast (e : Expr) (n : Nat) :=
  isDefEq e (mkApp q((Nat.cast : ℕ → ℝ)) (num n))

def numeral (env e : Expr) (n : Nat) : M Form := do
  if n == 0 && (← isDefEq e q((0 : ℝ))) then return Form.lit 0 1 (app ``Rep.zero #[env])
  if n == 1 && (← isDefEq e q((1 : ℝ))) then return Form.lit 1 1 (app ``Rep.one #[env])
  if ← matchesCast e n then
    return Form.lit n 1 (app ``Rep.numeral #[env, num n])
  atom e

def power (env e g x y : Expr) : M Form := do
  let some n := numeral? x.consumeMData | return ← atom e
  let some k := numeral? y.consumeMData | return ← atom e
  if 2 ≤ n && n.log2 < 6144 && k ≤ 256 &&
      (← isDefEq g q((HPow.hPow : ℝ → ℕ → ℝ))) &&
      (← isDefEq y (num k)) && (← matchesCast x n) then
    return Form.lit (n ^ k) 1 (app ``Rep.powNumeral #[env, num n, num k])
  atom e

def scientific (env e g m s k : Expr) : M Form := do
  let some n := m.rawNatLit? | return ← atom e
  let some h := k.rawNatLit? | return ← atom e
  if h ≤ 256 && (← isDefEq g q((OfScientific.ofScientific : ℕ → Bool → ℕ → ℝ))) then
    if s.isConstOf ``Bool.true then return Form.lit n (10 ^ h) (app ``Rep.sciNeg #[env, m, k])
    if s.isConstOf ``Bool.false then return Form.lit (n * 10 ^ h) 1 (app ``Rep.sciPos #[env, m, k])
  atom e

-- e is real valued; return certificate and sparse vector representing e.
-- Piecewise-linear terms also register extra hints to be parsed later.

partial def parseReal (e : Expr) : M Form := withIncRecDepth do
  checkSystem "rlinear"
  if let some a := (← get).realCache[e]? then return a
  let a ← go e
  a.stamp.check
  modify fun s => { s with realCache := s.realCache.insert e a }
  return a
where
  go (e : Expr) : M Form := do
    if let some e' ← step? false e then return ← parseReal e'
    let .app f y := e | return ← atom e
    let .const n _ := f.getAppFn | return ← atom e
    let env := (← get).env
    if n == ``Neg.neg && (← isDefEq f q((Neg.neg : ℝ → ℝ))) then
      return Form.neg env y (← parseReal y)
    if n == ``abs && (← isDefEq f q((abs : ℝ → ℝ))) then
      return ← hinted e (app ``Logic.absolute #[y])
    if n == ``Norm.norm && (← isDefEq f q((Norm.norm : ℝ → ℝ))) then
      return ← hinted e (app ``Logic.norm #[y])
    if n == ``Inv.inv && (← isDefEq f q((Inv.inv : ℝ → ℝ))) then
      let a ← parseReal (mkApp2 q((HDiv.hDiv : ℝ → ℝ → ℝ)) q((1 : ℝ)) y)
      return { a with pf := app ``Rep.inv #[env, a.stamp.code, y, a.pf] }
    let .app g x := f | return ← atom e
    if let some k := numeral? e then return ← numeral env e k
    if n == ``HPow.hPow then return ← power env e g x y
    if n == ``OfScientific.ofScientific then
      if let .app h m := g then return ← scientific env e h m x y
    if n == ``ite && e.getAppNumArgs == 5 then
      return ← hinted e (app ``Logic.conditional #[g.getArg! 1, x, y, g.getArg! 2])
    if n == ``Max.max && (← isDefEq g q((Max.max : ℝ → ℝ → ℝ))) then
      return ← hinted e (app ``Logic.maximum #[x, y])
    if n == ``Min.min && (← isDefEq g q((Min.min : ℝ → ℝ → ℝ))) then
      return ← hinted e (app ``Logic.minimum #[x, y])
    if n == ``Dist.dist && (← isDefEq g q((Dist.dist : ℝ → ℝ → ℝ))) then
      return ← hinted e (app ``Logic.distEq #[x, y])
    if (n == ``HAdd.hAdd || n == ``Add.add) && (← isDefEq g q((HAdd.hAdd : ℝ → ℝ → ℝ))) then
      return Form.addSub false env x y (← parseReal x) (← parseReal y)
    if (n == ``HSub.hSub || n == ``Sub.sub) && (← isDefEq g q((HSub.hSub : ℝ → ℝ → ℝ))) then
      return Form.addSub true env x y (← parseReal x) (← parseReal y)
    if (n == ``HMul.hMul || n == ``Mul.mul) && (← isDefEq g q((HMul.hMul : ℝ → ℝ → ℝ))) then
      if let some a := Form.mulDiv? false env x y (← parseReal x) (← parseReal y) then return a
    if (n == ``HDiv.hDiv || n == ``Div.div) && (← isDefEq g q((HDiv.hDiv : ℝ → ℝ → ℝ))) then
      if let some a := Form.mulDiv? true env x y (← parseReal x) (← parseReal y) then return a
    atom e

def node (rule : Rule) : M Nat := do
  let i := (← get).nodes.size
  if i ≥ 4096 then throwError "too many formulas"
  modify fun s => { s with nodes := s.nodes.push rule }
  return i

def propAtom (p : Expr) (pos : Bool) : M Nat := do
  let xs := (← get).props
  if let some j ← findAtom xs p then return ← node (.prop j pos)
  modify fun s => { s with props := s.props.push p }
  node (.prop xs.size pos)

-- Produce a DAG node for p (or ¬p if !pos). Only append after all children.

partial def parse (p : Expr) (pos : Bool := true) : M Nat := withIncRecDepth do
  checkSystem "rlinear"
  let key := (p, pos)
  if let some i := (← get).propCache[key]? then return i
  let i ← go ()
  modify fun s => { s with propCache := s.propCache.insert key i }
  return i
where
  via (rule : Name) (args : Array Expr) : M Nat := do
    let step := app rule args
    let child ← parse (← inferType step).bindingBody!
    node (.via child step)

  cmpNode (strict : Bool) (x y : Expr) : M Nat := do
    if !pos then return ← via (if strict then ``Logic.notLt else ``Logic.notLe) #[x, y]
    let a ← parseReal x
    let b ← parseReal y
    let prove := Fact.ofCmp (← get).env strict x y a b
    node (.row (b.vec.add a.vec.neg) strict prove)

  go (_ : Unit) : M Nat := do
    if p.isAppOfArity ``Not 1 then
      let q := p.appArg!
      return ← if pos then parse q false else via ``Logic.notNot #[q]
    if let some q ← step? true p then return ← parse q pos
    if p.isConstOf ``True then
      return ← if pos then node .top else via ``Logic.notTrue #[]
    if p.isConstOf ``False then return ← node (if pos then .bot else .top)
    if let .forallE _ a b _ := p then
      if !b.hasLooseBVars && (← isProp a) then
        return ← via (if pos then ``Logic.imp else ``Logic.notImp) #[a, b]
    let .app (.app f x) y := p | return ← propAtom p pos
    if f.isConstOf ``And then
      if !pos then return ← via ``Logic.notAnd #[x, y]
      return ← node (.and (← parse x) (← parse y))
    if f.isConstOf ``Or then
      if !pos then return ← via ``Logic.notOr #[x, y]
      return ← node (.or (← parse x) (← parse y) x y)
    if f.isConstOf ``Iff then
      return ← via (if pos then ``Logic.iffPos else ``Logic.notIff) #[x, y]
    if f.isAppOf ``Eq && (← isDefEq f q(@Eq ℝ)) then
      return ← via (if pos then ``Logic.eq else ``Logic.notEq) #[x, y]
    if f.isAppOf ``LT.lt && (← isDefEq f q((LT.lt : ℝ → ℝ → Prop))) then
      return ← cmpNode true x y
    if f.isAppOf ``LE.le && (← isDefEq f q((LE.le : ℝ → ℝ → Prop))) then
      return ← cmpNode false x y
    propAtom p pos

def solve (goal : Expr) (hints : Array Expr) : M Expr := do
  unless ← isProp goal do throwError "expected propositional goal"
  let h := mkFVar (← mkFreshFVarId)
  let mut todo := #[(← parse goal false, h)]
  for hint in hints do
    let p ← instantiateMVars (← inferType hint)
    unless ← isProp p do throwError "expected propositional hint"
    todo := todo.push (← parse p, hint)
  let mut i := 0
  repeat
    let some hint := (← get).extra[i]? | break
    todo := todo.push (← parse (← inferType hint), hint)
    i := i + 1

  let s := (← get).toProblem
  let proof ← (search s (start s) todo.toList).run' 0
  let xs := if hn : 0 < s.reals.size then RArray.ofArray s.reals hn else RArray.leaf q((0 : ℝ))
  let env ← RArray.toExpr (mkConst ``Box) (fun x => app ``Box.mk #[x]) xs
  let proof := proof.replaceFVar s.env env
  return app ``Logic.notNot #[goal, lam (mkNot goal) (proof.abstract #[h])]

/-- Backend for `rlinear`: prove `goal` (proposition) given `hints` (proof terms),
optionally expanding some definitions. Use on well-typed inputs in the current
local context; does not attempt to assign existing metavariables. -/
public def prove (goal : Expr) (hints : Array Expr) (expand : Array Name := #[])
    (report : Bool := false) : MetaM Expr :=
  withNewMCtxDepth <| withImplicit do
    let hints ← hints.mapM instantiateMVars
    let goal ← instantiateMVars goal
    let proof ← (solve goal hints).run' {
      env := mkFVar (← mkFreshFVarId)
      unfoldNames := expand
      showModel := report }
    unless (← getPostponed).isEmpty do throwError "unsolved universe constraint"
    instantiateMVars proof

open Lean.Elab Tactic

/-- Piecewise linear **real** arithmetic with propositional logic.

* `rlinear [h, ...]` uses the supplied hints (proofs). No other hypotheses.
* `rlinear` without hints uses just the goal.
* `rlinear report (expand := [defName, ...]) [h, ...]`: full syntax
  (all parts optional). `expand`: try unfolding these definitions at
  the head during parsing. `report`: on failure by finding a model in
  the linear relaxation, show assignments to atoms.

Supported:

* Propositional combinations (¬, ∧, ∨, →, ↔, True, False).
* Real (=, ≠, ≤, <, ≥, >).
* Real abs, norm, dist, min, max, if-then-else.
* Real +, -, multiplication and division by constants (denominator nonzero).
  Numerals, decimals and e.g. `10^6` (base numeral ≥ 2 and Nat exponent
  numeral). Constant arithmetic within linear expressions.
* Some set membership notation (e.g. Set.Icc).
* Other real or propositional atoms are uninterpreted.
  Final atoms matched by defeq with instances transparency.

Scope is syntactic; may need to simplify/unfold to get matches.
Head beta/zeta, but e.g. not unfolding local variables during parsing
(atom matching can still unfold them). Use on goals and hints
without metavariables.

Intended for small to moderate expressions. Be selective with hints:

* Branching can get expensive, as can large coefficients.
  Has internal limits (e.g. 128 real atoms, 256 splits, power/decimal
  exponents up to 256, certificate size estimates).
* All hints are parsed; even terms of logically unused hints might
  appear in the proof. As usual beware of expensive defeq or
  expansions; keep goals/hints syntactically simple if necessary. -/
scoped syntax (name := rlinearTac) &"rlinear" (colGt &" report")?
  (colGt " (" &"expand" " := " "[" ident,* "]" ")")? (colGt " [" term,* "]")? : tactic

elab_rules : tactic
  | `(tactic| rlinear $[report%$r]? $[(expand := [$ns,*])]? $[[$hs,*]]?) => do
    let names ← (ns.map (·.getElems) |>.getD #[]).mapM fun n =>
      realizeGlobalConstNoOverloadWithInfo n
    closeMainGoalUsing `rlinear fun goal _ => do
      let hints ← (hs.map (·.getElems) |>.getD #[]).mapM fun stx => elabTerm stx none
      prove goal hints names r.isSome

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealLinear
