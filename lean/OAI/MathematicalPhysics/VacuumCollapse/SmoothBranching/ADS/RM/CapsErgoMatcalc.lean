module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsErgoAlgebra

/-!
# The `matcalc` tactic

A noncommutative polynomial solver for our infinite-matrix formulas (including
application to vectors, adjoints and scalar factors). Can rewrite, e.g. using
a relation to reduce a subword of an expanded expression. The algebra is
unital but **not associative** without hypotheses; the tactic tracks
typings based on `Ready` to justify any reassociation it uses.

## Quickstart

With `ADS.RM` (matrix operations), `Ultra` (`Ev`) and `Micro` (`Arr`, `pair`) open:

```
variable {i j : Hy Type}
variable {d : ([UIdx] → Arr i) → Prop} {e : ([UIdx] → Arr j) → Prop}
variable {A B : [UIdx] → MatOp i i} {C : [UIdx] → MatOp i j}

-- use ring laws, dagger reverses products etc.
example : Ev (((A+B) ⊚ A)† = A† ⊚ A† + A† ⊚ B†) := by matcalc

variable (a : Ready d d A) (b : Ready d d B) (c : Ready d e C)

-- pass Ready hints for associativity
include a b c in
example : Ev (C ⊚ (A+B)^2 = (C ⊚ A) ⊚ (A+B) + C ⊚ B ⊚ (A+B)) := by
  matcalc using [a, b, c]

-- also rewrite
include a b c in
example (h : Ev (A ⊚ B = 1)) : Ev ((C ⊚ A) ⊚ B^2 = C ⊚ B) := by
  matcalc [h] using [a, b, c]

-- and vectors, pairing, Gauss-rational scalars etc.
include a in
example {x : [UIdx] → Arr i} (hx : d x) (h : Ev (A† = A)) :
    Ev ((pair x (Complex.I • A x)).re = 0) := by
  matcalc [h] using [a, hx]
```

Also works with ordinary equations (constant families), and even ordinary
matrices if the entries are complex. In finite dimensions you can use
`+finite` instead of supplying readiness:

```
open scoped Matrix

example {k : Type} [Fintype k] [DecidableEq k] (A B : Matrix k k ℂ)
    (h : B * (A + 1) = 1) : B * A^2 = A - 1 + B := by
  matcalc +finite [h]
```

## Inputs

`matcalc [rewrites] subtracting [equations] using [typing hints]`

Each clause optional; supply comma-separated **terms** in brackets like above
(all inputs should fully elaborate standalone). Can precede the clauses by:

* `+finite`, if all index types are known `Finite` (use instead of typing hints);
* `(steps := 25)`, say, to limit rewrite steps (default 64).

When reduction stalls, the error shows the residual polynomial.

## Language

Goal and rewrite/subtraction equations: `Ev (lhs = rhs)` or plain `lhs = rhs`.
Types (aliases reducible):
* `MatOp`: +, −, `⊚`, dagger, scalar multiplication, small powers, 1, 0.
* `Matrix _ _ ℂ`: similarly, matrix `*`, conjugate transpose `ᴴ`.
* Vectors (`Arr`, i.e. functions to ℂ): matrix application (`A x` resp. `*ᵥ`),
  linear combinations, 0.
* Scalars ℂ and ℝ: ring ops, division by numerals ≥2 (also reciprocals),
  ℝ acting on ℂ, ofReal, re, im, I, conj, `pair`.

All dimensions in `Type`. Scalar multiples by ℝ or ℂ. Powers with literal
natural-number exponent ≤16. Use syntactically visible operations
(with the intended instances). Other expressions are atoms. Atom matching:
defeq at instances transparency.

## Normal form and typings

Embed everything as matrices. Vectors are single-column. Pairing parses as
`x† y` in scalar equations; within vector/matrix expressions, any pairings
(in scalar coefficients) are just scalar atoms. Expand into a sum of terms:

* Gaussian rational coefficient;
* commutative monomial of scalar atoms (and conjugates);
* word of matrix/vector letters (and daggers).

Thus e.g. two pairings don't automatically commute. The word has
parentheses; we right-associate each subtree which is `Ready`, i.e.
admits a composable typing via `Ready` hints on its letters. `using` accepts:

* `Ready D E A` (hold for atomic `MatOp` inputs, before dagger; multiple OK).
* `D x` for a vector atom. Here `D` should be one of the domains in
  a `Ready` or `TestDom` hint, applied to the last argument `x`.
* `TestDom D` (only if needed for vectors).

Domains compared by ordinary defeq. Without typing there's no reassociation.
A `?` in the trace denotes a product not known Ready. For ordinary `Matrix`
letters there's only the `+finite` option to type them.

## Rewriting

Prove `lhs - rhs = 0` by reduction using equations in the same form.
Heuristic, deterministic; not complete, can loop.

Each rewrite is an equation. E.g. `Ev (A ⊚ B = 1 + B ⊚ A)` will rewrite
`A B` to `1 + B A`. In general: the equation yields a polynomial; we pick
its first term with nonempty word that doesn't divide another term in it.
("First": roughly, left-to-right through expansion.) We rewrite with this
as leading term. Nontrivial rewrites must have such a term.

* We first subtract any `subtracting` polynomials from the goal polynomial
  (dimensions must agree after embedding).
* Repeatedly apply the **first** applicable rewrite to some term (preferring
  long words), at a leftmost match. Term divisibility: ignore the number
  coefficient, scalar monomial must divide, word must be a subword (looking
  in any Ready subtree) or subtree.
* This means: add a suitable multiple (words on either side and scalar factor)
  of the rewrite polynomial, to eliminate the matched term. Succeed at zero.

For more control, pass explicitly lifted equations. E.g.:

* `MC.rev h` reverses an `Ev` equation, possibly changing the leading term.
* To rewrite daggers too, pass also `MC.lift h (fun X => X†)`.
* To use an equation explicitly multiplied on both sides:
  `subtracting [MC.lift h (fun X => L ⊚ X ⊚ R)]`.
* For ordinary equations, use symmetry / `congrArg` instead.

## Caveats

Intended for modest algebraic tasks. As with a ring tactic, cost can grow fast
with powers or large expansions. Some internal size limits (e.g., polynomials
and words of length ≤128). Avoid giant or deeply nested terms or too many
rewrite steps. Use straightforward defeq: no tricky aliases or instance diamonds.

## Implementation

An explicit certificate of normalization/reduction is built: for scalability,
these are mostly applications of fixed theorems, and reuse common subterms.
Below, namespace `Matcalc.P` has these little constructors and the code around
them is the corresponding meta-level algorithm. We use a single normalizer
throughout, with the embeddings above. Normalize also the adjoint, bottom-up.
Intern atoms. For each word maintain a table of possible typings.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section

open Ultra Micro
open scoped ComplexConjugate

namespace MC

variable {α β : Hy Type} {x y : [UIdx] → α}

/-- For `matcalc`: lift a rewrite through the given map. -/
theorem lift (h : Ev (x = y)) (f : [UIdx] → α → β) : Ev (f x = f y) :=
  h.mono (fun e => congrArg f e)

/-- For `matcalc`: reverse a rewrite (to affect leading term). -/
theorem rev (h : Ev (x = y)) : Ev (y = x) := h.mono (fun e => e.symm)

end MC

-- Solver internals.

namespace Matcalc
open Lean

/-! ## Gaussian rational coefficients -/

namespace P -- object-level proof constructors

@[expose] section

/-- `(a + b i)/(d+1)` -/
structure G where
  a : Int
  b : Int
  d : Nat

namespace G

def D (x : G) : ℤ := (x.d : ℤ) + 1

def plus (x y z : G) : Bool :=
  ((x.a * y.D + x.D * y.a) * z.D == z.a * (x.D * y.D)) &&
  ((x.b * y.D + x.D * y.b) * z.D == z.b * (x.D * y.D))

def times (x y z : G) : Bool :=
  ((x.a * y.a - x.b * y.b) * z.D == z.a * (x.D * y.D)) &&
  ((x.a * y.b + x.b * y.a) * z.D == z.b * (x.D * y.D))

def bar (x : G) : G := ⟨x.a, -x.b, x.d⟩

noncomputable def val (x : G) : ℂ := ⟨x.a / (x.D : ℝ), x.b / (x.D : ℝ)⟩

theorem zero : (mk 0 0 0).val = 0 := by simp [val]; rfl
theorem one : (mk 1 0 0).val = 1 := by simp [val, D]; rfl

theorem conj_val (x : G) : conj x.val = x.bar.val := by
  apply Complex.ext <;> simp [val, D, bar, neg_div]

private theorem dn (x : G) : (x.D : ℝ) ≠ 0 := by
  exact_mod_cast show x.D ≠ 0 by unfold D; omega

theorem add (x y z : G) (h : x.plus y z = true) : x.val + y.val = z.val := by
  simp only [plus, Bool.and_eq_true, beq_iff_eq] at h
  apply Complex.ext <;>
    simp only [val, Complex.add_re, Complex.add_im, div_add_div _ _ (dn x) (dn y),
      div_eq_div_iff (mul_ne_zero (dn x) (dn y)) (dn z)]
  · exact_mod_cast h.left
  · exact_mod_cast h.right

theorem mul (x y z : G) (h : x.times y z = true) : x.val * y.val = z.val := by
  simp only [times, Bool.and_eq_true, beq_iff_eq] at h
  apply Complex.ext <;>
    simp only [val, Complex.mul_re, Complex.mul_im, div_mul_div_comm,
      div_sub_div_same, ← add_div,
      div_eq_div_iff (mul_ne_zero (dn x) (dn y)) (dn z)]
  · exact_mod_cast h.left
  · exact_mod_cast h.right

end G
end

theorem checked : true = true := rfl

end P

meta section

structure Gauss where
  re : Rat
  im : Rat
  deriving BEq, Inhabited

namespace Gauss

instance {n : Nat} : OfNat Gauss n := ⟨⟨n, 0⟩⟩
instance : Neg Gauss := ⟨fun x => ⟨-x.re, -x.im⟩⟩
instance : Add Gauss := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
instance : Mul Gauss := ⟨fun x y =>
  ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩⟩

def bar (x : Gauss) : Gauss := ⟨x.re, -x.im⟩

def inv (x : Gauss) : Gauss :=
  let d := x.re * x.re + x.im * x.im
  ⟨x.re / d, -x.im / d⟩

def i : Gauss := ⟨0, 1⟩

instance : ToMessageData Gauss where
  toMessageData x := toMessageData <|
    if x.im == 0 then toString x.re
    else if x.re == 0 then s!"{x.im}i"
    else s!"({x.re}+{x.im}i)"

/-- Deterministic encoding in lowest terms. -/
def expr (x : Gauss) : Expr :=
  let d := Nat.lcm x.re.den x.im.den
  let encode (q : Rat) := match q.num * Int.ofNat (d / q.den) with
    | .ofNat n => mkApp (mkConst ``Int.ofNat) (mkRawNatLit n)
    | .negSucc n => mkApp (mkConst ``Int.negSucc) (mkRawNatLit n)
  mkApp3 (mkConst ``P.G.mk) (encode x.re) (encode x.im) (mkRawNatLit (d - 1))

end Gauss

def checked := mkConst ``P.checked

end

/-! ## Matrix equalities -/

namespace P
@[expose] noncomputable section

-- Internally use explicit UIdx arguments.

abbrev Idx := UIdx → Type
abbrev M (i j : Idx) := (u : UIdx) → MatOp (i u) (j u)
abbrev V (i : Idx) := (u : UIdx) → Arr (i u)
abbrev S := UIdx → ℂ

variable {i j k : Idx}

def zero : M i j := fun _ => 0
def one : M i i := fun _ => 1
def add (x y : M i j) : M i j := fun u => x u + y u
def mul (x : M j k) (y : M i j) : M i k := fun u => x u ⊚ y u
def neg (x : M i j) : M i j := fun u => -x u
def dag (x : M i j) : M j i := fun u => (x u)†

def E (x y : M i j) := Ev (fun [u : UIdx] => x u = y u)

theorem all {x y : M i j} (h : ∀ u, x u = y u) : E x y := Ev.of_forall (by intro; exact h _)

theorem refl (x : M i j) : E x x := all fun _ => rfl

theorem symm (x y : M i j) (a : E x y) : E y x := Ev.mono a Eq.symm

theorem trans (x y z : M i j) (a : E x y) (b : E y z) : E x z :=
  (Ev.and a b).mono fun h => h.1.trans h.2

end
end P

meta section

def app (n : Name) (xs : Array Expr) := mkAppN (mkConst n) xs

/-- Shape of a matrix. Most proof constructors for a matrix task
take `src tgt` as the first two arguments. -/
structure Shape where
  src : Expr
  tgt : Expr
  deriving Inhabited, BEq, Hashable

namespace Shape

def sq (i : Expr) : Shape := ⟨i, i⟩
def rev (s : Shape) : Shape := ⟨s.tgt, s.src⟩
def comp (s t : Shape) : Shape := ⟨t.src, s.tgt⟩

def use (s : Shape) (n : Name) (xs : Array Expr := #[]) :=
  mkAppN (mkApp2 (mkConst n) s.src s.tgt) xs

def use2 (s t : Shape) (n : Name) (xs : Array Expr) :=
  mkAppN (mkApp3 (mkConst n) t.src s.src s.tgt) xs

def zero (s : Shape) := s.use ``P.zero
def one (i : Expr) := app ``P.one #[i]
def add (s : Shape) (x y : Expr) := s.use ``P.add #[x, y]
def neg (s : Shape) (x : Expr) := s.use ``P.neg #[x]
def dag (s : Shape) (x : Expr) := s.use ``P.dag #[x]
def mul (s t : Shape) (x y : Expr) := s.use2 t ``P.mul #[x, y]

def refl (s : Shape) (x : Expr) := s.use ``P.refl #[x]
def trans (s : Shape) (x y z p q : Expr) := s.use ``P.trans #[x, y, z, p, q]

end Shape

end

/-! ## Words

Noncommuting atoms are matrices (or vectors as one-column matrices).
In a parenthesized product of these, any subtree admitting `Ready`
derivation should be right-associated. At each subtree we cache all
input/output domain pairs with such a derivation (using hints at the leaves).
-/

namespace P
@[expose] section

variable {i j k l : Idx}

abbrev Dom (i : Idx) := ([u : UIdx] → Arr (i u)) → Prop

def Typed (x : M i j) (d : Dom i) (e : Dom j) :=
  Ready (I := @i) (J := @j) d e (@x)

theorem typedDag (x : M i j) (d e) (h : Typed x d e) : Typed (dag x) e d :=
  Ready.dag h

theorem typedMul (x : M j k) (y : M i j) (d e f)
    (a : Typed x e f) (b : Typed y d e) : Typed (mul x y) d f :=
  Ready.mul a b

theorem rotate (x : M k l) (y : M j k) (z : M i j) (w : M i k)
    (d e f g) (a : Typed x f g) (b : Typed y e f) (c : Typed z d e)
    (h : E (mul y z) w) :
    E (mul (mul x y) z) (mul x w) :=
  trans _ (mul x (mul y z)) _ (Ready.mul_assoc a b c)
    (Ev.mono h (fun he => congrArg (MatOp.mul _) he))

theorem leftUnit (x : M i j) : E (mul one x) x :=
  all fun _ => MatOp.one_mul _

theorem rightUnit (x : M i j) : E (mul x one) x :=
  all fun _ => MatOp.mul_one _

end
end P

meta section
open Meta

/-- One row of a Ready table. Source and target are canonical domains. -/
structure Typing where
  src : Expr
  tgt : Expr
  proof : Expr

def Typing.dag (s : Shape) (x : Expr) (a : Typing) : Typing :=
  ⟨a.tgt, a.src, s.use ``P.typedDag #[x, a.src, a.tgt, a.proof]⟩

structure Header where
  shape : Shape
  expr : Expr
  length : Nat
  table : Array Typing
  deriving Inhabited

inductive Word where
  | empty (h : Header)
  | letter (h : Header) (key : Nat)
  | fork (h : Header) (x y : Word)
  deriving Inhabited

namespace Word

def head : Word → Header
  | empty h | letter h _ | fork h .. => h

def expr (x : Word) := x.head.expr
def shape (x : Word) := x.head.shape
def table (x : Word) := x.head.table
def length (x : Word) := x.head.length
def ready (x : Word) := !x.table.isEmpty

/-- Empty words all count as equal (for adding, where shapes are fixed).
Equal nonempty words have identical letters, hence the same shape. -/
def same : Word → Word → Bool
  | empty _, empty _ => true
  | letter _ a, letter _ b => a == b
  | fork _ a b, fork _ c d => same a c && same b d
  | _, _ => false

def unit (i : Expr) : Word := empty ⟨.sq i, Shape.one i, 0, #[]⟩

/-- Given two nonempty words, make a (non-normalizing) product. -/
def join (x y : Word) : MetaM Word := do
  let mut table : Array Typing := #[]

  let n := x.length + y.length
  if n > 128 then throwError "matcalc: word too long"
  let s := x.shape
  let t := y.shape
  for a in x.table do
    for b in y.table do
      if a.src == b.tgt && !table.any (fun c => c.src == b.src && c.tgt == a.tgt) then
        let proof := s.use2 t ``P.typedMul
          #[x.expr, y.expr, b.src, b.tgt, a.tgt, a.proof, b.proof]
        if table.size >= 64 then throwError "matcalc: too many Ready derivations"
        table := table.push ⟨b.src, a.tgt, proof⟩
  return fork ⟨s.comp t, s.mul t x.expr y.expr, n, table⟩ x y

def path? (x y z : Word) : Option (Typing × Typing × Typing) := Id.run do
  if x.ready && z.ready then
    for b in y.table do
      if let some a := x.table.find? (·.src == b.tgt) then
        if let some c := z.table.find? (·.tgt == b.src) then
          return some (a, b, c)
  return none

/-- Normalizing multiplication, producing a word and an `E` certificate. -/
partial def mul (l r : Word) : MetaM (Word × Expr) := do
  Core.checkSystem "matcalc"
  if l.length == 0 then return (r, r.shape.use ``P.leftUnit #[r.expr])
  if r.length == 0 then return (l, l.shape.use ``P.rightUnit #[l.expr])
  if let fork _ x y := l then
    if let some (a, b, c) := path? x y r then
      -- whole word admits readiness: x has length 1 since l was normalized
      let (w, proof) ← mul y r

      return (← join x w, app ``P.rotate
        #[r.shape.src, y.shape.src, x.shape.src, x.shape.tgt,
          x.expr, y.expr, r.expr, w.expr,
          c.src, b.src, a.src, a.tgt, a.proof, b.proof, c.proof, proof])
  let w ← join l r
  return (w, w.shape.refl w.expr)

end Word
end

/-! ## Monomials

Gaussian rational coefficient (nonzero), commutative product of scalar
atoms, word. We use a sorted list for the commutative part.
-/

namespace P
@[expose] noncomputable section

variable {i j k : Idx}

def single (g : G) (s : S) (w : M i j) : M i j :=
  fun u => (g.val * s u) • w u

def snil : S := fun _ => 1
def cons (s t : S) : S := fun u => s u * t u

-- Proofs of merging sorted lists of scalars.

theorem mergeL (t : S) : cons snil t = t := funext fun _ => one_mul _

theorem mergeR (s : S) : cons s snil = s := funext fun _ => mul_one _

theorem firstL (a s t z : S) (h : cons s t = z) :
    cons (cons a s) t = cons a z := by
  rw [← h]; exact funext fun _ => mul_assoc ..

theorem firstR (a s t z : S) (h : cons s t = z) :
    cons s (cons a t) = cons a z := by
  rw [← h]; exact funext fun _ => mul_left_comm ..

theorem mulSingle (a b c : G) (r s t : S) (x : M j k) (y : M i j) (z : M i k)
    (g : a.times b c = true) (q : cons r s = t) (w : E (mul x y) z) :
    E (mul (single a r x) (single b s y)) (single c t z) := by
  subst t
  apply Ev.mono w
  intro u h
  simp only [mul, single, cons] at *
  rw [MatOp.smul_mul, MatOp.mul_smul, h, smul_smul, mul_mul_mul_comm, G.mul a b c g]

end
end P

meta section
open Meta

structure Factor where
  key : Nat
  expr : Expr

inductive Bag where
  | nil
  | node (head : Factor) (tail : Bag) (cachedExpr : Expr)
  deriving Inhabited

namespace Bag

def expr : Bag → Expr
  | nil => mkConst ``P.snil
  | node _ _ e => e

def cons (a : Factor) (s : Bag) : Bag :=
  node a s (app ``P.cons #[a.expr, s.expr])

def length : Bag → Nat
  | nil => 0
  | node _ s _ => s.length + 1

def same : Bag → Bag → Bool
  | nil, nil => true
  | node a s _, node b t _ => a.key == b.key && same s t
  | _, _ => false

partial def merge (s t : Bag) : Bag × Expr :=
  match s, t with
  | nil, _ => (t, app ``P.mergeL #[t.expr])
  | _, nil => (s, app ``P.mergeR #[s.expr])
  | node a u _, node b v _ =>
    if a.key ≤ b.key then
      let (z, p) := merge u t
      (cons a z, app ``P.firstL #[a.expr, u.expr, t.expr, z.expr, p])
    else
      let (z, p) := merge s v
      (cons b z, app ``P.firstR #[b.expr, s.expr, v.expr, z.expr, p])

/-- Remaining factors, if t divides s. -/
def quotient : Bag → Bag → Option Bag
  | s, nil => some s
  | nil, _ => none
  | node a s _, t@(node b u _) =>
    if a.key == b.key then quotient s u
    else if a.key < b.key then (quotient s t).map (cons a)
    else none

end Bag

def Gauss.check (x : Gauss) : MetaM Unit :=
  if ok x.re && ok x.im then pure ()
  else throwError "matcalc: coefficient too large"
where ok (q : Rat) := q.num.natAbs.log2 < 4096 && q.den.log2 < 4096

structure Mon where
  coeff : Gauss
  bag : Bag
  word : Word
  deriving Inhabited

namespace Mon

def shape (x : Mon) := x.word.shape

def expr (x : Mon) :=
  x.shape.use ``P.single #[x.coeff.expr, x.bag.expr, x.word.expr]

/-- Like terms? -/
def like (x y : Mon) := x.word.same y.word && x.bag.same y.bag

def mul (x y : Mon) : MetaM (Mon × Expr) := do
  let c := x.coeff * y.coeff
  c.check
  if x.bag.length + y.bag.length > 128 then throwError "matcalc: too many factors"
  let (s, q) := x.bag.merge y.bag
  let (w, p) ← x.word.mul y.word
  let proof := x.shape.use2 y.shape ``P.mulSingle
    #[x.coeff.expr, y.coeff.expr, c.expr,
      x.bag.expr, y.bag.expr, s.expr,
      x.word.expr, y.word.expr, w.expr, checked, q, p]
  return (⟨c, s, w⟩, proof)

end Mon
end

/-! ## Polynomials

Lists of monomials (like terms collected). The ordering matters
for the strategy of applying rewrite rules. To add `x + y` we visit
`x` first, pulling terms out of `y` as needed to combine like terms.
-/

namespace P
variable {i j : Idx}

theorem leftZero (y : M i j) : E (add zero y) y := all fun _ => zero_add _
theorem rightZero (x : M i j) : E (add x zero) x := all fun _ => add_zero _

-- Pull a term n out of a polynomial: if p=n+q then m+p=n+(m+q).

theorem pull (m n p q : M i j) (h : E p (add n q)) :
    E (add m p) (add n (add m q)) :=
  Ev.mono h (fun e => (congrArg (_ + ·) e).trans (add_left_comm ..))

-- No matching term in y.

theorem keep (m x y z : M i j) (h : E (add x y) z) :
    E (add (add m x) y) (add m z) :=
  Ev.mono h (fun e => (add_assoc ..).trans (congrArg (_ + ·) e))

-- Match, using an extraction and an addition.

theorem combine (a b : G) (s : S) (w x y t z : M i j)
    (p : E y (add (single b s w) t)) (q : E (add x t) z)
    (c : G) (h : a.plus b c = true) :
    E (add (add (single a s w) x) y) (add (single c s w) z) := by
  apply (Ev.and p q).mono
  intro u e
  simp only [add, single] at *
  rw [e.1, add_add_add_comm, e.2, ← add_smul, ← add_mul, G.add a b c h]

theorem cancel (a b : G) (s : S) (w x y t z : M i j)
    (p : E y (add (single b s w) t)) (q : E (add x t) z)
    (h : a.plus b ⟨0, 0, 0⟩ = true) :
    E (add (add (single a s w) x) y) z :=
  trans _ _ _ (combine a b s w x y t z p q _ h) (all fun u => by
    simp only [add, single, G.zero, zero_mul, zero_smul, zero_add])

end P

meta section
open Meta

inductive Poly where
  | nil (shape : Shape)
  | node (mon : Mon) (tail : Poly) (cachedExpr : Expr)
  deriving Inhabited

namespace Poly

def shape : Poly → Shape
  | nil s => s
  | node m .. => m.shape

def expr : Poly → Expr
  | nil s => s.zero
  | node _ _ e => e

def isZero : Poly → Bool
  | nil _ => true
  | _ => false

def length : Poly → Nat
  | nil _ => 0
  | node _ t _ => t.length + 1

def check (x : Poly) : MetaM Unit :=
  if x.length ≤ 128 then pure () else throwError "matcalc: polynomial too long"

def cons (m : Mon) (x : Poly) : Poly := node m x (m.shape.add m.expr x.expr)

def only (m : Mon) : Poly := cons m (.nil m.shape)

/-- Find and extract the term like n, returning term/remainder/certificate. -/
def extract? (n : Mon) : Poly → Option (Mon × Poly × Expr)
  | nil _ => none
  | node m y e =>
    if n.like m then some (m, y, m.shape.refl e)
    else (extract? n y).map fun (k, z, p) =>
      (k, cons m z, m.shape.use ``P.pull #[m.expr, k.expr, y.expr, z.expr, p])

private partial def addAux (u y : Poly) : MetaM (Poly × Expr) := do
  Core.checkSystem "matcalc"
  let s := u.shape
  let node m x _ := u
    | return (y, s.use ``P.leftZero #[y.expr])
  if y.isZero then
    return (u, s.use ``P.rightZero #[u.expr])
  match extract? m y with
  | none =>
    let (z, q) ← addAux x y
    return (cons m z, s.use ``P.keep #[m.expr, x.expr, y.expr, z.expr, q])
  | some (n, t, p) =>
    let (z, q) ← addAux x t
    let c := m.coeff + n.coeff
    let common := #[m.coeff.expr, n.coeff.expr, m.bag.expr, m.word.expr,
      x.expr, y.expr, t.expr, z.expr, p, q]
    if c == 0 then
      return (z, s.use ``P.cancel (common.push checked))
    c.check
    let proof := s.use ``P.combine ((common.push c.expr).push checked)
    return (cons { m with coeff := c } z, proof)

def add (x y : Poly) : MetaM (Poly × Expr) := do
  let r ← addAux x y
  r.1.check
  return r

end Poly
end

namespace P

variable {i j k : Idx}

theorem zeroLeft (y : M i j) : E (mul (zero : M j k) y) zero := all fun _ => MatOp.zero_mul _

theorem zeroRight (x : M j k) : E (mul x (zero : M i j)) zero := all fun _ => MatOp.mul_zero _

theorem distribL (x : M j k) (m y : M i j) (n z : M i k)
    (a : E (mul x m) n) (b : E (mul x y) z) :
    E (mul x (add m y)) (add n z) := by
  apply (Ev.and a b).mono
  intro u e
  simp only [mul, add] at *
  rw [MatOp.mul_add, e.1, e.2]

theorem distribR (m x : M j k) (y : M i j) (u v z : M i k)
    (a : E (mul m y) u) (b : E (mul x y) v) (c : E (add u v) z) :
    E (mul (add m x) y) z := by
  apply trans _ _ _ _ c
  apply (Ev.and a b).mono
  intro u e
  simp only [mul, add] at *
  rw [MatOp.add_mul, e.1, e.2]

end P

meta section
open Meta
namespace Poly

-- We rely on multiplying by a fixed monomial not needing further
-- collection. Indeed letters are recoverable by prefix length, and
-- a ready word already has canonical parentheses; at unready
-- concatenations we just keep parentheses. Bags cancel as usual.

partial def mulMon (m : Mon) (y : Poly) : MetaM (Poly × Expr) := do
  let s := m.shape
  let t := y.shape
  match y with
  | nil _ =>
    return (nil (s.comp t), s.use2 t ``P.zeroRight #[m.expr])
  | node n v _ =>
    let (k, p) ← m.mul n
    let (z, q) ← mulMon m v
    return (cons k z, s.use2 t ``P.distribL #[m.expr, n.expr, v.expr, k.expr, z.expr, p, q])

partial def mul (x y : Poly) : MetaM (Poly × Expr) := do
  let s := x.shape
  let t := y.shape
  if y.isZero then return (nil (s.comp t), s.use2 t ``P.zeroRight #[x.expr])
  match x with
  | nil _ =>
    return (nil (s.comp t), s.use2 t ``P.zeroLeft #[y.expr])
  | node m xs _ =>
    let (u, p) ← mulMon m y
    let (v, q) ← mul xs y
    let (z, r) ← add u v
    return (z, s.use2 t ``P.distribR #[m.expr, xs.expr, y.expr, u.expr, v.expr, z.expr, p, q, r])

end Poly
end

namespace P
variable {i j : Idx}

theorem negZero : E (neg (zero : M i j)) zero := all fun _ => neg_zero

theorem negTerm (a b : G) (s : S) (w x y : M i j)
    (h : a.plus b ⟨0, 0, 0⟩ = true) (p : E (neg x) y) :
    E (neg (add (single a s w) x)) (add (single b s w) y) := by
  have hc := (G.add a b _ h).trans G.zero
  apply Ev.mono p
  intro u e
  simp only [neg, add, single] at *
  rw [neg_add, e, ← neg_smul, ← neg_mul, neg_eq_of_add_eq_zero_right hc]

end P

meta section

def Poly.neg : Poly → Poly × Expr
  | .nil s => (.nil s, s.use ``P.negZero)
  | .node m x _ =>
    let (y, p) := x.neg
    let c := -m.coeff
    (.cons { m with coeff := c } y, m.shape.use ``P.negTerm
      #[m.coeff.expr, c.expr, m.bag.expr, m.word.expr, x.expr, y.expr, checked, p])

end

/-! ## Normalization results -/

namespace P
variable {i j k : Idx}

theorem normAdd (x y u v z : M i j) (a : E x u) (b : E y v) (c : E (add u v) z) :
    E (add x y) z := by
  apply trans _ _ _ _ c
  apply (Ev.and a b).mono
  intro s h
  simp only [add]
  rw [h.1, h.2]

theorem normMul (x : M j k) (y : M i j) (u : M j k) (v : M i j) (z : M i k)
    (a : E x u) (b : E y v) (c : E (mul u v) z) :
    E (mul x y) z := by
  apply trans _ _ _ _ c
  apply (Ev.and a b).mono
  intro s h
  simp only [mul]
  rw [h.1, h.2]

theorem normNeg (x u z : M i j) (a : E x u) (b : E (neg u) z) : E (neg x) z := by
  apply trans _ _ _ _ b
  exact Ev.mono a (fun e => congrArg (- ·) e)

theorem baseTerm (w : M i j) : E w (add (single ⟨1, 0, 0⟩ snil w) zero) :=
  all fun _ => by simp only [add, single, zero, G.one, snil, mul_one, one_smul, add_zero]

end P

meta section
open Meta

structure NF where
  input : Expr
  poly : Poly
  proof : Expr    -- `E input poly`
  deriving Inhabited

namespace NF

def shape (x : NF) := x.poly.shape

def ofPoly (p : Poly) : NF := ⟨p.expr, p, p.shape.refl p.expr⟩

def zero (s : Shape) := ofPoly (.nil s)

def ofWord (w : Word) : NF :=
  ⟨w.expr, .only ⟨1, .nil, w⟩, w.shape.use ``P.baseTerm #[w.expr]⟩

def via (x : NF) (input h : Expr) : NF :=
  ⟨input, x.poly, x.shape.trans input x.input x.poly.expr h x.proof⟩

def add (x y : NF) : MetaM NF := do
  let (z, p) ← x.poly.add y.poly
  return ⟨x.shape.add x.input y.input, z, x.shape.use ``P.normAdd
    #[x.input, y.input, x.poly.expr, y.poly.expr, z.expr, x.proof, y.proof, p]⟩

def mul (x y : NF) : MetaM NF := do
  let (z, p) ← x.poly.mul y.poly
  return ⟨x.shape.mul y.shape x.input y.input, z, x.shape.use2 y.shape ``P.normMul
    #[x.input, y.input, x.poly.expr, y.poly.expr, z.expr, x.proof, y.proof, p]⟩

def neg (x : NF) : NF :=
  let (z, p) := x.poly.neg
  ⟨x.shape.neg x.input, z, x.shape.use ``P.normNeg
    #[x.input, x.poly.expr, z.expr, x.proof, p]⟩

end NF
end

namespace P

variable {i j k : Idx}

theorem dagVia (x y : M i j) (h : E x y) : E (dag x) (dag y) :=
  Ev.mono h (fun e => congrArg MatOp.dag e)

theorem dagDag (x : M i j) : E (dag (dag x)) x :=
  all fun _ => MatOp.dag_dag _

theorem dagAdd (x y : M i j) : E (dag (add x y)) (add (dag x) (dag y)) :=
  all fun _ => MatOp.dag_add ..

theorem dagMul (x : M j k) (y : M i j) : E (dag (mul x y)) (mul (dag y) (dag x)) :=
  all fun _ => MatOp.dag_mul ..

theorem dagNeg (x : M i j) : E (dag (neg x)) (neg (dag x)) :=
  all fun _ => MatOp.dag_neg _

theorem dagZero : E (dag (zero : M i j)) zero := all fun _ => MatOp.dag_zero
theorem dagOne : E (dag (one : M i i)) one := all fun _ => MatOp.dag_one

end P

meta section
open Meta

/-- For convenience we normalize both orientations in one pass. -/
structure Value where
  pos : NF
  adjoint : NF -- input is dagger of pos input
  deriving Inhabited

namespace Value

def shape (x : Value) := x.pos.shape
def input (x : Value) := x.pos.input

def orient (p q : NF) (h : Expr) : Value :=
  ⟨p, q.via (p.shape.dag p.input) h⟩

def via (x : Value) (input h : Expr) : Value :=
  orient (x.pos.via input h) x.adjoint (x.shape.use ``P.dagVia #[input, x.input, h])

def changeInput (x : Value) (input : Expr) : Value :=
  ⟨{ x.pos with input }, { x.adjoint with input := x.shape.dag input }⟩

def zero (s : Shape) : Value :=
  orient (.zero s) (.zero s.rev) (s.use ``P.dagZero)

def one (i : Expr) : Value :=
  let p := NF.ofWord (.unit i)
  orient p p (app ``P.dagOne #[i])

def dag (x : Value) : Value :=
  orient x.adjoint x.pos (x.shape.use ``P.dagDag #[x.input])

def add (x y : Value) : MetaM Value := do
  return orient (← x.pos.add y.pos) (← x.adjoint.add y.adjoint)
    (x.shape.use ``P.dagAdd #[x.input, y.input])

def mul (x y : Value) : MetaM Value := do
  return orient (← x.pos.mul y.pos) (← y.adjoint.mul x.adjoint)
    (x.shape.use2 y.shape ``P.dagMul #[x.input, y.input])

def neg (x : Value) : Value :=
  orient x.pos.neg x.adjoint.neg (x.shape.use ``P.dagNeg #[x.input])

def letter (key : Nat) (s : Shape) (x : Expr) (ts : Array Typing) : Value :=
  let ts' := ts.map (Typing.dag s x)
  ⟨.ofWord (.letter ⟨s, x, 1, ts⟩ (2 * key)),
    .ofWord (.letter ⟨s.rev, s.dag x, 1, ts'⟩ (2 * key + 1))⟩

end Value
end

/-! ## Reduction by rewrite rules

An equation gives a polynomial equated to zero (normalize LHS minus RHS).
Rewrite `A B → ...` means: among the residual terms, find one with the matching
subword. Add an appropriate multiple of the rewrite rule's polynomial to our
residual polynomial, eliminating the term. Iterate.
-/

meta section
open Meta

initialize registerTraceClass `OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Matcalc

def Poly.list : Poly → List Mon
  | .nil _ => []
  | .node m x _ => m :: x.list

/-- Multiply by a word on one side. -/
inductive Step where
  | left (w : Word)
  | right (w : Word)

/-- Look for a proper prefix in a right-associated word; return remainder. -/
def Word.suffix? (lead : Word) : Word → Option Word
  | .fork _ x y =>
    if lead.same x then some y else
    match lead with
    | .fork _ a b => if a.same x then Word.suffix? b y else none
    | _ => none
  | _ => none

/-- Look for a nonempty subword. Exact subtree, or within any ready subtree.
Report the steps multiplying out from this subword, in reverse order. -/
partial def Word.find? (lead w : Word) : Option (List Step) := do
  if lead.length ≥ w.length then
    if lead.length == w.length && lead.same w then return [] else return ← none
  let .fork _ x y := w | none
  if w.ready then
    if let some r := Word.suffix? lead w then return [.right r]
  else
    if let some steps := Word.find? lead x then return .right y :: steps
  return .left x :: (← Word.find? lead y)

/-- Monomial division (ignoring Gaussian coefficients). -/
def division? (lead m : Mon) : Option (List Step × Bag) := do
  return (← Word.find? lead.word m.word, ← m.bag.quotient lead.bag)

/-- First nonempty-word term which does not divide another term. -/
def leading? (p : Poly) : MetaM (Option Mon) := do
  let ms := p.list
  for m in ms do
    Core.checkSystem "matcalc"
    if m.word.length != 0 && !ms.any (fun n => !m.like n && (division? m n).isSome) then
      return some m
  return none

/-- A fact is a normalization from zero. -/
abbrev Fact := NF

/-- Adapt input by an `E` in the other direction. -/
def NF.viaRev (x : NF) (input h : Expr) : NF :=
  x.via input (x.shape.use ``P.symm #[x.input, input, h])

def timesLeft (m : Mon) (f : Fact) : MetaM Fact := do
  let x := NF.ofPoly (.only m)
  let y ← x.mul f
  return y.viaRev y.shape.zero (x.shape.use2 f.shape ``P.zeroRight #[x.input])

def timesRight (m : Mon) (f : Fact) : MetaM Fact := do
  let x := NF.ofPoly (.only m)
  let y ← f.mul x
  return y.viaRev y.shape.zero (f.shape.use2 x.shape ``P.zeroLeft #[x.input])

def addFact (f : Fact) (x : NF) : MetaM NF := do
  return (← f.add x).viaRev x.input (x.shape.use ``P.leftZero #[x.input])

def negFact (f : Fact) : Fact :=
  f.neg.viaRev f.shape.zero (f.shape.use ``P.negZero)

/-- Given steps (now in forward order) and a coefficient multiplier,
multiply through a fact. -/
def times (f : Fact) (steps : List Step) (c : Gauss) (b : Bag) : MetaM Fact := do
  c.check
  if steps.isEmpty then
    if b.length == 0 then
      if c == 1 then return f
      if c == -1 then return negFact f
    return ← timesLeft ⟨c, b, .unit f.shape.tgt⟩ f
  let mut f := f
  let mut c := c
  let mut b := b
  for step in steps do
    match step with
    | .left w => f ← timesLeft ⟨c, b, w⟩ f
    | .right w => f ← timesRight ⟨c, b, w⟩ f
    c := 1
    b := .nil
  return f

/-! Diagnostics. Atom numbers as in the legend on failure, or in traces.
Dagger/conjugation bit stored in the key. -/

private def signedLabel (base : String) (k : Nat) : String :=
  s!"{base}{k / 2}" ++ if k % 2 == 1 then "†" else ""

def Word.display : Word → String
  | .empty _ => "1"
  | .letter _ k => signedLabel "x" k
  | .fork h x y =>
    let sign := if h.table.isEmpty then "?" else ""
    s!"({x.display} {y.display}){sign}"

def Bag.display : Bag → String
  | .nil => ""
  | .node a s _ => s!"{signedLabel "c" a.key} {s.display}"

instance : ToMessageData Mon where
  toMessageData m := m!"{m.coeff} {m.bag.display}• {m.word.display}"

instance : ToMessageData Poly where
  toMessageData p := if p.isZero then m!"0" else
    .joinSep (p.list.map toMessageData) m!"\n+ "

structure Rule where
  index : Nat
  fact : Fact
  lead : Mon

def reduceStep? (rules : Array Rule) (x : NF) : MetaM (Option NF) := do
  let ms := x.poly.list.mergeSort (·.word.length ≥ ·.word.length)
  for r in rules do
    Core.checkSystem "matcalc"
    for m in ms do
      if let some (steps, b) := division? r.lead m then
        trace[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Matcalc] "rule {r.index}, reducing {m}"
        let c := -(m.coeff * r.lead.coeff.inv)
        return some (← addFact (← times r.fact steps.reverse c b) x)
  return none

/-- Reduce residual to zero or report failure. -/
def reduceToZero (rules : Array Rule) (x : NF) (steps : Nat) (legend : MessageData) :
    MetaM NF := do
  trace[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Matcalc] "{legend}"
  trace[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Matcalc] "residual:{indentD (toMessageData x.poly)}"
  if x.poly.isZero then return x
  let mut x := x
  for _ in [:steps] do
    let some y ← reduceStep? rules x |
      throwError "matcalc: residual:{indentD (toMessageData x.poly)}\n{legend}"
    if y.poly.isZero then return y
    x := y
  throwError "matcalc: rewrite step limit ({steps}) reached; possibly looping. \
    Use `set_option trace.matcalc true` to see reductions.\n\
    Residual:{indentD (toMessageData x.poly)}\n{legend}"

end

/-! ## Embeddings and operations -/

namespace P
@[expose] noncomputable section

variable {i j : Idx}

def center (i : Idx) (c : S) : M i i := fun u => c u • 1

theorem baseCenter (i : Idx) (c : S) :
    E (center i c) (add (single ⟨1, 0, 0⟩ (cons c snil) one) zero) :=
  all fun _ => by simp only [add, single, cons, snil, zero, G.one, one_mul, mul_one, add_zero]; rfl

def con (i : Idx) (g : G) := center i (fun _ => g.val)

theorem baseCon (i : Idx) (g : G) :
    E (con i g) (add (single g snil one) zero) :=
  all fun _ => by simp only [add, single, snil, zero, mul_one, add_zero]; rfl

def cj (c : S) : S := fun u => conj (c u)

theorem dagCenter (i : Idx) (c : S) :
    E (dag (center i c)) (center i (cj c)) :=
  all fun _ => by simp only [dag, center, cj, MatOp.dag_smul, MatOp.dag_one]

theorem dagCon (i : Idx) (g : G) : E (dag (con i g)) (con i g.bar) :=
  all fun _ => by simp only [dag, con, center, MatOp.dag_smul, G.conj_val, MatOp.dag_one]

theorem center_mul (c : S) (x : M i j) (u : UIdx) :
    mul (center j c) x u = c u • x u := by rw [mul, center, MatOp.smul_mul, MatOp.one_mul]

-- Matrices

theorem msub (x y : M i j) : E (fun u => x u - y u) (add x (neg y)) :=
  all fun _ => sub_eq_add_neg ..

def pow (x : M i i) (n : ℕ) : M i i := fun u => (x u) ^ n

theorem pow0 (x : M i i) : E (pow x 0) one := all fun _ => MatOp.pow_zero _
theorem pow1 (x : M i i) : E (pow x 1) x := all fun _ => MatOp.pow_one _
theorem powS (x : M i i) (n) : E (pow x (n + 1)) (mul x (pow x n)) :=
  all fun _ => MatOp.pow_succ ..

-- Vectors

abbrev pt : Idx := fun _ => Unit

def vec (x : V i) : M pt i := fun u => ⟨fun k _ => x u k⟩

theorem vzero : E (vec (i := i) (fun _ => 0)) zero := refl _

theorem vadd (x y : V i) :
    E (vec (fun u => x u + y u)) (add (vec x) (vec y)) := refl _

theorem vneg (x : V i) :
    E (vec (fun u => -x u)) (neg (vec x)) := refl _

theorem vsub (x y : V i) :
    E (vec (fun u => x u - y u)) (add (vec x) (neg (vec y))) := msub (vec x) (vec y)

theorem vap (t : M i j) (x : V i) :
    E (vec (fun u => t u (x u))) (mul t (vec x)) :=
  all fun _ => MatOp.ext_col fun _ => by rw [mul, MatOp.mul_col]; rfl

def trivialDom : Dom pt := fun _ => True

private theorem vec_ap (x : V i) (u : UIdx) (z : Arr Unit) :
    vec x u z = z () • x u := by
  have hz : z () • unit () = z := by
    funext k; cases k
    simp only [Pi.smul_apply, unit_apply, ite_eq_left, smul_eq_mul, mul_one]
  calc
    _ = vec x u (z () • unit ()) := by rw [hz]
    _ = _ := by rw [map_smul, MatOp.ap_unit]; rfl

theorem typedVec (x : V i) (d : Dom i) (td : TestDom d) (h : d (@x)) :
    Typed (vec x) trivialDom d where
  left := .all
  right := td
  ap {z} _ := td.congr (td.smul (z ()) h) (.of_forall (by intro; exact (vec_ap ..).symm))
  adj _ := trivial
  law _ _ := .of_forall (MatOp.pair_finSupp (Set.toFinite _) _ _)

-- Scalar expressions. Index by true for reals, false for complex numbers.

def F : Bool → Type
  | true => ℝ
  | false => ℂ

local instance field : ∀ r, Field (F r)
  | true => inferInstanceAs (Field ℝ)
  | false => inferInstanceAs (Field ℂ)

def embed : (r : Bool) → F r →+* ℂ
  | true => Complex.ofRealHom
  | false => RingHom.id ℂ

def emb (r : Bool) (x : UIdx → F r) : S := fun u => embed r (x u)

def sc (i : Idx) (r : Bool) (x : UIdx → F r) := center i (emb r x)

theorem msC (x : S) (t : M i j) :
    E (fun u => x u • t u) (mul (sc j false x) t) :=
  all fun u => (center_mul x t u).symm

theorem msR (x : UIdx → ℝ) (t : M i j) :
    E (fun u => x u • t u) (mul (sc j true x) t) :=
  all fun u => by
    erw [sc, center_mul]
    exact MatOp.ext fun _ _ => Complex.real_smul ..

theorem vsC (x : S) (v : V i) :
    E (vec (fun u => x u • v u)) (mul (sc i false x) (vec v)) :=
  msC x (vec v)

theorem vsR (x : UIdx → ℝ) (v : V i) :
    E (vec (fun u => x u • v u)) (mul (sc i true x) (vec v)) :=
  msR x (vec v)

section
variable (k : Idx) (r : Bool) (x y : UIdx → F r)

theorem szero : E (sc k r (fun _ => 0)) zero :=
  all fun _ => by simp only [sc, center, emb, map_zero, zero_smul, zero]

theorem sone : E (sc k r (fun _ => 1)) one :=
  all fun _ => by simp only [sc, center, emb, map_one, one_smul, one]

theorem sadd :
    E (sc k r (fun u => x u + y u)) (add (sc k r x) (sc k r y)) :=
  all fun _ => by simp only [sc, add, center, emb, map_add, add_smul]

theorem sneg :
    E (sc k r (fun u => -x u)) (neg (sc k r x)) :=
  all fun _ => by simp only [sc, neg, center, emb, map_neg, neg_smul]

theorem ssub :
    E (sc k r (fun u => x u - y u)) (add (sc k r x) (neg (sc k r y))) :=
  all fun _ => by
    simp only [sc, add, neg, center, emb, map_add, map_neg, add_smul, neg_smul, sub_eq_add_neg]

theorem sprod :
    E (sc k r (fun u => x u * y u)) (mul (sc k r x) (sc k r y)) :=
  all fun _ => by simp only [sc, center_mul]; simp only [center, emb, map_mul, smul_smul]

theorem spow (n : ℕ) : E (sc k r (fun u => (x u) ^ n)) (pow (sc k r x) n) :=
  all fun u => by
    simp only [sc, center, emb, map_pow, pow]
    induction n with
    | zero => rw [pow_zero, one_smul, MatOp.pow_zero]
    | succ n ih =>
      rw [pow_succ', MatOp.pow_succ, MatOp.smul_mul, MatOp.one_mul, ← ih, smul_smul]

theorem snat (n : ℕ) :
    E (sc k r (fun _ => (n : F r))) (con k ⟨n, 0, 0⟩) :=
  all fun _ => by
    have : (G.mk n 0 0).val = n := by
      apply Complex.ext <;> simp [G.val, G.D]
    simp only [sc, center, con, emb, map_natCast, this]

private theorem valRecip (n : ℕ) : (G.mk 1 0 n).val = ((n.succ : ℕ) : ℂ)⁻¹ := by
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv]
  apply Complex.ext
  · rw [Complex.ofReal_re]; simp [G.val, G.D]
  · rw [Complex.ofReal_im]; simp [G.val]

theorem srecip (n : ℕ) :
    E (sc k r (fun _ => (n.succ : F r)⁻¹)) (con k ⟨1, 0, n⟩) :=
  all fun _ => by simp only [sc, con, center, emb, map_inv₀, map_natCast, valRecip]

theorem sdiv (n : ℕ) :
    E (sc k r (fun u => x u / n.succ)) (mul (sc k r x) (con k ⟨1, 0, n⟩)) :=
  all fun _ => by
    simp only [sc, center_mul]
    simp only [con, center, emb, smul_smul, map_div₀, map_natCast, valRecip]
    rw [div_eq_mul_inv]

end

private theorem scC (k : Idx) (x : S) (u) : sc k false x u = x u • 1 := rfl
private theorem scR (k : Idx) (x : UIdx → ℝ) (u) :
    sc k true x u = (x u : ℂ) • 1 := rfl

theorem sI (k : Idx) : E (sc k false (fun _ => Complex.I)) (con k ⟨0, 1, 0⟩) :=
  all fun _ => by
    have hv : (G.mk 0 1 0).val = Complex.I := by simp [G.val, G.D]; rfl
    rw [scC, con, center, hv]

theorem sreal (k : Idx) (x : UIdx → ℝ) :
    E (sc k false (fun u => (x u : ℂ))) (sc k true x) := refl _

theorem srealMul (k : Idx) (x : UIdx → ℝ) (y : S) :
    E (sc k false (fun u => x u • y u)) (mul (sc k true x) (sc k false y)) :=
  all fun _ => by
    rw [scC, mul, scR, scC, MatOp.smul_mul, MatOp.one_mul, smul_smul, Complex.real_smul]

theorem scj (k : Idx) (x : S) :
    E (sc k false (fun u => (conj (x u) : ℂ))) (dag (sc k false x)) :=
  all fun _ => by rw [scC, dag, scC, MatOp.dag_smul, MatOp.dag_one]

theorem dagReal (k : Idx) (x : UIdx → ℝ) :
    E (dag (sc k true x)) (sc k true x) :=
  all fun _ => by rw [dag, scR, MatOp.dag_smul, MatOp.dag_one, Complex.conj_ofReal]

theorem sre (k : Idx) (x : S) :
    E (sc k true (fun u => (x u).re))
      (mul (con k ⟨1, 0, 1⟩) (add (sc k false x) (dag (sc k false x)))) :=
  all fun u => by
    rw [scR, con, center_mul, add, dag, scC, MatOp.dag_smul, MatOp.dag_one, ← add_smul,
      smul_smul]
    suffices ((x u).re : ℂ) = (G.mk 1 0 1).val * (x u + conj (x u)) by rw [this]
    apply Complex.ext <;> simp [G.val, G.D]
    ring

theorem sim (k : Idx) (x : S) :
    E (sc k true (fun u => (x u).im))
      (mul (con k ⟨0, -1, 1⟩) (add (sc k false x) (neg (dag (sc k false x))))) :=
  all fun u => by
    rw [scR, con, center_mul, add, neg, dag, scC, MatOp.dag_smul, MatOp.dag_one, ← neg_smul,
      ← add_smul, smul_smul]
    suffices ((x u).im : ℂ) = (G.mk 0 (-1) 1).val * (x u + -conj (x u)) by rw [this]
    apply Complex.ext <;> simp [G.val, G.D]
    ring

private theorem sc_get (r) (x : UIdx → F r) (u) :
    (sc pt r x u).get () () = embed r (x u) := by
  rw [sc, center, MatOp.smul_get, MatOp.one_get, unit_apply, ite_eq_left rfl, smul_eq_mul,
    mul_one, emb]

theorem spair (x y : V i) :
    E (sc pt false (fun u => pair (x u) (y u))) (mul (dag (vec x)) (vec y)) :=
  all fun _ => by
    apply MatOp.ext
    rintro ⟨⟩ ⟨⟩
    erw [sc_get, mul, dag, MatOp.mul_get, MatOp.dag_ap]
    rfl

-- Reducing goals and hypotheses to polynomial = zero

theorem vectorEq (x y : V i) :
    Ev (fun [u : UIdx] => x u = y u) ↔ E (vec x) (vec y) := by
  constructor
  · exact fun h => h.mono (by intro u e; unfold vec; rw [e])
  · exact fun h => Ev.mono h (fun e => congrArg (fun m => m.col ()) e)

theorem scalarEq (r) (x y : UIdx → F r) :
    Ev (fun [u : UIdx] => x u = y u) ↔ E (sc pt r x) (sc pt r y) := by
  constructor
  · exact fun h => h.mono (by intro u e; unfold sc center emb; rw [e])
  · exact fun h => Ev.mono h (by
      intro u e
      apply (embed r).injective
      rw [← sc_get r x, ← sc_get r y, e])

theorem toZero (x y : M i j) (h : E x y) : E zero (add x (neg y)) :=
  Ev.mono h (by intro u e; rw [add, neg, zero, e, add_neg_cancel])

theorem ofZero (x y : M i j) (h : E (add x (neg y)) zero) : E x y :=
  Ev.mono h (fun e => sub_eq_zero.mp ((sub_eq_add_neg ..).trans e))

/-! ### Ordinary matrices; finite-dimensional option -/

open scoped Matrix

def forget {a b : Type} (x : Matrix b a ℂ) : MatOp a b := ⟨x⟩

section
variable {a b c : Type}

private theorem forget_ap [Fintype a] (x : Matrix b a ℂ) (v : a → ℂ) :
    forget x v = x *ᵥ v :=
  funext fun l => (forget x).produces l v _ (hasSum_fintype _)

private theorem forget_mul [Fintype b] (x : Matrix c b ℂ) (y : Matrix b a ℂ) :
    forget (x * y) = forget x ⊚ forget y :=
  MatOp.ext fun _ _ => by rw [MatOp.mul_get, forget_ap]; rfl

private theorem forget_one [DecidableEq a] :
    forget (1 : Matrix a a ℂ) = 1 := by
  apply MatOp.ext
  intro l k
  rw [MatOp.one_get, unit_apply]
  change (1 : Matrix a a ℂ) l k = _
  rw [Matrix.one_apply]

private theorem forget_pow [Fintype a] [DecidableEq a] (x : Matrix a a ℂ) (n : ℕ) :
    forget (x ^ n) = forget x ^ n := by
  induction n with
  | zero => rw [pow_zero, forget_one, MatOp.pow_zero]
  | succ n ih => rw [pow_succ', forget_mul, ih, MatOp.pow_succ]

end

abbrev Ordinary (i j : Idx) := (u : UIdx) → Matrix (j u) (i u) ℂ

def mx (x : Ordinary i j) : M i j := fun u => forget (x u)

theorem mxEq (x y : Ordinary i j) :
    Ev (fun [u : UIdx] => x u = y u) ↔ E (mx x) (mx y) := by
  constructor
  · exact fun h => h.mono (fun e => congrArg forget e)
  · exact fun h => Ev.mono h (fun e => congrArg MatOp.get e)

theorem mxOne [∀ u, DecidableEq (i u)] :
    E (mx (i := i) (j := i) (fun _ => 1)) one := all fun _ => forget_one

theorem mxMul {k : Idx} [∀ u, Fintype (j u)] (x : Ordinary j k) (y : Ordinary i j) :
    E (mx (fun u => x u * y u)) (mul (mx x) (mx y)) :=
  all fun _ => forget_mul ..

theorem mxPow [∀ u, Fintype (i u)] [∀ u, DecidableEq (i u)] (x : Ordinary i i) (n : ℕ) :
    E (mx (fun u => x u ^ n)) (pow (mx x) n) := all fun _ => forget_pow ..

theorem mxAp [∀ u, Fintype (i u)] (x : Ordinary i j) (v : V i) :
    E (vec (fun u => x u *ᵥ v u)) (mul (mx x) (vec v)) := by
  apply trans _ _ _ _ (vap (mx x) v)
  apply all
  intro u
  rw [vec, vec, mx, forget_ap]

-- To get the instance arguments back by unification, from the user expression.

abbrev instOne (a : Type) [DecidableEq a] : OfNat (Matrix a a ℂ) 1 := inferInstance

abbrev instMul (a b c : Type) [Fintype b] :
    HMul (Matrix c b ℂ) (Matrix b a ℂ) (Matrix c a ℂ) := inferInstance

abbrev instPow (a : Type) [Fintype a] [DecidableEq a] :
    HPow (Matrix a a ℂ) ℕ (Matrix a a ℂ) := inferInstance

def fdom (i : Idx) : Dom i := finDom

theorem testFdom : TestDom (fdom i) := .finDom

theorem finite [∀ u, Finite (i u)] [∀ u, Finite (j u)] (x : M i j) :
    Typed x (fdom i) (fdom j) :=
  Ready.of_fin (.of_forall (fun _ => Set.toFinite _)) (.of_forall (fun _ => Set.toFinite _))

end
end P

meta section
open Meta

def point := mkConst ``P.pt

namespace Value

/-- Normalization of a nonzero Gaussian constant. -/
def constant (i : Expr) (c : Gauss) : Value :=
  orient (nf c) (nf c.bar) (app ``P.dagCon #[i, c.expr])
where
  nf a : NF := ⟨app ``P.con #[i, a.expr], .only ⟨a, .nil, .unit i⟩,
    app ``P.baseCon #[i, a.expr]⟩

/-- Normalization of a scalar atom. -/
def scalar (key : Nat) (i : Expr) (r : Bool) (x : Expr) : Value :=
  let c := app ``P.emb #[toExpr r, x]
  let p := nf (2 * key) c
  if r then orient p p (app ``P.dagReal #[i, x])
  else orient p (nf (2 * key + 1) (app ``P.cj #[c])) (app ``P.dagCenter #[i, c])
where
  nf k c : NF := ⟨app ``P.center #[i, c], .only ⟨1, .cons ⟨k, c⟩ .nil, .unit i⟩,
    app ``P.baseCenter #[i, c]⟩

def power (x : Value) (n : Nat) : MetaM Value := do
  let i := x.shape.src
  let args := #[i, x.input]
  let input k := app ``P.pow (args.push (mkRawNatLit k))
  if n == 0 then return (one i).via (input 0) (app ``P.pow0 args)
  let mut p := x.via (input 1) (app ``P.pow1 args)
  for k in [1:n] do
    let proof := app ``P.powS (args.push (mkRawNatLit k))
    p := (← x.mul p).via (input (k + 1)) proof
  return p

end Value

/-! ## Atom tables and Ready hints -/

inductive Kind where
  | mat (s : Shape)
  | mx (s : Shape)
  | vec (i : Expr)
  | scalar (i : Expr) (real pairs : Bool)
  deriving Inhabited, BEq, Hashable

def Kind.shape : Kind → Shape
  | .mat s | .mx s => s
  | .vec i => ⟨point, i⟩
  | .scalar i .. => .sq i

/-- Embed a raw term (`UIdx → ...`) into the matrix calculation. -/
def Kind.embed (k : Kind) (raw : Expr) : Expr :=
  match k with
  | .mat _ => raw
  | .mx s => s.use ``P.mx #[raw]
  | .vec i => app ``P.vec #[i, raw]
  | .scalar i r _ => app ``P.sc #[i, toExpr r, raw]

structure Letter where
  kind : Kind    -- matrix or vector
  raw : Expr
  typings : Array Typing := #[]
  deriving Inhabited

structure Domain where
  idx : Expr
  pred : Expr
  proof : Expr -- `TestDom`

structure Tables where
  finiteAt? : Option Expr := none
  domains : Array Domain := #[]
  letters : Array Letter := #[]
  scalars : Array (Bool × Expr) := #[]
  cache : Std.HashMap (Kind × Expr) Value := {}
  deriving Inhabited

abbrev M := StateRefT Tables MetaM

def domain (idx pred proof : Expr) : M Expr := do
  let ds := (← get).domains
  if ds.any (fun d => d.idx == idx && d.pred == pred) then return pred
  for d in ds do
    if (← isDefEq d.idx idx) && (← isDefEq d.pred pred) then return d.pred
  modify fun s => { s with domains := ds.push { idx, pred, proof } }
  return pred

def fam (u e : Expr) := mkLambda `u .default (mkConst ``UIdx) (e.abstract #[u])

def finiteTyping (u : Expr) (s : Shape) (x : Expr) : M Typing := do
  let (d, a) ← side s.src
  let (e, b) ← side s.tgt
  return ⟨d, e, s.use ``P.finite #[a, b, x]⟩
where
  side (i : Expr) : M (Expr × Expr) := do
    let d ← domain i (app ``P.fdom #[i]) (app ``P.testFdom #[i])
    let pf ← synthInstance (mkApp (mkConst ``Finite [1]) (mkApp i u).headBeta)
    let pf ← instantiateMVars pf
    if pf.hasExprMVar then throwError "matcalc: incomplete Finite instance"
    return (d, fam u pf)

/-- Intern a matrix/vector atom (during initialization, possibly adding a typing). -/
def letter (k : Kind) (raw : Expr) (hint : Option Typing := none) :
    M (Nat × Letter) := do
  let xs := (← get).letters
  let mut found := xs.findIdx? fun l => l.kind == k && l.raw == raw
  if found.isNone then
    found ← withTransparency .implicit <| xs.findIdxM? fun l => do
      match k, l.kind with
      | .mat a, .mat b | .mx a, .mx b =>
        return (← isDefEq a.src b.src) && (← isDefEq a.tgt b.tgt) &&
          (← isDefEq raw l.raw)
      | .vec i, .vec j => return (← isDefEq i j) && (← isDefEq raw l.raw)
      | _, _ => return false
  if let some n := found then
    let l := xs[n]!
    if let some t := hint then
      unless l.typings.any (fun s => s.src == t.src && s.tgt == t.tgt) do
        let l := { l with typings := l.typings.push t }
        modify fun s => { s with letters := xs.set! n l }
        return (n, l)
    return (n, l)
  let hint ← match (← get).finiteAt? with
    | none => pure hint
    | some u => some <$> finiteTyping u k.shape (k.embed raw)
  let l := { kind := k, raw, typings := hint.toArray }
  modify fun s => { s with letters := xs.push l }
  return (xs.size, l)

def atomic (k : Kind) (raw : Expr) : M Value := do
  if let .scalar i r _ := k then
    let xs := (← get).scalars
    let mut found := xs.idxOf? (r, raw)
    if found.isNone then
      found ← withTransparency .implicit <| xs.findIdxM? fun (real, x) =>
        if real == r then isDefEq raw x else pure false
    if let some n := found then return .scalar n i r xs[n]!.2
    modify fun s => { s with scalars := xs.push (r, raw) }
    return .scalar xs.size i r raw
  let (n, l) ← letter k raw
  return .letter n l.kind.shape (l.kind.embed l.raw) l.typings

def member (hint ty : Expr) : M Unit := do
  let .app pred x := ty |
    throwError "matcalc: expected Ready, TestDom or domain membership (got {ty})"
  let ds := (← get).domains
  let pty ← inferType pred
  let mut found := ds.find? (·.pred == pred)
  if found.isNone then
    found ← ds.findM? fun d => do
      return (← isDefEq pty (← inferType d.pred)) && (← isDefEq pred d.pred)
  let some d := found |
    throwError "matcalc: no test domain for ({ty}). Pass TestDom or Ready hint?"
  let proof := app ``P.typedVec #[d.idx, x, d.pred, d.proof, hint]
  discard <| letter (.vec d.idx) x (some ⟨mkConst ``P.trivialDom, d.pred, proof⟩)

-- Collect Ready and TestDom hints first; then vector membership hints.

def hints (hs : Array Expr) : M Unit := do
  let mut members := #[]
  for h in hs do
    let ty ← instantiateMVars (← inferType h)
    let ty' ← withReducible <| whnf ty
    match_expr ty' with
    | Ready i j d e t =>
      let args := #[i, j, d, e, t, h]
      let src ← domain i d (app ``Ready.left args)
      let tgt ← domain j e (app ``Ready.right args)
      discard <| letter (.mat ⟨i, j⟩) t (some ⟨src, tgt, h⟩)
    | TestDom i d => discard <| domain i d h
    | _ => members := members.push (h, ty.consumeMData)
  for (h, ty) in members do member h ty

def Tables.legend (s : Tables) : MessageData :=
  let header := m!"`?` after a product means no coherent Ready derivation found. \
    Check hints for atoms (numbers of typings in brackets):"
  let xs := s.letters.toList.zipIdx.map fun (l, n) =>
    m!"  x{n} [{l.typings.size}]: {l.raw}"
  let cs := s.scalars.toList.zipIdx.map fun ((_, c), n) => m!"  c{n}: {c}"
  .joinSep ([header] ++ xs ++ cs) m!"\n"

/-! ## Parser

Walk the expression syntactically (under a fresh UIdx `u`). We lift
expressions back to `UIdx → ...` with `fam` before embedding.
As usual we assume operations are the intended instances.
-/

def scalar? (t : Expr) : MetaM (Option Bool) := do
  let t ← withReducible (whnf t)
  if t.isConstOf ``Real then return some true
  if t.isConstOf ``Complex then return some false
  return none

def matrix? (t : Expr) : MetaM (Option (Expr × Expr)) := do
  let t ← withReducible (whnf t)
  let_expr Matrix j i a := t | return none
  if (← scalar? a) == some false then return some (j, i)
  return none

def classify (u t : Expr) : MetaM Kind := do
  unless ← isDefEq (← inferType t) (mkSort .one) do
    throwError "matcalc: expected an equality in Type"
  let t ← withReducible (whnf t)
  if let some r ← scalar? t then return .scalar point r true
  if t.isAppOfArity ``MatOp 2 then
    return .mat ⟨fam u t.appFn!.appArg!, fam u t.appArg!⟩
  if let some (j, i) ← matrix? t then return .mx ⟨fam u i, fam u j⟩
  if let .forallE _ i c _ := t then
    if !c.hasLooseBVars && (← scalar? c) == some false &&
        (← isDefEq (← inferType i) (mkSort .one)) then
      return .vec (fam u i)
  throwError "matcalc: unsupported type{indentExpr t}"

-- Skip metadata wrappers and head β-redexes. Not zeta.

def strip (e : Expr) := e.consumeMData.headBeta.consumeMData

def numeral? (e : Expr) : Option Nat :=
  let e := strip e
  if e.isAppOfArity ``OfNat.ofNat 3 then (strip e.appFn!.appArg!).rawNatLit?
  else e.rawNatLit?

def denom? (e : Expr) : Option Nat := (numeral? e).filter (· ≥ 2)

/-- Processing one node. The recursively computed value needs only agree
definitionally with the embedded input; `parse` then resets its input expression. -/
structure Layer where
  u : Expr
  k : Kind
  e : Expr
  raw : Expr       -- lifted over u
  parse : Kind → Expr → M Value

namespace Layer

variable (p : Layer)

def up (x : Expr) := fam p.u x
def down (x : Expr) := strip (mkApp x p.u)
def input := p.k.embed p.raw

-- Before changing the input of a normalization, check that our parser has
-- interpreted the operations (including typeclass instances) correctly.

def checkInput (x : Expr) : M Unit := do
  unless ← isDefEq x p.input do
    throwError "matcalc: definitional mismatch while interpreting{indentExpr p.e}"

def via (x : Value) (h : Expr) : M Value := do
  -- h : E a x.input for a certain a (by construction)
  p.checkInput (← inferType h).appFn!.appArg!
  return x.via p.input h

def atom : M Value := atomic p.k p.raw

-- Recover Fintype and/or DecidableEq for Matrix operations from the instance.

def insts (lemmaName : Name) (is : Array Expr) (inst : Expr) : M (Array Expr) := do
  let f := app lemmaName (is.map p.down)
  let (xs, _, ty) ← forallMetaTelescope (← inferType f)
  let err := m!"matcalc: could not match Matrix instance (`{lemmaName}`)"
  unless (← isDefEq ty (← inferType inst)) && (← isDefEq (mkAppN f xs) inst) do
    throwError err
  xs.mapM fun x => do
    let v ← instantiateMVars x
    if v.hasExprMVar then throwError err
    return p.up v

def zero : M Value :=
  let z := Value.zero p.k.shape
  match p.k with
  | .mat _ | .mx _ => pure z
  | .vec i => p.via z (app ``P.vzero #[i])
  | .scalar i r _ => p.via z (app ``P.szero #[i, toExpr r])

def one (t inst : Expr) : M Value := do
  match p.k with
  | .mat s =>
    unless ← isDefEq s.src s.tgt do return ← p.atom
    return .one s.src
  | .mx s =>
    unless (← matrix? t).isSome do return ← p.atom
    let d ← p.insts ``P.instOne #[s.src] inst
    return ← p.via (.one s.src) (app ``P.mxOne (#[s.src] ++ d))
  | .vec _ => p.atom
  | .scalar i r _ => return ← p.via (.one i) (app ``P.sone #[i, toExpr r])

def number (t inst : Expr) : M Value := do
  match numeral? p.e with
  | some 0 => p.zero
  | some 1 => p.one t inst
  | some n =>
    if let .scalar i r _ := p.k then
      return ← p.via (.constant i ⟨n, 0⟩) (app ``P.snat #[i, toExpr r, mkRawNatLit n])
    p.atom
  | none => p.atom

def neg (x : Expr) : M Value := do
  let v := (← p.parse p.k x).neg
  match p.k with
  | .mat _ | .mx _ => return v
  | .vec i => p.via v (app ``P.vneg #[i, p.up x])
  | .scalar i r _ => p.via v (app ``P.sneg #[i, toExpr r, p.up x])

def add (sub : Bool) (a b c x y : Expr) : M Value := do
  unless (← isDefEq a c) && (← isDefEq b c) do return ← p.atom
  let x' ← p.parse p.k x
  let y' ← p.parse p.k y
  let z ← x'.add (if sub then y'.neg else y')
  match p.k with
  | .mat s | .mx s =>
    if sub then p.via z (s.use ``P.msub #[x'.input, y'.input]) else return z
  | .vec i =>
    p.via z (app (if sub then ``P.vsub else ``P.vadd) #[i, p.up x, p.up y])
  | .scalar i r _ =>
    p.via z (app (if sub then ``P.ssub else ``P.sadd) #[i, toExpr r, p.up x, p.up y])

def smul (a b c x y : Expr) : M Value := do
  let some r ← scalar? a | p.atom
  unless ← isDefEq b c do return ← p.atom
  let y' ← p.parse p.k y
  let tgt := p.k.shape.tgt
  match p.k with
  | .mat s | .mx s =>
    let z ← (← p.parse (.scalar tgt r false) x).mul y'
    return ← p.via z (s.use (if r then ``P.msR else ``P.msC) #[p.up x, y'.input])
  | .vec i =>
    let z ← (← p.parse (.scalar i r false) x).mul y'
    return ← p.via z (app (if r then ``P.vsR else ``P.vsC) #[i, p.up x, p.up y])
  | .scalar i r' pairs =>
    if r' && !r then return ← p.atom
    let z ← (← p.parse (.scalar i r pairs) x).mul y'
    if r == r' then
      return ← p.via z (app ``P.sprod #[i, toExpr r, p.up x, p.up y])
    return ← p.via z (app ``P.srealMul #[i, p.up x, p.up y])

def pow (a b c inst x y : Expr) : M Value := do
  let some n := numeral? y | p.atom
  unless n ≤ 16 && (← isDefEq b (mkConst ``Nat)) && (← isDefEq a c) do return ← p.atom
  match p.k with
  | .vec _ => p.atom
  | .mat s =>
    unless ← isDefEq s.src s.tgt do return ← p.atom
    (← p.parse p.k x).power n
  | .mx s =>
    unless (← matrix? a).isSome do return ← p.atom
    let d ← p.insts ``P.instPow #[s.src] inst
    let args := #[s.src] ++ d ++ #[p.up x, mkRawNatLit n]
    return ← p.via (← (← p.parse p.k x).power n) (app ``P.mxPow args)
  | .scalar i r _ =>
    return ← p.via (← (← p.parse p.k x).power n)
      (app ``P.spow #[i, toExpr r, p.up x, mkRawNatLit n])

def matrix (s : Shape) : M Value := do
  match_expr p.e with
  | MatOp.mul _ j _ x y =>
    let x' ← p.parse (.mat ⟨p.up j, s.tgt⟩) x
    let y' ← p.parse (.mat ⟨s.src, p.up j⟩) y
    x'.mul y'
  | MatOp.dag _ _ x =>
    return (← p.parse (.mat s.rev) x).dag
  | _ => p.atom

def ordinary (s : Shape) : M Value := do
  match_expr p.e with
  | HMul.hMul a _ _ inst x y =>
    let some (_, j) ← matrix? a | p.atom
    unless ← isDefEq (← inferType j) (mkSort .one) do return ← p.atom
    let j := p.up j
    let shapeArgs := #[s.src, j, s.tgt]
    let d ← p.insts ``P.instMul shapeArgs inst
    let x' ← p.parse (.mx ⟨j, s.tgt⟩) x
    let y' ← p.parse (.mx ⟨s.src, j⟩) y
    return ← p.via (← x'.mul y') (app ``P.mxMul (shapeArgs ++ d ++ #[p.up x, p.up y]))
  | Matrix.conjTranspose _ _ _ _ x =>
    return (← p.parse (.mx s.rev) x).dag
  | _ => p.atom

def vector (j : Expr) : M Value := do
  match_expr p.e with
  | DFunLike.coe _ arg _ _ f x =>
    let_expr MatOp.run i j' t := strip f | p.atom
    unless (← isDefEq arg (app ``Arr #[i])) && (← isDefEq j' (p.down j)) do
      return ← p.atom
    let i := p.up i
    let t' ← p.parse (.mat ⟨i, j⟩) t
    let x' ← p.parse (.vec i) x
    return ← p.via (← t'.mul x') (app ``P.vap #[i, j, p.up t, p.up x])
  | Matrix.mulVec _ i _ _ d t x =>
    unless ← isDefEq (← inferType i) (mkSort .one) do return ← p.atom
    let i := p.up i
    let t' ← p.parse (.mx ⟨i, j⟩) t
    let x' ← p.parse (.vec i) x
    return ← p.via (← t'.mul x') (app ``P.mxAp #[i, j, p.up d, p.up t, p.up x])
  | _ => p.atom

def real (i : Expr) (pairs : Bool) : M Value := do
  match_expr p.e with
  | Complex.re x =>
    let v ← p.parse (.scalar i false pairs) x
    let z ← (Value.constant i ⟨1 / 2, 0⟩).mul (← v.add v.dag)
    return ← p.via z (app ``P.sre #[i, p.up x])
  | Complex.im x =>
    let v ← p.parse (.scalar i false pairs) x
    let z ← (Value.constant i ⟨0, -1 / 2⟩).mul (← v.add v.dag.neg)
    return ← p.via z (app ``P.sim #[i, p.up x])
  | _ => p.atom

def complex (i : Expr) (pairs : Bool) : M Value := do
  match_expr p.e with
  | Complex.I => return ← p.via (.constant i .i) (app ``P.sI #[i])
  | Complex.ofReal x =>
    return ← p.via (← p.parse (.scalar i true pairs) x) (app ``P.sreal #[i, p.up x])
  | DFunLike.coe _ arg _ _ f x =>
    unless (strip f).isAppOfArity ``starRingEnd 3 do return ← p.atom
    unless ← isDefEq arg (mkConst ``Complex) do return ← p.atom
    return ← p.via (← p.parse p.k x).dag (app ``P.scj #[i, p.up x])
  | Star.star _ _ x =>
    return ← p.via (← p.parse p.k x).dag (app ``P.scj #[i, p.up x])
  | Micro.pair j x y =>
    unless pairs do return ← p.atom
    let j := p.up j
    let z ← (← p.parse (.vec j) x).dag.mul (← p.parse (.vec j) y)
    return ← p.via z (app ``P.spair #[j, p.up x, p.up y])
  | _ => p.atom

def scalar (i : Expr) (r pairs : Bool) : M Value := do
  match_expr p.e with
  | HMul.hMul a b c _ x y =>
    unless (← isDefEq a c) && (← isDefEq b c) do return ← p.atom
    let z ← (← p.parse p.k x).mul (← p.parse p.k y)
    return ← p.via z (app ``P.sprod #[i, toExpr r, p.up x, p.up y])
  | Inv.inv _ _ x =>
    let some n := denom? x | p.atom
    return ← p.via (.constant i ⟨1 / n, 0⟩) (app ``P.srecip #[i, toExpr r, mkRawNatLit (n - 1)])
  | HDiv.hDiv a b c _ x y =>
    let some n := denom? y | p.atom
    unless (← isDefEq a c) && (← isDefEq b c) do return ← p.atom
    let z ← (← p.parse p.k x).mul (.constant i ⟨1 / n, 0⟩)
    return ← p.via z (app ``P.sdiv #[i, toExpr r, p.up x, mkRawNatLit (n - 1)])
  | _ => if r then p.real i pairs else p.complex i pairs

def main : M Value := do
  match_expr p.e with
  | OfNat.ofNat t _ inst => p.number t inst
  | HAdd.hAdd a b c _ x y => p.add false a b c x y
  | HSub.hSub a b c _ x y => p.add true a b c x y
  | Neg.neg _ _ x => p.neg x
  | HSMul.hSMul a b c _ x y => p.smul a b c x y
  | HPow.hPow a b c d x y => p.pow a b c d x y
  | _ => match p.k with
    | .mat s => p.matrix s
    | .mx s => p.ordinary s
    | .vec i => p.vector i
    | .scalar i r pairs => p.scalar i r pairs

end Layer

partial def parseAux (u : Expr) (depth : Nat) (k : Kind) (e : Expr) : M Value := do
  let e := strip e
  let key := (k, e)
  if let some v := (← get).cache[key]? then return v
  Core.checkSystem "matcalc"
  if depth == 0 then throwError "matcalc: expression too deep"
  let raw := fam u e
  let p : Layer := { u, k, e, raw, parse := parseAux u (depth - 1) }
  let v ← p.main
  p.checkInput v.input
  let v := v.changeInput (k.embed raw)
  modify fun s => { s with cache := s.cache.insert key v }
  return v

/-! ## Solving the equation -/

structure Equation where
  shape : Shape
  lhs : Expr
  rhs : Expr
  toEq : Expr → Expr   -- lift proof to E
  fromEq : Expr → Expr
  residual : NF -- normalization of lhs-rhs

def forward (iff : Option Expr) (proof : Expr) : Expr :=
  match iff with
  | none => proof
  | some h => mkApp (.proj ``Iff 0 h) proof

def backward (iff : Option Expr) (proof : Expr) : Expr :=
  match iff with
  | none => proof
  | some h => mkApp (.proj ``Iff 1 h) proof

def bridge? (k : Kind) (x y : Expr) : Option Expr :=
  match k with
  | .mat _ => none
  | .mx s => some (s.use ``P.mxEq #[x, y])
  | .vec i => some (app ``P.vectorEq #[i, x, y])
  | .scalar _ r _ => some (app ``P.scalarEq #[toExpr r, x, y])

def equation (u p : Expr) : M Equation := do
  let p' ← withReducible (whnf p)
  let (e, const?) :=
    if p'.isAppOfArity ``Ev 1 then (mkApp p'.appArg! u, none)
    else (p', some (app ``ev_const #[p]))
  let e ← withReducible (whnf e)
  let_expr Eq t x y := e | throwError "matcalc: expected (eventual) equation, got{indentExpr p}"
  let k ← classify u t
  let nx := (← parseAux u 128 k x).pos
  let ny := (← parseAux u 128 k y).pos
  let br := bridge? k (fam u x) (fam u y)
  return {
    shape := k.shape, lhs := nx.input, rhs := ny.input
    toEq := forward br ∘ backward const?
    fromEq := forward const? ∘ backward br
    residual := ← nx.add ny.neg
  }

def fact (u h : Expr) : M Fact := do
  let e ← equation u (← instantiateMVars (← inferType h))
  return e.residual.via e.shape.zero (e.shape.use ``P.toZero #[e.lhs, e.rhs, e.toEq h])

structure Config where
  /-- Maximum number of reductions. -/
  steps : Nat := 64
  /-- For finite dimensions, automatically get readiness via `Finite`. -/
  finite : Bool := false
  deriving Inhabited

def solveCore (u : Expr) (config : Config) (goal : Expr) (rules subs hs : Array Expr) :
    M Expr := do
  if config.finite && !hs.isEmpty then throwError "matcalc: Ready hints not allowed with +finite"
  hints hs
  let e ← equation u goal
  let mut x := e.residual
  for h in subs do
    let f ← fact u h
    unless (← isDefEq e.shape.src f.shape.src) && (← isDefEq e.shape.tgt f.shape.tgt) do
      throwError "matcalc: fact for subtraction has wrong dimensions"
    x ← addFact (negFact f) x
  let mut rs := #[]
  for i in [:rules.size] do
    let f ← fact u rules[i]!
    if !f.poly.isZero then
      let some lead ← leading? f.poly |
        throwError "matcalc: rule {i + 1} has no term with nonempty word"
      rs := rs.push { index := i + 1, fact := f, lead }
      trace[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Matcalc] "rule {i + 1} leading term: {lead}"
  let z ← reduceToZero rs x config.steps (← get).legend
  return e.fromEq (e.shape.use ``P.ofZero #[e.lhs, e.rhs, z.proof])

/-- Prove an equation. Inputs should be elaborated as in the tactic. -/
def solve (config : Config) (goal : Expr) (rules subs hs : Array Expr) : MetaM Expr := do
  let outer ← getMCtx
  withConfig (fun _ => {}) <| withNewMCtxDepth <|
    withLocalDeclD `u (mkConst ``UIdx) fun u => do
      let pf ← (solveCore u config goal rules subs hs).run' {
        finiteAt? := if config.finite then some u else none }
      let pf ← instantiateMVars pf
      if pf.hasExprMVar || !(← getPostponed).isEmpty then
        throwError "matcalc: unresolved metavariables or level constraints"
      if pf.hasLevelMVar && !(collectLevelMVars {} pf).result.all
          (fun id => (outer.findLevelDecl? id).isSome) then
        throwError "matcalc: unresolved level"
      return pf

open Elab Tactic

declare_config_elab elabConfig Config

/-- Prove a matrix identity by noncommutative polynomial algebra.
See module documentation for theory, syntax and limitations. -/
scoped syntax (name := tactic) &"matcalc" Lean.Parser.Tactic.optConfig (" [" term,* "]")?
  (ppSpace &"subtracting" " [" term,* "]")? (" using " "[" term,* "]")? : tactic

def checkedInput (e : Expr) : MetaM Expr := do
  let e ← instantiateMVars e
  if e.hasExprMVar then throwError "matcalc: input with metavariables:{indentExpr e}"
  return e

def elabBatch (xs : Option (Syntax.TSepArray `term ",")) : TacticM (Array Expr) :=
  match xs with
  | none => pure #[]
  | some xs => xs.getElems.mapM fun x => withRef x do
      checkedInput (← elabTerm x none)

@[tactic tactic]
def evalMatcalc : Tactic
  | `(tactic| matcalc $cfg $[[$rs,*]]? $[subtracting [$ss,*]]? $[using [$hs,*]]?) =>
    withMainContext do
      let config ← elabConfig cfg
      let goal ← getMainGoal
      let rules ← elabBatch rs
      let subs ← elabBatch ss
      let hints ← elabBatch hs
      let target ← checkedInput (← goal.getType)
      let proof ← solve config target rules subs hints
      goal.checkNotAssigned `matcalc
      unless ← goal.checkedAssign proof do throwError "matcalc: assignment failed"
      replaceMainGoal []
  | _ => throwUnsupportedSyntax

end
end Matcalc

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM
