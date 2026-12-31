module

public import OAI.MathematicalPhysics.NewtonianGravity.Close
public import OAI.MathematicalPhysics.NewtonianGravity.Two.F.GradeCert
public meta import OAI.MathematicalPhysics.NewtonianGravity.Est.Ring

/-!
# The `grade` tactic

`grade` does **graded rational arithmetic** in the hyperreals (`Ul ℝ`). Essentially,
it grades polynomials / rational functions of quantities whose grades are known. What
distinguishes it from plain arithmetic and from tropical arithmetic is the emphasis on
**approximate rewrites** and cancellation in a ring with error terms.

In the simplest setting the bounds are `x ≼ 1`, `x ≺ 1` and `x ≍ 1`, for some gauge.
With a scale `s` that's strict for the gauge, we can also work with `x ≼ s q`, `x ≺ s q`
and `x ≍ s q` for concrete rational exponents `q`.

## Example

```lean
open OAI.MathematicalPhysics.NewtonianGravity Gauge
variable [World] (s : Scale (Ul ℝ))

example (hs : s.Small) (x a b ρ : Ul ℝ)
    (hx : x ≼⟦s.gauge⟧ 1)
    (hr : ρ ≍⟦s.gauge⟧ s 2.39)
    (ha : a - x ≼⟦s.gauge⟧ ρ^2)
    (hb : b - a ≼⟦s.gauge⟧ s 5) :
    (a*b + 2*b^2 - 3*x^2) / ρ^2 ≼⟦s.gauge⟧ 1 := by
  grade hs [hx, hr, ha, hb]
```

Here `a` and `b` are eliminated by approximate rewrites, i.e., **exactly** substituted by
the indicated expressions plus new error atoms (with bounds). Then the rational expression
is normalized and the numerator graded using the remaining bounds.

## Usage

`grade [hints]` (possibly empty list) or `grade hs [hints]`, where

* `hs : s.Small` for work in gauge `s.gauge`, or `hs : s 1 ≺⟦g⟧ 1` to work in another gauge.
  Omitting `hs` just does arithmetic without scales.
* `hints` is a comma-separated list of proofs. You can also group hints into conjunctions,
  and prove conjunction goals.
* Goals and hints have type `x = y` or one of the gauge comparisons `≼`, `≺`, `≍`. Goals
  can also be `x ≠ y`. The `World` must be an instance in context.
* Expressions are parsed recursively, hints taking priority. If hints overlap on a target
  expression the **last** hint wins. Write acyclic hints.
  * `x = y`: rewrite `x` to `y`.
  * `x - y ≼ z` (or `≺` or `≍`): approximate rewrite of `x` as `y` plus error.
  * `x ≼ z` (or `≺` or `≍`), `x` not syntactically a subtraction: treat `x` as an **atom**
    of known bound. Don't descend even if `x` is itself a sum etc.
  * `y`, `z` here are recursively parsed (notably `z` needn't directly be a benchmark).
* Matching is syntactic (also tries some defeq, especially to ignore some implicit arguments).
  During parsing, `β`-reduces and reduces `let` expressions in head position; optional suffix
  `unfolding [names]` to also unfold specific heads (including local let definitions), after
  trying to apply a hint and before trying to recognize arithmetic.

## Scope and limitations

* Works with `+`, `-`, `*`, `/`, `⁻¹`, powers to Nat literals, numerals (including decimals).
  Likewise for concrete rational exponents `q` in `s q` (there, tries unfolding definitions
  automatically). Treats `s q` as an atom of known grade, i.e., **not** using algebraic relations
  between them (so won't prove `s 1 * s 2 = s 3`).
* Need *exact* grade (`≍` to a benchmark) for denominators, and for the right side of comparison
  goals. Looks for a single monomial of known exact grade dominating all others (i.e., all
  others bounded strictly below it). Checks denominators even in expressions that cancel.
* Proves equality by normalizing difference to zero; disequality by showing that the difference
  has an exact (finite) grade.
* Automatically treats `Ul.std x` as an atom with `≼ 1`, and `|y|` as an atom of grade computed
  from `y` (so needs the bound on `y` even when `|y|` cancels). Likewise for `un y` on
  scalars; and a weak bound for `max` from bounds on operands (useful e.g. after `ujet`).
* Intended for **small** polynomial expansions and modest powers and numbers throughout.
  Plan what expressions to expand and what to regard as atoms. It really does expand (doesn't
  truncate errors!). Clears denominators by cross-multiplying (when syntactically different),
  not necessarily taking a least common multiple; polynomials may grow rapidly. There are
  some guards (powers/decimal exponents ≤ 128; rejects some large polynomial operations), but
  still avoid huge cases.
* Use fully specified goals and hints (no metavariables).
* Exported certificate lemmas in `GradeCert`; proof-producing meta code here. Assumes ordinary
  instances (e.g., for field operations); may get kernel errors otherwise.

## Varying weights

Form `grade hs varying h₁ h₂ [hints]` for bounds involving a scalar `T` of variable order:
`h₁ : T ≼ s a`, `h₂ : s b ≼ T`, with `a < b` concrete. This registers `T` as an atom at
highest priority. Think of its order of magnitude as a geometric interpolation between
`s a` and `s b`. Benchmarks now have weights `(p, q)`: interpolate similarly between
`s p` and `s q`. Use both endpoints when comparing orders.

```lean
example (_hs : s.Small) (T x : Ul ℝ)
    (ha : T ≼⟦s.gauge⟧ s 0) (hb : s 2 ≼⟦s.gauge⟧ T)
    (hx : x ≼⟦s.gauge⟧ T^3) :
    (x + s 5) / T ≼⟦s.gauge⟧ T := by
  grade _hs varying ha hb [hx]
```

If no strict gap needed proving, `hs` itself may go unused (bounds on `T` already imply
weak monotonicity), hence the underscore in this example.

In this mode it can miss some exact grades and strict bounds even with a single dominant
monomial: taking sums, it uses the coordinate-wise minimum weight, which may lose strictness
information at one endpoint. Most reliable when there's a clear gap at both endpoints or only
wanting weak upper bounds.

## Variants

* `grade` is a scalar-only tactic. E.g., if it encounters `Ul.fst`, it treats the output as
  atomic (so a scalar hint about that atom will apply, but it won't look inside the product
  to compute this coordinate).
* **`pgrade`** (same syntax) is a shortcut for tuples of reals. Preprocess the goal and
  hints by simplification *before* passing to the `grade` solver:
  * vector equality becomes coordinatewise;
  * `≼` or `≺` with `un` at head of left side becomes a comparison for each scalar
    (not absolute value);
  * project `Ul.pair`, `std`, addition, subtraction, negation, zero, scalar multiplication;
  * also do the requested unfolding (thus *before* matching hints).
* See also **`vgrade`** (`VGrade`), which extends the scalar normalizer of this file with
  vector-valued linear algebra. Has a similar interface, but its own parser and hint
  semantics to handle vector operations.

## Implementation

Reduce to bounding polynomials in hyperreal atoms by clearing denominators. Normalize
polynomials by normalizing over `ℝ` on representative sequences; this reuses the polynomial
proof generator `RN`. Grade normal forms recursively using the bounds on atoms: at a Horner
node `x^n a + b`, propagate a tight bound if available from one side with a strictly smaller
bound on the other side. Share across subexpressions and conjuncts.
-/

public meta section

open Lean Meta

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.F.Grade
open Est

/-! ### Solver data

We emit proofs by direct applications of the lemmas of `GradeCert`, mostly without needing
metavariables/unification. Certificate ranks are mirrored by the inductive here; weights are
represented as pairs of rationals here, and with fast checks on differences of naturals in the
proof terms.
-/

inductive Rank where
  | weak | light | tight
  deriving BEq, Inhabited

open Rank

def Rank.compose : Rank → Rank → Rank
  | tight, tight => tight
  | light, _ | _, light => light
  | _, _ => weak

def Rank.add : Rank → Rank → Rank
  | light, r | r, light => r
  | _, _ => weak

abbrev Wt := Rat × Rat

def diag (q : Rat) : Wt := (q, q)

def wmin (p q : Wt) : Wt := (min p.1 q.1, min p.2 q.2)

/-- A finite bound. The subject `x` is stored separately. -/
structure Bound where
  wt : Wt
  rank : Rank
  pf : Expr -- Size g s f wt rank x
deriving Inhabited

def wtStr (w : Wt) := if w.1 == w.2 then toString w.1 else s!"({w.1}, {w.2})"

instance : ToString Bound where
  toString b := (match b.rank with
    | weak => "weak at "
    | light => "strict at "
    | tight => "exactly ") ++ wtStr b.wt

structure Atom where
  x : Expr
  bound? : Option Bound
deriving Inhabited

/-- Parsed fraction.

Here `RN` terms are open, under one binder of type `World.ι`; atoms represented at
index `i` by `x.rep i`.
-/
structure Fraction where
  x : Expr
  n : RN
  d : RN := RN.one
  pf : Expr -- Ratio x (fun i => n.raw) (fun i => d.raw)
  /-- Bound already known (for atoms like `s q`); skip computing it via normalization. -/
  fast? : Option Bound := none
deriving Inhabited

inductive Hint where
  /-- Rewrite x = rhs. -/
  | eq (rhs pf : Expr)
  /-- Use a comparison of `lhs` to `rhs`.
  If `base?` is `some y`, `lhs` is `x - y` and we interpret as an approximate rewrite of `x`. -/
  | bound (rank : Rank) (lhs : Expr) (base? : Option Expr) (rhs pf : Expr)
  /-- The special atom in variable-order mode. -/
  | varying (bound : Bound)

structure State where
  hints : Std.HashMap Expr Hint := {}
  /-- Atom table (append only); indices used in `RN`. -/
  atoms : Array Atom := #[]
  /-- Parser cache. `none` while actively parsing, to detect hint cycles. -/
  parsed : Std.HashMap Expr (Option Fraction) := {}
  /-- Cache for reading rational exponents. -/
  exponents : Std.HashMap Expr RN := {}
  /-- Cache for computing the grade of a polynomial normal form. -/
  graded : Std.HashMap Expr Bound := {}
  -- Canonicalization support
  keys : Std.HashMap Expr UInt64 := {}
  canonical : Std.HashMap UInt64 (List Expr) := {}

abbrev M := StateRefT State MetaM

structure Context where
  world : Expr
  g : Expr
  s : Expr
  /-- Only present in scale mode: proof that the scale is strict. -/
  tiny? : Option Expr
  frame : Expr
  /-- Constants and local definitions allowed to be unfolded in parsing scalars.
  Local definitions identified by `FVarId.name`. -/
  unfold : Array Name := #[]

/-! ### Proof expression constructors -/

@[inline] def emit (name : Name) (args : Array Expr) : Expr :=
  mkAppN (mkConst (`OAI.MathematicalPhysics.NewtonianGravity.Two.F.GradeCert ++ name)) args

@[inline] def emitW (w : Expr) (name : Name) (args : Array Expr) : Expr :=
  mkAppN (emit name #[w]) args

@[inline] def Context.ratio (c : Context) (name : Name) (args : Array Expr) : Expr :=
  emitW c.world (`Ratio ++ name) args

@[inline] def Context.cert (c : Context) (name : Name) (args : Array Expr) : Expr :=
  mkAppN (emit name #[c.world, c.g, c.s, c.frame]) args

def Context.lam (c : Context) (body : Expr) : Expr :=
  mkLambda `i .default (mkApp (mkConst ``World.ι) c.world) body

def Context.raw (c : Context) (p : RN) := c.lam p.raw
def Context.seq (c : Context) (body : Expr) := emitW c.world `seqK #[c.lam body]

def lit := mkRawNatLit

def ttEq := mkConst ``Est.RingCert.trueEq

def Rank.e : Rank → Expr
  | weak => emit `Rank.weak #[]
  | light => emit `Rank.light #[]
  | tight => emit `Rank.tight #[]

def qExpr (q : Rat) : Expr :=
  mkApp3 (mkConst ``Est.RingCert.Frac.mk) (lit q.num.toNat)
    (lit (-q.num).toNat) (lit (q.den - 1))

def Wt.e (p : Wt) : Expr := emit `Weight.mk #[qExpr p.1, qExpr p.2]

def realTy := mkConst ``Real
def scalarTy (w : Expr) := mkApp2 (mkConst ``Ul [.zero]) w realTy

/-! ### Inferring bounds -/

/-- Weaken a bound to a smaller weight. If both coordinates strictly decrease we can infer a
strict upper bound (we only work with nonzero weights if a strict scale is present). -/
def relax (c : Context) (x : Expr) (b : Bound) (q : Wt) : M Bound := do
  let p := b.wt
  if p == q then return b
  let args := #[p.e, q.e, b.rank.e, x, b.pf, ttEq]
  if q.1 < p.1 && q.2 < p.2 then
    let some h := c.tiny? | throwError "strict relax without scale"
    return ⟨q, light, c.cert `strict_relax (args.push h)⟩
  if q.1 ≤ p.1 && q.2 ≤ p.2 then
    return ⟨q, b.rank.compose weak, c.cert `relax args⟩
  throwError "bound {toString b} too weak; need weight {wtStr q}"

def isZeroNF : RN.NF → Bool
  | .coeff q _ => q == 0
  | _ => false

def atomBound (idx : Nat) : M (Expr × Bound) := do
  let atom := (← get).atoms[idx]!
  let some b := atom.bound? | throwError "need a bound for atom{indentExpr atom.x}"
  return (atom.x, b)

/-- Grade the Horner term `x ^ n * a`. -/
def termBound (c : Context) (x : Expr) (n : Nat) (a : Expr) (bx ba : Bound) : Bound :=
  let w : Wt := (n * bx.wt.1, n * bx.wt.2)
  let p := w + ba.wt
  ⟨p, bx.rank.compose ba.rank, c.cert `term_bound
    #[bx.wt.e, ba.wt.e, w.e, p.e, bx.rank.e, ba.rank.e,
      x, lit (n - 1), a, bx.pf, ba.pf, ttEq, ttEq]⟩

/-- Grade a nonzero normal form (all atoms in it must have bounds). -/
partial def gradeNF (c : Context) (p : RN.NF) : M Bound := withIncRecDepth do
  if let some b := (← get).graded[p.e]? then return b
  let result ← build p
  modify fun s => { s with graded := s.graded.insert p.e result }
  return result
where
  build : RN.NF → M Bound
    | .coeff q _ => do
      if q == 0 then throwError "unexpected zero in gradeNF"
      return ⟨diag 0, tight, c.cert `coeff #[qExpr q, emit `falseEq #[]]⟩
    | .cons idx _ n a b _ => do
      let (x, bx) ← atomBound idx
      let A := c.lam a.e
      let bt := termBound c x n A bx (← gradeNF c a)
      if isZeroNF b then
        return { bt with pf := c.cert `last #[bt.wt.e, bt.rank.e, x, lit n, A, bt.pf] }
      let bb ← gradeNF c b
      let w := wmin bt.wt bb.wt
      let bt ← relax c (emitW c.world `term #[x, lit n, A]) bt w
      let bb ← relax c (c.seq b.e) bb w
      return ⟨w, bt.rank.add bb.rank,
        c.cert `step #[w.e, bt.rank.e, bb.rank.e, x, lit n, A, c.lam b.e, bt.pf, bb.pf]⟩

def gradePoly (c : Context) (p : RN) : M Bound := do
  let b ← gradeNF c p.nf
  let pf := c.cert `from_norm
    #[b.wt.e, b.rank.e, c.raw p, c.lam p.nf.e, c.lam p.proof, b.pf]
  return { b with pf }

/-- Diagnostics for insufficient bounds: the grading of some leading individual monomials
in a polynomial normal form, based solely on the supplied grade (or lack of it) of each atom.
For two weight coordinates we just show some terms leading at one or the other. -/
def leading (p : RN) : M MessageData := do
  let atoms := (← get).atoms
  let weight? (vars : List (Nat × Nat)) : Option Wt :=
    vars.foldlM (init := diag 0) fun w (i, n) => do
      let b ← atoms[i]!.bound?
      return (w.1 + n * b.wt.1, w.2 + n * b.wt.2)
  let terms := p.monomials.map fun (q, vars) => (weight? vars, q, vars)
  let mut min? := none
  for (w?, _) in terms do
    if let some w := w? then min? := some (wmin w (min?.getD w))
  let mut is := #[]
  let mut lines := #[]
  for (w?, q, vars) in terms do
    if lines.size ≥ 8 then break
    if let some w := w? then
      let m := min?.getD w
      if w.1 != m.1 && w.2 != m.2 then continue
    let mut product := toString q
    for (i, n) in vars do
      if !is.contains i then is := is.push i
      product := product ++ s!"*A{i}^{n}"
    let w := (w?.map wtStr).getD "?"
    lines := lines.push m!"  [{w}] {product}"
  if lines.isEmpty then return m!" (zero polynomial)"
  for i in is.extract 0 32 do
    let atom := atoms[i]!
    let kind := (atom.bound?.map toString).getD "unknown"
    lines := lines.push m!"  A{i} ({kind}): {atom.x}"
  return m!"\nsample leading terms:\n{MessageData.joinSep lines.toList "\n"}"

def requireTight (p : RN) (b : Bound) (where_ : String) : M Unit := do
  unless b.rank == tight do
    throwError "need exact grade of {where_}, found {toString b}.{← leading p}"

def denBound (c : Context) (d : RN) : M Bound := do
  if isZeroNF d.nf then throwError "zero denominator"
  let b ← gradePoly c d
  requireTight d b "denominator"
  return b

def denNZ (c : Context) (d : RN) : M Expr := do
  let b ← denBound c d
  return c.cert `nonzero #[b.wt.e, c.seq d.raw, b.pf]

def zeroProof (c : Context) (f : Fraction) : M Expr := do
  unless isZeroNF f.n.nf do
    throwError "numerator not identically zero.{← leading f.n}"
  return c.ratio `is_zero
    #[f.x, c.raw f.n, c.raw f.d, f.pf, c.lam f.n.proof, ← denNZ c f.d]

/-- Grade the fraction. If numerator formally zero, grade strictly at the supplied weight
(by default 0). -/
def inferBound (c : Context) (f : Fraction) (zeroAt : Wt := diag 0) : M Bound := do
  if let some b := f.fast? then return b
  if isZeroNF f.n.nf then
    return ⟨zeroAt, light, c.cert `zero_bound #[zeroAt.e, f.x, ← zeroProof c f]⟩
  let n ← gradePoly c f.n
  let d ← denBound c f.d
  let p : Wt := n.wt - d.wt
  return ⟨p, n.rank, c.cert `Ratio.bound
    #[n.wt.e, d.wt.e, p.e, n.rank.e, f.x, c.raw f.n, c.raw f.d, f.pf, n.pf, d.pf, ttEq]⟩

/-! ### Fraction operations -/

-- Some guardrails against accidental polynomial blowup, e.g. repeated squaring. These are not
-- a substitute for keeping the intended expansions small.
partial def cost : RN.NF → Nat
  | .coeff q _ =>
    if q.den.log2 > 4096 || q.num.natAbs.log2 > 4096 then 1000000 else 1
  | .cons _ _ _ a b _ => cost a + cost b

def tooLarge {α : Type} : M α :=
  throwError "large polynomial operation in grade; try introducing more atoms"

def mulP (a b : RN) : M RN := do
  checkSystem "grade"
  let n := cost a.nf
  let m := cost b.nf
  if n > 512 || m > 512 || n * m > 1536 then tooLarge
  return a.mul b

def addP (a b : RN) : M RN := do
  checkSystem "grade"
  if cost a.nf + cost b.nf > 1024 then tooLarge
  return a.add b

def rewriteF (c : Context) (x h : Expr) (a : Fraction) : Fraction :=
  let pf := c.ratio `rewrite_eq #[x, a.x, c.raw a.n, c.raw a.d, h, a.pf]
  { a with x, pf, fast? := none }

def oneF (c : Context) : Fraction := {
  x := emitW c.world `oneK #[]
  n := RN.one
  pf := c.ratio `lit1 #[]
  fast? := some ⟨diag 0, tight, c.cert `unit #[]⟩
}

def negF (c : Context) (a : Fraction) : Fraction := {
  x := emitW c.world `negK #[a.x]
  n := a.n.neg
  d := a.d
  pf := c.ratio `neg #[a.x, c.raw a.n, c.raw a.d, a.pf]
}

def mulF (c : Context) (a b : Fraction) : M Fraction := do
  let x := emitW c.world `mulK #[a.x, b.x]
  let n ← mulP a.n b.n
  if a.d.raw == RN.one.raw && b.d.raw == RN.one.raw then
    let pf := c.ratio `mul_poly #[a.x, b.x, c.raw a.n, c.raw b.n, a.pf, b.pf]
    return { x, n, pf }
  let pf := c.ratio `mul
    #[a.x, b.x, c.raw a.n, c.raw a.d, c.raw b.n, c.raw b.d, a.pf, b.pf]
  return { x, n, pf, d := ← mulP a.d b.d }

def invF (c : Context) (a : Fraction) : M Fraction := do
  let x := emitW c.world `invK #[a.x]
  let pf := c.ratio `invert #[a.x, c.raw a.n, c.raw a.d, a.pf, ← denNZ c a.n]
  return { x, pf, n := a.d, d := a.n }

partial def powF (c : Context) (a : Fraction) (n : Nat) : M Fraction := do
  let x := emitW c.world `powK #[a.x, lit n]
  if n == 0 then return rewriteF c x (emitW c.world `pow_0 #[a.x]) (oneF c)
  if n == 1 then return rewriteF c x (emitW c.world `pow_1 #[a.x]) a
  let j := if n % 2 == 0 then n / 2 else n - 1
  let k := n - j
  let b ← powF c a j
  let d ← if j == k then pure b else powF c a k
  let h := emitW c.world `pow_add_eq #[a.x, lit j, lit k]
  return rewriteF c x h (← mulF c b d)

def addF (c : Context) (a b : Fraction) : M Fraction := do
  let x := emitW c.world `addK #[a.x, b.x]
  if a.d.raw == b.d.raw then
    let pf := c.ratio `add #[a.x, b.x, c.raw a.n, c.raw b.n, c.raw a.d, a.pf, b.pf]
    return { x, pf, n := ← addP a.n b.n, d := a.d }
  let n ← addP (← mulP a.n b.d) (← mulP b.n a.d)
  let pf := c.ratio `add_cross
    #[a.x, b.x, c.raw a.n, c.raw a.d, c.raw b.n, c.raw b.d, a.pf, b.pf]
  return { x, n, pf, d := ← mulP a.d b.d }

def subF (c : Context) (a b : Fraction) : M Fraction := do
  let args := #[a.x, b.x]
  return rewriteF c (emitW c.world `subK args) (emitW c.world `sub_eq args)
    (← addF c a (negF c b))

/-! ### Input parsing -/

/-- β, ζ and strip metadata at head. -/
partial def head (e : Expr) : MetaM Expr := withIncRecDepth do
  match e.getAppFn with
  | .letE _ _ v b _ => head <| mkAppN (b.instantiate1 v) e.getAppArgs
  | .mdata _ f => head (mkAppN f e.getAppArgs)
  | .lam .. => if e.isApp then head e.headBeta else return e
  | _ => return e

/-- Supported arithmetic, shared by the exponent and scalar parsers. Only literal Nat
indices: raw kernel literals and `OfNat`. Assumes ordinary instances, as throughout. -/
inductive Op where
  | other
  | num (n : Nat)
  | nat (n : Nat)
  | sci (m : Nat) (s : Bool) (e : Nat)
  | add (x y : Expr)
  | sub (x y : Expr)
  | neg (x : Expr)
  | mul (x y : Expr)
  | div (x y : Expr)
  | inv (x : Expr)
  | pow (x : Expr) (n : Nat)

def nat? (x : Expr) : Option Nat :=
  match_expr x with
  | OfNat.ofNat _ n _ => n.rawNatLit?
  | _ => x.consumeMData.rawNatLit?

def op (e : Expr) : MetaM Op := do
  match_expr e with
  | OfNat.ofNat _ n _ => return ((nat? n).map .num).getD .other
  | Nat.cast _ _ n => return ((nat? n).map .nat).getD .other
  | OfScientific.ofScientific _ _ m s n =>
    let some m := nat? m | return .other
    let some n := nat? n | return .other
    if n > 128 then throwError "large decimal exponent in grade"
    if s.isConstOf ``Bool.true then return .sci m true n
    if s.isConstOf ``Bool.false then return .sci m false n
    return .other
  | HAdd.hAdd a b c _ x y => homogeneous a b c (.add x y)
  | HSub.hSub a b c _ x y => homogeneous a b c (.sub x y)
  | Neg.neg _ _ x => return .neg x
  | HMul.hMul a b c _ x y => homogeneous a b c (.mul x y)
  | HDiv.hDiv a b c _ x y => homogeneous a b c (.div x y)
  | Inv.inv _ _ x => return .inv x
  | HPow.hPow a b c _ x n =>
    unless ← isDefEq a c <&&> isDefEq b (mkConst ``Nat) do return .other
    let some n := nat? n | return .other
    if n > 128 then throwError "large power in grade"
    return .pow x n
  | _ => return .other
where
  homogeneous (a b c : Expr) (o : Op) : MetaM Op := do
    if a == c && b == c then return o
    if ← isDefEq a c <&&> isDefEq b c then return o
    return .other

def scientific (m : Nat) (s : Bool) (e : Nat) : RN :=
  if s then (RN.natCast m).divConst (RN.natCast (10 ^ e)) else RN.natCast (m * 10 ^ e)

/-- Parse a rational exponent, producing its real cast as an `RN` expression. We then
get (from the real normal form) the exponent as a simple fraction. -/
partial def exponent (x : Expr) : M RN := withIncRecDepth do
  if let some r := (← get).exponents[x]? then return r
  checkSystem "grade"
  let x' ← head x
  let r ← if x == x' then build x else exponent x'
  if cost r.nf > 1 then tooLarge
  modify fun s => { s with exponents := s.exponents.insert x r }
  return r
where
  build (x : Expr) : M RN := do
    let cast (thm : Name) (args : Array Expr) (r : RN) :=
      r.replace (emit `castQ #[x]) (emit thm args)
    match ← op x with
    | .num n | .nat n => return cast `q_nat #[lit n] (RN.natCast n)
    | .sci m s e =>
      return cast (if s then `q_true else `q_false) #[lit m, lit e] (scientific m s e)
    | .neg a => return cast `q_neg #[a] (← exponent a).neg
    | .inv a => return cast `q_inv #[a] (← exponent a).invConst
    | .pow a n => return cast `q_pow #[a, lit n] ((← exponent a).pow n)
    | .add a b => return cast `q_add #[a, b] ((← exponent a).add (← exponent b))
    | .sub a b => return cast `q_sub #[a, b] ((← exponent a).sub (← exponent b))
    | .mul a b => return cast `q_mul #[a, b] ((← exponent a).mul (← exponent b))
    | .div a b => return cast `q_div #[a, b] ((← exponent a).divConst (← exponent b))
    | .other =>
      let y ← whnfCore x
      if x != y then exponent y
      else
        let some z ← unfoldDefinition? y | throwError "nonliteral grade exponent{indentExpr x}"
        exponent z

/-- Return exponent value and proof. -/
def readQ (x : Expr) : M (Rat × Expr) := do
  let r ← exponent x
  let some q := r.constant? | throwError "unexpected nonconstant exponent"
  return (q, emit `q_norm #[x, qExpr q, r.proof])

/-- Cheap hash ignoring the implicit arguments of constant heads. Only used as a hint:
we also check defeq. -/
partial def hashKey (e : Expr) : M UInt64 := withIncRecDepth do
  if let some k := (← get).keys[e]? then return k
  let k ← hashCore e
  modify fun s => { s with keys := s.keys.insert e k }
  return k
where
  hashCore : Expr → M UInt64
    | .mdata _ b => hashKey b
    | .const n _ => return hash n
    | e@(.app ..) => do
      let some n := e.getAppFn.constName?
        | return mixHash (← hashKey e.appFn!) (← hashKey e.appArg!)
      let mut h := hash n
      let mut ty := (← getConstInfo n).type
      for a in e.getAppArgs do
        if !ty.isForall || ty.binderInfo.isExplicit then
          h := mixHash h (← hashKey a)
        if ty.isForall then ty := ty.bindingBody!
      return h
    | e => return e.hash

def canonical (e : Expr) : M Expr := do
  let k ← hashKey e
  let es := (← get).canonical.getD k []
  for e' in es do
    if e == e' then return e'
    let same ← withReducibleAndInstances <|
      withConfig (fun c => { c with zetaDelta := false }) (isDefEq e e')
    if same then return e'
  modify fun s => { s with canonical := s.canonical.insert k (e :: es) }
  return e

def unfoldIf? (names : Array Name) (x : Expr) : MetaM (Option Expr) := do
  if names.isEmpty then return none
  match x.getAppFn with
  | .const n _ =>
    if names.contains n then unfoldDefinition? x else return none
  | .fvar id =>
    if names.contains id.name then
      let some v ← id.getValue? | return none
      return some (← instantiateMVars (mkAppN v x.getAppArgs))
    return none
  | _ => return none

def unfoldHere? (c : Context) := unfoldIf? c.unfold

def newAtom (c : Context) (x : Expr) (b? : Option Bound) : M Fraction := do
  let idx := (← get).atoms.size
  modify fun s => { s with atoms := s.atoms.push ⟨x, b?⟩ }
  let xi := mkApp4 (mkConst ``Ul.rep [.zero]) c.world realTy x (mkBVar 0)
  return { x, n := RN.atom idx xi, pf := c.ratio `atom #[x], fast? := b? }

/-- A scale power matches if its scale is defeq. -/
def scaleBound? (c : Context) (s q : Expr) : M (Option Bound) := do
  if c.tiny?.isNone then return none
  unless ← isDefEq s c.s do return none
  let (r, pf) ← readQ q
  return some ⟨diag r, tight, c.cert `scale_bound #[q, qExpr r, pf]⟩

def standardBound? (c : Context) (w α x : Expr) : M (Option Bound) := do
  unless ← isDefEq α realTy <&&> isDefEq w c.world do return none
  return some ⟨diag 0, weak, c.cert `standard #[x]⟩

partial def parse (c : Context) (x : Expr) : M Fraction := withIncRecDepth do
  let x ← canonical (← head x)
  if let some f := (← get).parsed[x]? then
    if let some f := f then return f
    throwError "cyclic grade hints or unfolding at{indentExpr x}"
  checkSystem "grade"
  modify fun s => { s with parsed := s.parsed.insert x none }
  let f ←
    if let some h := (← get).hints[x]? then hinted x h
    else if let some x' ← unfoldHere? c x then parse c x'
    else arithmetic x (← op x)
  -- Keep original syntax through the certificates.
  let f := { f with x }
  modify fun s => { s with parsed := s.parsed.insert x (some f) }
  return f
where
  hinted (x : Expr) : Hint → M Fraction
    | .varying b => newAtom c x (some b)
    | .eq rhs pf => do return rewriteF c x pf (← parse c rhs)
    | .bound rank lhs base? rhs pf => do
      let b ← inferBound c (← parse c rhs)
      let cert := c.cert `hint #[b.wt.e, rank.e, b.rank.e, lhs, rhs, pf, b.pf]
      let atom ← newAtom c lhs (some ⟨b.wt, rank.compose b.rank, cert⟩)
      let some base := base? | return atom
      -- We have registered the error x-base; use x = base + error.
      let f ← addF c (← parse c base) atom
      return rewriteF c x (emitW c.world `error_eq #[x, base]) f
  absSize (lemmaName : Name) (y : Expr) : M Bound := do
    let b ← inferBound c (← parse c y)
    let pf := c.cert lemmaName #[b.wt.e, b.rank.e, y, b.pf]
    return { b with pf }
  arithmetic (x : Expr) (o : Op) : M Fraction := do
    match o with
    | .num 0 => return { x, n := RN.zero, pf := c.ratio `lit0 #[] }
    | .num 1 => return oneF c
    | .num (n + 2) => return { x, n := RN.natLit (n + 2), pf := c.ratio `lit #[lit n] }
    | .nat n => return { x, n := RN.natCast n, pf := c.ratio `nat #[lit n] }
    | .sci m s e =>
      let pf := c.ratio (if s then `decimal_true else `decimal_false) #[lit m, lit e]
      return { x, pf, n := scientific m s e }
    | .neg a => return negF c (← parse c a)
    | .inv a => invF c (← parse c a)
    | .pow a n => powF c (← parse c a) n
    | .add a b => addF c (← parse c a) (← parse c b)
    | .sub a b => subF c (← parse c a) (← parse c b)
    | .mul a b => mulF c (← parse c a) (← parse c b)
    | .div a b =>
      let f ← mulF c (← parse c a) (← invF c (← parse c b))
      return rewriteF c x (emitW c.world `div_eq #[a, b]) f
    | .other =>
      let b? ← match_expr x with
      | Gauge.Scale.toFun _ _ _ s q => scaleBound? c s q
      | Ul.std w α y => standardBound? c w α y
      | abs _ _ _ y => pure (some (← absSize `abs_bound y))
      | Ul.un _ α _ y =>
        if ← isDefEq α realTy then pure (some (← absSize `un_bound y)) else pure none
      | Max.max _ _ y z =>
        let a ← inferBound c (← parse c y)
        let b ← inferBound c (← parse c z)
        let p := wmin a.wt b.wt
        let a ← relax c y a p
        let b ← relax c z b p
        pure (some ⟨p, weak, c.cert `max_bound #[p.e, a.rank.e, b.rank.e, y, z, a.pf, b.pf]⟩)
      | _ => pure none
      newAtom c x b?

/-! ### Input propositions and setup -/

inductive Claim where
  | eq (x y : Expr)
  | ne (x y : Expr)
  | cmp (rank : Rank) (g x y : Expr)
  | and (a b : Expr) (l r : Claim)
deriving Inhabited

def ensureScalar (world K : Expr) : MetaM Unit := do
  unless ← isDefEq K (scalarTy world) do
    throwError "grade is for Ul ℝ, not {K}"

partial def claimOf (world type : Expr) : MetaM Claim := withIncRecDepth do
  checkSystem "grade"
  let heads := [``Eq, ``Ne, ``Gauge.LE, ``Gauge.LT, ``Gauge.Eqv, ``And]
  let p ← whnfHeadPred type (fun e => return !(heads.any e.isAppOf))
  match_expr p with
  | Eq K x y => ensureScalar world K; return .eq x y
  | Ne K x y => ensureScalar world K; return .ne x y
  | Gauge.LE K _ _ _ g x y => ensureScalar world K; return .cmp weak g x y
  | Gauge.LT K _ _ _ g x y => ensureScalar world K; return .cmp light g x y
  | Gauge.Eqv K _ _ _ g x y => ensureScalar world K; return .cmp tight g x y
  | And a b => return .and a b (← claimOf world a) (← claimOf world b)
  | _ => throwError "grade expected equality, disequality, comparison or And:{indentExpr type}"

def proofClaim (world pf : Expr) : MetaM Claim := do
  claimOf world (← instantiateMVars (← inferType pf))

def Claim.gauge? : Claim → Option Expr
  | .eq .. | .ne .. => none
  | .cmp _ g .. => some g
  | .and _ _ l r => l.gauge? <|> r.gauge?

def ensureSame (x y : Expr) : MetaM Unit := do
  unless x == y do
    unless ← isDefEq x y do
      throwError "mismatch:{indentExpr x}\nand{indentExpr y}"

def registerKey (x : Expr) (hint : Hint) : M Unit := do
  let key ← canonical (← head x)
  modify fun s => { s with hints := s.hints.insert key hint }

def register (c : Context) (pf : Expr) : Claim → M Unit
  | .eq x y => registerKey x (.eq y pf)
  | .cmp rank g x y => do
    ensureSame g c.g
    let lhs ← head x
    if lhs.isAppOf ``HSub.hSub then
      if let .sub a b ← op lhs then
        registerKey a (.bound rank x (some b) y pf)
        return
    registerKey x (.bound rank x none y pf)
  | .and _ _ l r => do
    register c (.proj ``And 0 pf) l
    register c (.proj ``And 1 pf) r
  | .ne .. => throwError "grade does not take disequalities as hints"

def scaleApp (x : Expr) : MetaM (Expr × Expr) := do
  match_expr (← head x) with
  | Gauge.Scale.toFun _ _ _ s q => return (s, q)
  | _ => throwError "expected scale applied to an exponent:{indentExpr x}"

def scaleCtx (w pf : Expr) : MetaM Context := do
  let type ← instantiateMVars (← inferType pf)
  let p ← whnfHeadPred type (fun e =>
    return !(e.isAppOf ``Gauge.Scale.Small || e.isAppOf ``Gauge.LT))
  match_expr p with
  | Gauge.Scale.Small K _ _ _ s =>
    ensureScalar w K
    return ctx (emitW w `scaleGauge #[s]) s (emitW w `tiny #[s, pf])
  | Gauge.LT K _ _ _ g x y =>
    ensureScalar w K
    let (s, q) ← scaleApp x
    let .num 1 ← op (← head q) | throwError "expected scale to literal power 1"
    ensureSame y (emitW w `oneK #[])
    return ctx g s pf
  | _ => throwError "expected proof of s.Small or of s 1 ≺ 1, got:{indentExpr type}"
where
  ctx (g s tiny : Expr) : Context := {
    world := w
    g, s, tiny? := some tiny
    frame := emitW w `simple #[g, s, tiny]
  }

def bareCtx (w : Expr) (goal : Claim) (hints : Array (Expr × Claim)) : Context :=
  let g? := goal.gauge? <|> hints.findSome? (·.2.gauge?)
  let g := g?.getD (emitW w `fallback #[])
  {
    world := w
    g
    s := emitW w `trivialScale #[]
    tiny? := none
    frame := emitW w `bare #[g]
  }

/-- Switch to variable-order frame; register its variable atom at highest priority. -/
def varyingCtx (c : Context) (hu hv : Expr) : M Context := do
  let (x, upper) ← bound hu
  let (lower, y) ← bound hv
  ensureSame x y
  let (s, u) ← scaleApp upper
  let (s', v) ← scaleApp lower
  ensureSame s c.s
  ensureSame s' c.s
  let (a, ha) ← readQ u
  let (b, hb) ← readQ v
  unless a < b do throwError "varying needs u < v"
  let lt := emit `q_lt #[u, v, qExpr a, qExpr b, ha, hb, ttEq]
  let args := #[c.g, c.s, u, v, x, lt, hu, hv]
  let frame := emitW c.world `variableFrame args
  let pf := emitW c.world `variable_bound (args ++ #[qExpr a, qExpr b, ha, hb])
  registerKey x (.varying ⟨(a, b), tight, pf⟩)
  return { c with frame }
where
  bound (pf : Expr) : MetaM (Expr × Expr) := do
    let .cmp .weak g x y ← proofClaim c.world pf
      | throwError "expected ≼ comparison for varying"
    ensureSame g c.g
    return (x, y)

/-! ### Proving goals -/

def prove (c : Context) : Claim → M Expr
  | .and a b l r => do
    return mkApp4 (mkConst ``And.intro) a b (← prove c l) (← prove c r)
  | .eq x y => do
    let f ← subF c (← parse c x) (← parse c y)
    return emitW c.world `goal_eq #[x, y, ← zeroProof c f]
  | .ne x y => do
    let f ← subF c (← parse c x) (← parse c y)
    let b ← inferBound c f
    requireTight f.n b "difference (see numerator below)"
    return emitW c.world `goal_ne #[x, y, c.cert `nonzero #[b.wt.e, f.x, b.pf]]
  | .cmp rank g x y => do
    ensureSame g c.g
    let fy ← parse c y
    let by' ← inferBound c fy
    requireTight fy.n by' "right side (see numerator below)"
    let fx ← parse c x
    let bx ← inferBound c fx by'.wt
    if by'.wt.1 ≤ bx.wt.1 && by'.wt.2 ≤ bx.wt.2 then
      let b ← relax c x bx by'.wt
      if rank == weak || b.rank == rank then
        let name := if rank == weak then `goal_le else `goal
        return c.cert name #[by'.wt.e, b.rank.e, x, y, b.pf, by'.pf]
    throwError "grade insufficient; left {toString bx}, right {toString by'}. \
      Left numerator:{← leading fx.n}"

/-- Internal API for building tactics atop `grade`. Expect instantiated Exprs, in main context.
`scale?` and `varying?` arguments (proofs) as in syntax. Local definitions in `unfold` identified
by `FVarId.name`. -/
def solve (type : Expr) (hints : Array Expr)
    (scale? : Option Expr := none) (varying? : Option (Expr × Expr) := none)
    (unfold : Array Name := #[]) : MetaM Expr :=
  withNewMCtxDepth <| withTransparency .default <| (go.run' {})
where
  go : M Expr := do
    if type.hasExprMVar then throwError "goal has metavariables"
    let w ← synthInstance (mkConst ``World)
    let goal ← claimOf w type
    let hs ← hints.mapM fun pf => do return (pf, ← proofClaim w pf)
    let c ← match scale? with
      | none => pure (bareCtx w goal hs)
      | some pf => scaleCtx w pf
    for (pf, h) in hs do register c pf h
    let c ← match varying? with
      | none => pure c
      | some (hu, hv) =>
        if scale?.isNone then throwError "varying needs scale mode"
        varyingCtx c hu hv
    prove { c with unfold } goal

/-! ### Preprocessing for pair version -/

private def rules : List Name := [
  ``split_le, ``split_lt, ``un_le, ``un_lt, ``upair_eq,
  ``Ul.fst_pair, ``Ul.snd_pair, ``ufst_std, ``usnd_std, ``ufst_zero, ``usnd_zero,
  ``ufst_add, ``usnd_add, ``ufst_sub, ``usnd_sub, ``ufst_neg, ``usnd_neg,
  ``ufst_smul, ``usnd_smul, ``usmul
]

/-- Unfold and simplify goal and hints, before invoking the scalar solver. -/
private def solvePair (type : Expr) (hs : Array Expr) (scale : Option Expr)
    (varying : Option (Expr × Expr)) (us : Array Name) : MetaM Expr := do
  -- Index just by head (types can have reducible aliases involving e.g. projections).
  let thms ← rules.foldlM (fun (thms : SimpTheorems) n => thms.addConst n) {}
  let ctx ← Simp.mkContext
    (config := { etaStruct := .none, congrConsts := false, index := false })
    (simpTheorems := #[thms])
  let methods : Simp.Methods := {
    post := Simp.rewritePost
    pre := fun x => do
      if let some y ← withTransparency .default (unfoldIf? us x) then
        return .visit { expr := y }
      return .continue }
  let reduce (t : Expr) : MetaM Simp.Result := do
    unless ← isProp t do throwError "expected proposition, got:{indentExpr t}"
    return (← Simp.main t ctx (methods := methods)).1
  let hint (h : Expr) : MetaM Expr := do
    let t ← instantiateMVars (← inferType h)
    let r ← reduce t
    if let some pf := r.proof? then
      return mkApp4 (mkConst ``Eq.mp [.zero]) t r.expr pf h
    -- Even without a proof component, pin the result type syntactically.
    return mkApp2 (mkConst ``id [.zero]) r.expr h
  let r ← reduce type
  let varying ← varying.mapM fun (x, y) => do return (← hint x, ← hint y)
  let h ← solve r.expr (← hs.mapM hint) scale varying
  if let some pf := r.proof? then
    return mkApp4 (mkConst ``Eq.mpr [.zero]) type r.expr pf h
  return h

/-! ### Surface syntax -/

open Elab Tactic

def input (h : Term) : TacticM Expr := do
  let e ← instantiateMVars (← elabTerm h none)
  if e.hasExprMVar then throwErrorAt h "unexpected metavariables"
  return e

def unfoldName (id : Ident) : TacticM Name := do
  match ← Term.resolveId? id (withInfo := true) with
  | some (.const n _) => return n
  | some (.fvar f) => return f.name
  | _ => throwErrorAt id "expected definition name"

private def run (pairs : Bool) (hs : Array Term) (scale : Option Term)
    (varying : Option (Term × Term)) (unfold : Array Ident) : TacticM Unit :=
  closeMainGoalUsing `grade fun type _ => do
    let hs ← hs.mapM input
    let scale ← scale.mapM input
    let varying ← varying.mapM fun (u, v) => do return (← input u, ← input v)
    let type ← instantiateMVars type
    let names ← unfold.mapM unfoldName
    if pairs then solvePair type hs scale varying names else solve type hs scale varying names

/-- Graded rational arithmetic in Ul ℝ, with approximate rewrites and weights.
See module docs of `OAI.MathematicalPhysics.NewtonianGravity.Two.F.Grade`. -/
syntax (name := gradeBare) &"grade" " [" term,* "]" (&" unfolding" " [" ident,* "]")? : tactic
/-- Graded rational arithmetic in Ul ℝ, with approximate rewrites and weights (scale form).
See module docs of `OAI.MathematicalPhysics.NewtonianGravity.Two.F.Grade`. -/
syntax (name := gradeScale) &"grade " term:max (&" varying " term:max ppSpace term:max)?
  " [" term,* "]" (&" unfolding" " [" ident,* "]")? : tactic

elab_rules : tactic
  | `(tactic| grade [$[$hs],*] $[unfolding [$[$us],*]]?) =>
    run false hs none none (us.getD #[])
  | `(tactic| grade $s:term $[varying $u:term $v:term]? [$[$hs],*] $[unfolding [$[$us],*]]?) =>
    run false hs (some s) (Prod.mk <$> u <*> v) (us.getD #[])

/-- Like `grade`, after pair decomposition. -/
syntax &"pgrade" " [" term,* "]" (&" unfolding" " [" ident,* "]")? : tactic
/-- Like `grade`, after pair decomposition (scale form). -/
syntax &"pgrade " term:max (&" varying " term:max ppSpace term:max)?
  " [" term,* "]" (&" unfolding" " [" ident,* "]")? : tactic

elab_rules : tactic
  | `(tactic| pgrade [$[$hs],*] $[unfolding [$[$us],*]]?) =>
    run true hs none none (us.getD #[])
  | `(tactic| pgrade $s:term $[varying $u:term $v:term]? [$[$hs],*] $[unfolding [$[$us],*]]?) =>
    run true hs (some s) (Prod.mk <$> u <*> v) (us.getD #[])

end OAI.MathematicalPhysics.NewtonianGravity.Two.F.Grade
