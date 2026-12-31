module

public import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Basic
public import OAI.MathematicalPhysics.NewtonianGravity.Est.RingCert.Ring
public meta import OAI.MathematicalPhysics.NewtonianGravity.Est.Ring

/-!
# The `vector` tactic

A specialized fast tactic for **identities** in real normed vector spaces.
This includes plain field identities in ℝ or ℂ.

Usage: `vector` or `vector [h₁, h₂, ...]`. The goal must be an equation.
Like `ring` or `module`, you may want `unfold`, `simp only`, `change`, etc.
**first** to expose operations and get atoms to match.

Examples (with normed spaces E, F):

```
example (x y a : ℝ) (ha : 0 < a) (v w : E) (h : v = (x / a) • w) :
    y • (a • v) = (x * y) • w := by vector [h, ha]

example (B : E →L[ℝ] E →L[ℝ] F) (skew : ∀ x y, B x y = -B y x)
    (x y : E) (a : ℝ) :
    B (x + y) (y - a • x) = (1 + a) • B x y := by vector [skew]

example (z : E × ℝ) (L : E × ℝ →L[ℝ] F) :
    L z = L (z.1, 0) + z.2 • L (0, 1) := by vector

example (a x : ℂ) :
    (a * x).im = a.im * x.re + a.re * x.im := by vector
```

## What to expect

* Each space has `NormedAddCommGroup` and `NormedSpace ℝ`, using the
  standard instances and operations. Vectors (including real numbers and
  continuous linear maps): `+`, `-`, zero, scalar multiplication by
  ℝ (or ℕ or ℤ).
* Fields ℝ and ℂ: ring operations and division/inversion. Numerals
  (not scientific notation). Powers (small literal exponents ≤64;
  also some small subtractions like `(2-1 : ℕ)`, and ℤ literals of
  small magnitude). Nat/Int casts of literals. Inverses can work even
  without nonzero assumptions (e.g. `x * x⁻¹ * x = x`).
* ℂ is also understood as a 2-dimensional space (and ℝ as 1-dimensional).
  Operations: real and imaginary parts, constructor, `I`, real embedding,
  conjugation (using `star` or `starRingEnd`), `Complex.normSq`.
* Products (`Prod`), including nested, with constructor and projections.
  Works even in the *input* of linear maps.
* CLM application `f x` (over ℝ), treated as bilinear (so e.g.
  `B x y` trilinear in B, x, y). And real inner product `⟪x, y⟫` for
  `InnerProductSpace ℝ`, including symmetry.

All this is syntax-directed; use usual syntax, e.g. `x.1` using `Prod.fst`
(not primitive `proj`). Other expressions are generally atomized
(e.g., `foo (x+y)` is a single atom; don't expect it to match
`foo (y+x)`). E.g., doesn't open constructions like CLM composition,
handle function evaluation on Pi-types, relate norms to inner products, or have a special
mode for complex vector spaces. Doesn't unfold let-variables. Uses the usual
canonicalizer (merges some defeq atoms with different hidden arguments).
`vector!` variant: instead try matching atoms with the same head by
defeq at instances transparency (can be expensive).

## Hypotheses

No ambient hypothesis search. You can explicitly supply:

* scalar equations (ℝ, ℂ), disequations (`≠`), and strict inequalities
  (ℝ; used just as disequations).
* ground vector equations. For each goal component (after splitting products),
  the tactic will use hypotheses (or their components) in the **same space**,
  or scalar ones. Think linear combinations: e.g. if `h : x+y=z` **don't**
  expect it to get `L x + L y = L z` (instead pass `congrArg L h`).
* symmetry (`∀ x y, B x y = B y x`) or skew (`∀ x y, B x y = - B y x`)
  of a real curried bilinear CLM **atom**. The map B can itself be compound,
  but not formed by the operations the tactic expands (if necessary make
  it a let-variable first). Only one symmetry per atom.

Use these syntactic shapes, without holes. Symmetry hypotheses can also have
types that `whnf` to the given shape; use syntactically identical expressions
for B and watch out for implicit arguments (as usual, you can use `@h`).

## Notes

Internally, we test vectors by real linear functionals ("probes"), distribute,
and try ideal membership in real scalar polynomials, with variables for inverses
as needed. The solver is Buchberger-style, with proof verification via the
`RN` polynomial normalizer. This doesn't promise completeness (e.g. not a
radical ideal test). If some goal component has nonzero remainder, we try to
show it as a polynomial in the introduced scalar variables (`probe(u)` for
the common test functional applied to u; `supp(x)` for the indicator that x is
nonzero; a pair `(re; im)` in some displays of complex quantities).

Intended for modest problems only; costs can grow rapidly (e.g., high-degree
or complicated multilinear expansions; coefficient sizes; Gröbner bases).
There are some heuristics to fail faster if costs would likely be high. Of
course, as with other such tactics, extreme inputs could still exhaust resources
(memory/time/stack).

If costs are high, besides splitting the problem, try giving more hints via
hypotheses (if necessary, abstracting complicated expressions as atoms by
let-binding them). The search uses a graded order so try to make the problem
as low-degree as possible.

Caveats:

* Synthesis requires normed spaces throughout, even on both factors under
  a product projection or both space arguments of a real CLM type. For
  inner products we need the inner product space.
* Assumes standard operations/instances at matched heads. E.g., homogeneous
  arithmetic with the usual instances for numerals, powers and scalar actions;
  no funny structures on products or scalars; real CLM types are ordinary
  (no semilinearity); applications (`DFunLike.coe`) with usual instances.
  In particular symmetry hypotheses are about real CLMs.
* Use expressions without holes; keep types recognizable (avoid type synonyms
  other than abbrevs). Don't use the internal helper constants of this tactic.
* As with many tactics generating proof terms, if assumptions like these
  are violated, or there is unexpected definitional behavior, this could
  cause kernel errors. Also, if using heavy-to-reduce definitions, you
  may need to abstract some atoms first (e.g. `generalize`) to avoid costs
  in defeq.
-/

/-!
## Reducing vector expressions to scalar polynomial certificates

The end goal is collections of scalar equations, each represented via polynomials
(with proofs using `RN`).

To this end, vectors are tested using linear functionals ("probes"). Normalization
is in probe contexts: for example,

    p (f (x + t • y))

normalizes to

    (p (f x)) + t * (p (f y))

in new scalar atoms. We traverse applications via linearity in both the function
and the argument; the implementation uses continuations because we may still have
to normalize other arguments in a multilinear expression. Products are split (with some
optimizations); thus

    p (f (x, t))

for scalar t normalizes to

    (p (f (x, 0))) + t * (p (f (0, 1)))

We don't construct a normal form of vectors in Lean terms. Instead the
normalizer takes an input node and a context `k` (a probe with a continuation
telling us how it acts on vector atoms). It produces an `RN`: a real
expression with its polynomial normal form and a proof of their equality.
The expression (`raw`) is definitionally the probe applied to the original
vector; transitions in probe context (like from normalizing `f x` against `p`
to normalizing `f` against `fun g => p (g x)`) rely on this definitional behavior.
See `OAI.MathematicalPhysics.NewtonianGravity.Est.Ring` for `RN`, and `OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Basic`
both for helper lemmas and for parsing.
-/

meta section

namespace OAI.MathematicalPhysics.NewtonianGravity.VectorTactic

open Lean
open OAI.MathematicalPhysics.NewtonianGravity.Est (RN)

structure Equation where
  x : RN
  y : RN

structure Constraint extends Equation where
  /-- x.raw = y.raw -/
  proof : Expr

/-- An `RN` for real numbers, or a pair (real/imaginary parts) for complex ones.
`raw` holds the associated expression at the numeric type, definitionally
`re.raw` resp. `⟨re.raw, im.raw⟩`. -/
structure Num where
  raw : Expr
  re : RN
  im? : Option RN := none

inductive Label where
  | atom
  | inverse (x : Num) (imag : Bool)
  | support (x : Num)

/-- One probe family of goals and constraints. Proof terms may use bvar 0 for a common
probe (we solve groups separately, then close by abstracting over the probe). -/
structure Batch where
  vars : Array (Expr × Label) := #[]
  constraints : Array Constraint := #[]
  goals : Array Equation := #[]

abbrev Solver := Batch → Except MessageData (Array Expr)

structure NS where
  batch : Batch := {}
  vars : Std.HashMap Expr RN := {}
  order : Std.HashMap Expr Nat := {}
  scalarCache : Std.HashMap Nat Num := {}
  invCache : Std.HashMap Nat Num := {}
  hasPivotCache : Std.HashMap Ty Bool := {}
  fuel : Nat := 200000

abbrev NM := ReaderT Problem <| StateT NS <| Except MessageData

@[inline] def charge (n : Nat := 1) : NM Unit := do
  let fuel := (← get).fuel
  if n > fuel || n > 16000 then throw m!"vector expression too large"
  modify fun s => { s with fuel := fuel - n }

def weight : RN.NF → Nat
  | .coeff q _ => 1 + (q.num.natAbs.log2 + q.den.log2) / 64
  | .cons _ _ _ a b _ => weight a + weight b

def multiply (x y : RN) : NM RN := do
  charge (weight x.nf * weight y.nf)
  return x.mul y

def plus (x y : RN) : NM RN := do
  charge (weight x.nf + weight y.nf)
  return x.add y

def minus (x y : RN) : NM RN := do
  charge (weight x.nf + weight y.nf)
  return x.sub y

def neg (x : RN) : NM RN := do
  charge (weight x.nf)
  return x.neg

def atom (e : Expr) (label : Label := .atom) : NM RN := do
  if let some r := (← get).vars[e]? then return r
  let r := RN.atom (← get).batch.vars.size e
  modify fun s => { s with batch.vars := s.batch.vars.push (e, label), vars := s.vars.insert e r }
  return r

def constrain (x y : RN) (h : Expr) : NM Unit := do
  charge (weight x.nf + weight y.nf)
  modify fun s => { s with batch.constraints := s.batch.constraints.push ⟨⟨x, y⟩, h⟩ }

/-! ### Numeric operations

For `Num` operations we assume matching types. The `raw` expression is
definitionally the expected operation applied to the raw arguments.
-/

namespace Num

def im (x : Num) : RN := x.im?.get!
def real (x : RN) : Num := ⟨x.raw, x, none⟩
def mkC (x y : RN) : Num := ⟨mkApp2 (mkConst ``Complex.mk) x.raw y.raw, x, some y⟩
def ofReal (x : RN) : Num := mkC x .zero

def ty (x : Num) : Ty := if x.im?.isSome then .cx else .real

def promote (t : Ty) (x : RN) : Num := if t == Ty.real then .real x else .ofReal x

def Re (z : Expr) := mkApp (mkConst ``Complex.re) z
def Im (z : Expr) := mkApp (mkConst ``Complex.im) z

/-- Given proof h of `raw = x.raw`. -/
def replace (x : Num) (raw h : Expr) : Num :=
  if let some i := x.im? then
    let re := x.re.replace (Re raw) (mkApp3 (mkConst ``re_congr) raw x.raw h)
    let im := i.replace (Im raw) (mkApp3 (mkConst ``im_congr) raw x.raw h)
    ⟨raw, re, some im⟩
  else real (x.re.replace raw h)

def numWeight (x : Num) : Nat :=
  weight x.re.nf + x.im?.elim 0 (fun i => weight i.nf)

def variableC (z : Expr) : NM Num := do return ⟨z, ← atom (Re z), some (← atom (Im z))⟩

/-- Add `x = y` (with proof `h`) to constraints. -/
def eqn (x y : Num) (h : Expr) : NM Unit := do
  if let some i := x.im? then
    constrain x.re y.re (mkApp3 (mkConst ``re_congr) x.raw y.raw h)
    constrain i y.im (mkApp3 (mkConst ``im_congr) x.raw y.raw h)
  else constrain x.re y.re h

def add (x y : Num) : NM Num := do
  let re ← plus x.re y.re
  if let some i := x.im? then
    return ⟨mkApp2 (mkConst ``cadd) x.raw y.raw, re, some (← plus i y.im)⟩
  return real re

def sub (x y : Num) : NM Num := do
  let re ← minus x.re y.re
  if let some i := x.im? then
    return ⟨mkApp2 (mkConst ``csub) x.raw y.raw, re, some (← minus i y.im)⟩
  return real re

def neg (x : Num) : NM Num := do
  let re ← VectorTactic.neg x.re
  if let some i := x.im? then
    return ⟨mkApp (mkConst ``cneg) x.raw, re, some (← VectorTactic.neg i)⟩
  return real re

def conj (x : Num) : NM Num := do
  return ⟨mkApp (mkConst ``VectorTactic.conj) x.raw, x.re, some (← VectorTactic.neg x.im)⟩

def mul (x y : Num) : NM Num := do
  let rr ← multiply x.re y.re
  if let some i := x.im? then
    let raw := mkApp2 (mkConst ``cmul) x.raw y.raw
    let r ← minus rr (← multiply i y.im)
    let s ← plus (← multiply x.re y.im) (← multiply i y.re)
    let re := r.replace (Re raw) (mkApp2 (mkConst ``Complex.mul_re) x.raw y.raw)
    let im := s.replace (Im raw) (mkApp2 (mkConst ``Complex.mul_im) x.raw y.raw)
    return ⟨raw, re, some im⟩
  return real rr

partial def power (x : Num) (n : Nat) : NM Num := do
  let t := x.ty
  let k := t.fieldPack
  let raw := mkApp3 (mkConst ``natPow) k x.raw (mkRawNatLit n)
  if n == 0 then
    return (promote t .one).replace raw (mkApp2 (mkConst ``pow_zero') k x.raw)
  if n == 1 then return x.replace raw (mkApp2 (mkConst ``pow_one') k x.raw)
  if n % 2 == 0 then
    let y ← power x (n / 2)
    let p := mkApp3 (mkConst ``pow_even) k x.raw (mkRawNatLit (n / 2))
    return (← mul y y).replace raw p
  else
    let y ← power x (n - 1)
    let p := mkApp3 (mkConst ``pow_odd) k x.raw (mkRawNatLit (n - 1))
    return (← mul y x).replace raw p

def invRaw (k raw : Expr) := mkApp2 (mkConst ``recip) k raw

/-- (interpreted normal form, proof that raw equals it) -/
def nf (x : Num) : Expr × Expr :=
  if let some i := x.im? then
    let e := mkApp2 (mkConst ``Complex.mk) x.re.nf.e i.nf.e
    (e, mkApp4 (mkConst ``Complex.ext) x.raw e x.re.proof i.proof)
  else (x.re.nf.e, x.re.proof)

/-- Reciprocal, reusing variables via first normalizing the operand. -/
def invAtom (x : Num) : NM (Num × Bool) := do
  let (e, h) := x.nf
  let k := x.ty.fieldPack
  let v := invRaw k e
  let replace (a : Num) :=
    a.replace (invRaw k x.raw) (mkApp4 (mkConst ``recip_congr) k x.raw e h)
  if x.im?.isSome then
    let cached := (← get).vars.contains (Re v)
    let re ← atom (Re v) (.inverse x false)
    let im ← atom (Im v) (.inverse x true)
    return (replace ⟨v, re, some im⟩, cached)
  else
    let cached := (← get).vars.contains v
    return (replace (real (← atom v (.inverse x false))), cached)

/-- Add a variable for `x*x⁻¹` to help keep inversion constraints low-degree. -/
def support (x y : Num) : NM Num := do
  let t ← x.mul y
  let u ←
    if x.im?.isSome then do
      let im := RN.zero.replace (Im t.raw) (mkApp (mkConst ``imag_supp) x.raw)
      pure ⟨t.raw, ← atom (Re t.raw) (.support x), some im⟩
    else pure (real (← atom t.raw (.support x)))
  eqn t u (mkApp2 (mkConst ``VectorTactic.refl) x.ty.fieldPack t.raw)
  return u

partial def inverse (x : Num) : NM Num := do
  charge x.numWeight
  let k := x.ty.fieldPack
  if let some i := x.im? then
    if i.constant? == some 0 then
      let h := mkApp2 (mkConst ``inv_real_part) x.raw (i.eq .zero)
      let z ← inverse (real x.re)
      return (ofReal z.re).replace (invRaw k x.raw) h
  else if x.re.constant?.isSome then
    return real x.re.invConst
  -- Cache the reciprocal of a polynomial and add regular-ring relations.
  let (y, cached) ← x.invAtom
  unless cached do
    let u ← x.support y
    eqn (← mul u x) x (mkApp2 (mkConst ``reg_inv₁) k x.raw)
    eqn (← mul u y) y (mkApp2 (mkConst ``reg_inv₂) k x.raw)
  return y

end Num

/-! ### Probe contexts

A *vector atom* is relative to the rules of normalization. For example,
an input variable may further split; in numeric spaces we reduce to the
standard basis (`1` in ℝ; `1`, `I` in ℂ); applications are allowed on
vector atoms modulo symmetry. See also the product rules below.

`K` stores a real linear functional on a known space. Usually it stores
a continuation telling us how the probe acts on any vector atom: i.e.,
given an atom, it produces the `RN` for the probe applied to the atom.
There are shortcuts for selecting a projection of a product (to avoid
splitting all components) and for expected terminal probes in numeric
spaces.
-/

inductive K where
  | full (probe : Expr) (run : Expr → NM RN)
  | left (probe : Expr) (k : K)
  | right (probe : Expr) (k : K)

def K.p : K → Expr
  | .full p _ | .left p _ | .right p _ => p

@[inline] def K.on (k : K) (t : Ty) (e : Expr) : Expr :=
  mkApp2 (t.c ``probe) k.p e

@[inline] def K.after (k : K) (a b : Ty) (f : Expr) : Expr :=
  mkApp5 (mkConst ``VectorTactic.after [a.u, b.u, 0]) a.space b.space Ty.real.space k.p f

def K.selectL (k : K) (a b : Ty) : K :=
  .left (k.after (.pair a b) a (a.c₂ b ``mLeft)) k

def K.selectR (k : K) (a b : Ty) : K :=
  .right (k.after (.pair a b) b (a.c₂ b ``mRight)) k

def K.zero (k : K) (t : Ty) : RN :=
  RN.zero.replace (k.on t (t.c ``zer)) (mkApp (t.c ``probe_zero) k.p)

/-- `h : x = y`. Given `r` proving the normalization for p(y), return that for p(x). -/
def K.pass (k : K) (t : Ty) (x y h : Expr) (r : RN) : RN :=
  r.replace (k.on t x) (mkApp4 (t.c ``probe_congr) k.p x y h)

def scalarId : K := .full (mkConst ``scalarProbe) (fun _ => throw m!"not scalar")

def K.scalar (k : K) (x : RN) : NM RN := do
  let .full p run := k | throw m!"not scalar"
  if p.isConstOf ``scalarProbe then return x
  if x.constant? == some 0 then
    return k.pass .real x.raw RN.zero.raw (x.eq .zero) (k.zero .real)
  let r ← multiply x (← run RN.one.raw)
  let probed := k.on .real x.raw
  return r.replace probed (mkApp2 (mkConst ``probe_scalar) p x.raw)

-- Terminal probes for ℂ.
def realPart : K := .full (mkConst ``reProbe) (fun _ => throw m!"not complex")
def imagPart : K := .full (mkConst ``imProbe) (fun _ => throw m!"not complex")

def K.complex (k : K) (x : Num) : NM RN := do
  let .full p run := k | throw m!"not complex"
  if p.isConstOf ``reProbe then return x.re
  if p.isConstOf ``imProbe then return x.im
  if x.re.constant? == some 0 && x.im.constant? == some 0 then
    let z := Ty.cx.c ``zer
    let h := mkApp4 (mkConst ``Complex.ext) x.raw z (x.re.eq .zero) (x.im.eq .zero)
    return k.pass .cx x.raw z h (k.zero .cx)
  let u ← multiply x.re (← run (mkConst ``cOne))
  let v ← multiply x.im (← run (mkConst ``Complex.I))
  return (← plus u v).replace (k.on .cx x.raw) (mkApp2 (mkConst ``probe_complex) p x.raw)

/-!
### How to split products

For performance we don't always blindly replace `z` by all its components:
this can be quite costly e.g. under nested applications. Instead we
sometimes change basis to keep `z` as a whole.

More precisely, call variables, applications in normal form (to a single
atom), and projections of neutrals, *neutral*. At product type we allow
atoms formed by injecting an atom from either side. Suppose there is a
non-numeric leaf (counting a function type as a leaf), and say the first is
on the left. We additionally allow neutral atoms — no need to split!
Instead, we *forbid* the atom `(z.1, 0)` (where z neutral of this product
type), normalizing it to `z - (0, z.2)`. This works because `z.1` is itself
a single atom by the rule (whereas `z.2` may require further splitting or
even be numeric). If the first such leaf is on the right, the rule is mirrored.
-/

partial def hasPivot (t : Ty) : NM Bool := do
  if t.numeric then return false
  let some (a, b) := t.pair? | return true
  if let some p := (← get).hasPivotCache[t]? then return p
  let p := (← hasPivot a) || (← hasPivot b)
  modify fun s => { s with hasPivotCache := s.hasPivotCache.insert t p }
  return p

abbrev Split := Ty → Expr → K → NM RN

/-- Split `(x,y)` against k, with `l, r` normalizing the components for any
contexts. When using both components, we form two continuations by injecting
on the respective side and implementing the pivot rule (which may require an
additional `split` on the opposite side). -/
def K.pair (split : Split) (k : K) (a b : Ty) (x y : Expr)
    (l r : K → NM RN) : NM RN := do
  match k with
  | .left _ kl => l kl
  | .right _ kr => r kr
  | .full p run =>
    let t := Ty.pair a b
    let pair := a.c₂ b ``pairMk
    let injL w := mkApp2 pair w (b.c ``zer)
    let injR w := mkApp2 pair (a.c ``zer) w
    let pL := k.after a t (a.c₂ b ``mInl)
    let pR := k.after b t (a.c₂ b ``mInr)
    let left := a.c₂ b ``VectorTactic.left
    let right := a.c₂ b ``VectorTactic.right
    let pivotL ← hasPivot a
    let pivotR := !pivotL && (← hasPivot b)
    let u ← l (.full pL fun w => do
      if pivotL && w.isApp && w.appFn! == left then
        let z := w.appArg!
        let v ← minus (← run z) (← split b (mkApp right z) (.full pR (run ∘ injR)))
        return v.replace (k.on t (injL w)) (mkApp2 (a.c₂ b ``pivot_left) p z)
      run (injL w))
    let v ← r (.full pR fun w => do
      if pivotR && w.isApp && w.appFn! == right then
        let z := w.appArg!
        let v ← minus (← run z) (← split a (mkApp left z) (.full pL (run ∘ injL)))
        return v.replace (k.on t (injR w)) (mkApp2 (a.c₂ b ``pivot_right) p z)
      run (injR w))
    return (← plus u v).replace (k.on t (mkApp2 pair x y))
      (mkApp3 (a.c₂ b ``probe_pair) p x y)

/-- Normalize a neutral against any probe context (taking it as given
that running the context on atoms will terminate). Recursion via `K.pair`
is on smaller types. -/
partial def split (t : Ty) (x : Expr) (k : K) : NM RN := do
  charge
  if t == Ty.real then return ← k.scalar (← atom x)
  if t == Ty.cx then return ← k.complex (← Num.variableC x)
  if let .full _ run := k then
    if ← hasPivot t then return ← run x
  let some (a, b) := t.pair? | throw m!"cannot split"
  let l := mkApp (a.c₂ b ``left) x
  let r := mkApp (a.c₂ b ``right) x
  k.pair split a b l r (split a l) (split b r)

/-!
### Evaluation

We pass recursive calls as parameters. For termination, imagine inducting
on input nodes. For each node, we can normalize in any terminating probe
context: the contexts passed to recursive calls are terminating by the
induction hypothesis and termination of splitting. For numeric nodes we
first have a direct normalizer producing a `Num` (also for the inverse).
Of course evaluation may also give up, e.g. on exceeding heuristic cost limits.
-/

-- Use traversal order (not an ordering based on the hash, which may be
-- sensitive to internal names).
def rank (x : Expr) : NM Nat := do
  if let some i := (← get).order[x]? then return i
  let n := (← get).order.size
  modify fun s => { s with order := s.order.insert x n }
  return n

/-- Application to expanded atoms. Applies any symmetry, then splits. -/
def apAtom (a b : Ty) (f y : Expr) (k : K) : NM RN := do
  let ap := a.c₂ b ``ap
  let z := mkApp2 ap f y
  if f.isAppOfArity ``VectorTactic.ap 4 then
    -- f = B x
    let big := f.appFn!
    if let some s := (← read).symm[big.appArg!]? then
      let x := f.appArg!
      let h := mkApp2 s.proof x y
      if s.skew && x == y then
        let h₀ := mkApp2 (b.c ``zero_of_skew) z h
        return k.pass b z (b.c ``zer) h₀ (k.zero b)
      if (← rank x) > (← rank y) then
        let w := mkApp2 ap (mkApp big y) x
        let r ← split b w k
        if s.skew then
          return (← neg r).replace (k.on b z) (mkApp4 (b.c ``probe_neg_congr) k.p z w h)
        else
          return k.pass b z w h r
  split b z k

abbrev Eval := Nat → K → NM RN
abbrev EvalScalar := Nat → NM Num

def app (eval : Eval) (k : K) (b : Ty) (f x : Nat) : NM RN := do
  let nx := (← read).nodes[x]!
  let a := nx.ty
  let pf := k.after (.arrow a b) b (mkApp (a.c₂ b ``apL) nx.raw)
  eval f (.full pf fun atomF =>
    let px := k.after a b (mkApp (a.c₂ b ``apR) atomF)
    eval x (.full px fun atomX => apAtom a b atomF atomX k))

def proj (eval : Eval) (k : K) (left : Bool) (x : Nat) : NM RN := do
  let some (a, b) := (← read).nodes[x]!.ty.pair? | throw m!"not pair"
  eval x (if left then k.selectL a b else k.selectR a b)

/-- Probe proof of linearity also covers nsmul/zsmul. -/
def smul (k : K) (n : Node) (mode : SmulMode)
    (x : RN) (y : Expr) (ry : RN) : NM RN := do
  let r ← multiply x ry
  let (lemmaName, s) := match mode with
    | .plain => (``probe_smul, x.raw)
    | .nat v => (``probe_nsmul, v)
    | .int v => (``probe_zsmul, v)
  return r.replace (k.on n.ty n.raw) (mkApp3 (n.ty.c lemmaName) k.p s y)

-- Push inversion through products, etc. before introducing new variables.
def invOp (evalNum inv : EvalScalar) (i : Nat) : NM Num := do
  let es := (← read).nodes
  let n := es[i]!
  let k := n.ty.fieldPack
  let raw := Num.invRaw k n.raw
  match n.op with
  | .neg x =>
    return (← Num.neg (← inv x)).replace raw (mkApp2 (mkConst ``inv_neg) k es[x]!.raw)
  | .inv x =>
    return (← evalNum x).replace raw (mkApp2 (mkConst ``inv_inv) k es[x]!.raw)
  | .mul x y =>
    let r ← Num.mul (← inv x) (← inv y)
    return r.replace raw (mkApp3 (mkConst ``inv_mul) k es[x]!.raw es[y]!.raw)
  | .div x y =>
    let r ← Num.mul (← evalNum y) (← inv x)
    return r.replace raw (mkApp3 (mkConst ``inv_div) k es[x]!.raw es[y]!.raw)
  | .pow x m =>
    let r ← Num.power (← inv x) m
    return r.replace raw (mkApp3 (mkConst ``inv_pow) k es[x]!.raw (mkRawNatLit m))
  | .conj x =>
    return (← (← inv x).conj).replace raw (mkApp (mkConst ``inv_conj) es[x]!.raw)
  | .ofReal x =>
    return (Num.ofReal (← inv x).re).replace raw (mkApp (mkConst ``inv_ofReal) es[x]!.raw)
  | _ => Num.inverse (← evalNum i)

def vecOp (eval : Eval) (evalNum : EvalScalar) (k : K) (n : Node) : NM RN := do
  let t := n.ty
  let es := (← read).nodes
  let replace (r : RN) (h : Expr) := r.replace (k.on t n.raw) h
  match n.op with
  | .zero => return k.zero t
  | .atom => split t n.raw k
  | .neg x =>
    return replace (← neg (← eval x k)) (mkApp2 (t.c ``probe_neg) k.p es[x]!.raw)
  | .add x y =>
    let r ← plus (← eval x k) (← eval y k)
    return replace r (mkApp3 (t.c ``probe_add) k.p es[x]!.raw es[y]!.raw)
  | .sub x y =>
    let r ← minus (← eval x k) (← eval y k)
    return replace r (mkApp3 (t.c ``probe_sub) k.p es[x]!.raw es[y]!.raw)
  | .smul x y m => smul k n m (← evalNum x).re es[y]!.raw (← eval y k)
  | .ap f x => app eval k t f x
  | .left x => proj eval k true x
  | .right x => proj eval k false x
  | .pair x y =>
    k.pair split es[x]!.ty es[y]!.ty es[x]!.raw es[y]!.raw (eval x) (eval y)
  | _ => throw m!"unexpected scalar"

def scalarOp (eval : Eval) (evalNum inv : EvalScalar) (n : Node) : NM Num := do
  match n.op with
  | .zero => return .promote n.ty .zero
  | .num m => return .promote n.ty (.natLit m)
  | .castNat m => return .real (.natCast m)
  | .castInt i => return .real (.intCast i)
  | .neg x => (← evalNum x).neg
  | .add x y => (← evalNum x).add (← evalNum y)
  | .sub x y => (← evalNum x).sub (← evalNum y)
  | .mul x y => (← evalNum x).mul (← evalNum y)
  | .pow x m => (← evalNum x).power m
  | .inv x => inv x
  | .div x y =>
    let a ← evalNum x
    let r ← a.mul (← inv y)
    let p := mkApp3 (mkConst ``div_eq) n.ty.fieldPack a.raw (← read).nodes[y]!.raw
    return r.replace n.raw p
  | .re x => return .real (← evalNum x).re
  | .im x => return .real (← evalNum x).im
  | .ofReal x => return .ofReal (← evalNum x).re
  | .mkC x y => return .mkC (← evalNum x).re (← evalNum y).re
  | .I => return .mkC .zero .one
  | .conj x => (← evalNum x).conj
  | .innerC x y =>
    return .real (← (← evalNum y).mul (← (← evalNum x).conj)).re
  | .normSq x =>
    let a ← evalNum x
    return .real (← plus (← multiply a.re a.re) (← multiply a.im a.im))
  | _ =>
    if n.ty == Ty.real then
      return .real (← vecOp eval evalNum scalarId n)
    return ⟨n.raw, ← vecOp eval evalNum realPart n, some (← vecOp eval evalNum imagPart n)⟩

mutual

/-- Evaluate a node against k. -/
partial def eval (i : Nat) (k : K) : NM RN := do
  charge
  let n := (← read).nodes[i]!
  if n.ty == Ty.real then k.scalar (← evalNum i).re
  else if n.ty == Ty.cx then k.complex (← evalNum i)
  else vecOp eval evalNum k n

/-- Evaluate a numeric node. -/
partial def evalNum (i : Nat) : NM Num := do
  if let some r := (← get).scalarCache[i]? then return r
  let r ← scalarOp eval evalNum inv (← read).nodes[i]!
  modify fun s => { s with scalarCache := s.scalarCache.insert i r }
  return r

/-- Evaluate the inverse of a numeric node. -/
partial def inv (i : Nat) : NM Num := do
  if let some r := (← get).invCache[i]? then return r
  let r ← invOp evalNum inv i
  modify fun s => { s with invCache := s.invCache.insert i r }
  return r

end

/-! ### Solver interface

Each product component of the goal is proved separately; components with
the same type are normalized together (sharing atoms and hypotheses).
-/

def tester (t : Ty) : K :=
  if t == Ty.real then scalarId
  else
    let p := mkBVar 0
    .full p fun x => atom (mkApp2 (t.c ``probe) p x)

abbrev Components := Array (Ty × K)

/-- Test one goal with a family of probes: one per component, indexing
each by that component's type. The component type matters because we'll
eventually quantify over all linear functionals on it (using bvar 0),
except ℝ where we just use the identity. -/
partial def components (t : Ty) (prefixK : K → K := id) (acc : Components := #[]) :
    Except MessageData Components := do
  if acc.size ≥ 256 then throw m!"too many product components"
  if let some (a, b) := t.pair? then
    let left ← components a (fun k => prefixK (k.selectL a b)) acc
    components b (fun k => prefixK (k.selectR a b)) left
  else if t == Ty.cx then
    return (acc.push (.real, prefixK realPart)).push (.real, prefixK imagPart)
  else
    return acc.push (t, prefixK (tester t))

def hypothesis (t : Ty) (h : Ground) : NM Unit := do
  let a := (← read).nodes[h.lhs]!
  let b := (← read).nodes[h.rhs]!
  if h.ne then
    unless a.ty.numeric do throw m!"expected scalar disequality"
    let k := a.ty.fieldPack
    let one := Num.promote a.ty .one
    let x ← evalNum h.lhs
    let y ← evalNum h.rhs
    if let .zero := b.op then
      Num.eqn (← Num.mul x (← inv h.lhs)) one
        (mkApp3 (mkConst ``nz_inv) k a.raw h.proof)
      return
    if let .zero := a.op then
      Num.eqn (← Num.mul y (← inv h.rhs)) one
        (mkApp3 (mkConst ``nz_inv') k b.raw h.proof)
      return
    let z ← Num.sub x y
    Num.eqn (← Num.mul z (← Num.inverse z)) one
      (mkApp4 (mkConst ``inv_of_ne) k a.raw b.raw h.proof)
  else if a.ty.numeric then
    Num.eqn (← evalNum h.lhs) (← evalNum h.rhs) h.proof
  else
    for (u, k) in ← components a.ty do
      if u == t || u == Ty.real then
        constrain (← eval h.lhs k) (← eval h.rhs k)
          (mkApp4 (a.ty.c ``probe_congr) k.p a.raw b.raw h.proof)

def group (plist : Components) (t : Ty) : NM Batch := do
  let (l, r) := (← read).goal
  let mut goals := #[]
  for (u, k) in plist do
    if t == u then
      let x ← eval l k
      let y ← eval r k
      charge (weight x.nf + weight y.nf)
      goals := goals.push ⟨x, y⟩
  for h in (← read).hyps do hypothesis t h
  return { (← get).batch with goals }

abbrev Answers := Std.HashMap Ty (List Expr)

-- Consume solver proofs in the same order, for each type.
partial def assemble (t : Ty) (x y : Expr) : StateM Answers Expr := do
  if let some (a, b) := t.pair? then
    let l := a.c₂ b ``left
    let r := a.c₂ b ``right
    let hl ← assemble a (mkApp l x) (mkApp l y)
    let hr ← assemble b (mkApp r x) (mkApp r y)
    return mkApp4 (a.c₂ b ``pair_ext) x y hl hr
  if t == Ty.cx then
    let h ← assemble .real (Num.Re x) (Num.Re y)
    let g ← assemble .real (Num.Im x) (Num.Im y)
    return mkApp4 (mkConst ``Complex.ext) x y h g
  let remain := (← get)[t]!
  modify fun m => m.insert t remain.tail
  let h := remain.head!
  if t == Ty.real then return h
  else
    let proof := mkLambda `probe .default (t.c ``Probe) h
    return mkApp3 (t.c ``test) x y proof

/-- Prove the goal given a solver producing proofs for each batch. -/
def Problem.run (p : Problem) (solver : Solver) : Except MessageData Expr := do
  let x := p.nodes[p.goal.1]!
  let y := p.nodes[p.goal.2]!
  let plist ← components x.ty
  let mut answers : Answers := {}
  for (t, _) in plist do
    if !answers.contains t then
      let (batch, _) ← group plist t p {}
      let proofs ← solver batch
      answers := answers.insert t proofs.toList
  return (assemble x.ty x.raw y.raw answers).1

end OAI.MathematicalPhysics.NewtonianGravity.VectorTactic

/-!
## Gröbner basis backend for `vector`

For each batch of scalar identities, first try solving immediately by
polynomial normalization. If that fails, try ideal membership for the goals
modulo all constraints (hypotheses and relations for inverses). We use a
simple form of Buchberger's algorithm. From this we only need *certificates*
(explicit linear combinations). We check them with the polynomial normalizer
to construct the final proofs.

As usual for such problems, the costs (of search or of certificates) can vary
considerably, and we don't guarantee completeness. We use some heuristic caps
to try to fail faster when the problems are too hard.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.GB

open Lean
open OAI.MathematicalPhysics.NewtonianGravity.Est (RN)

abbrev Exps := List (Nat × Nat) -- (variable index, exponent); largest index first

structure Mon where
  exps : Exps
  degree : Nat

def mon (xs : Exps) : Mon := ⟨xs, xs.foldl (· + ·.2) 0⟩

-- Graded reverse lexicographic order (earlier variables greater)
def Mon.cmp (x y : Mon) : Ordering :=
  match compare x.degree y.degree with
  | .eq => List.compareLex (fun a b => (compare a.1 b.1).then (compare a.2 b.2)) y.exps x.exps
  | o => o

partial def mergeExps (f : Nat → Nat → Nat) (xs ys : Exps) : Exps :=
  match xs, ys with
  | [], _ => ys
  | _, [] => xs
  | x :: xs', y :: ys' =>
    match compare x.1 y.1 with
    | .gt => x :: mergeExps f xs' ys
    | .lt => y :: mergeExps f xs ys'
    | .eq => (x.1, f x.2 y.2) :: mergeExps f xs' ys'

def Mon.lcm (x y : Mon) : Mon := mon (mergeExps max x.exps y.exps)

def Mon.mul (x y : Mon) : Mon :=
  ⟨mergeExps (· + ·) x.exps y.exps, x.degree + y.degree⟩

def subExps (xs ys : Exps) : Option Exps := do
  match ys, xs with
  | [], _ => return xs
  | _ :: _, [] => none
  | y :: ys', x :: xs' =>
    match compare x.1 y.1 with
    | .lt => none
    | .gt => return x :: (← subExps xs' ys)
    | .eq =>
      match compare x.2 y.2 with
      | .lt => none
      | .eq => subExps xs' ys'
      | .gt => return (x.1, x.2 - y.2) :: (← subExps xs' ys')

def Mon.div? (x y : Mon) : Option Mon := do
  guard (y.degree ≤ x.degree)
  return ⟨← subExps x.exps y.exps, x.degree - y.degree⟩

structure Term where
  m : Mon
  c : Rat

def Term.mul (x y : Term) : Term :=
  ⟨x.m.mul y.m, x.c * y.c⟩

def const (c : Rat) : Term := ⟨mon [], c⟩

abbrev Poly := List Term -- greatest monomial first

partial def add (p q : Poly) (rev : Poly := []) : Poly :=
  match p, q with
  | [], _ => rev.reverseAux q
  | _, [] => rev.reverseAux p
  | x :: xs, y :: ys =>
    match x.m.cmp y.m with
    | .gt => add xs q (x :: rev)
    | .lt => add p ys (y :: rev)
    | .eq =>
      let s := x.c + y.c
      add xs ys (if s == 0 then rev else ⟨x.m, s⟩ :: rev)

def ofRN (x : RN) : Poly :=
  (x.monomials.map fun (c, v) => Term.mk (mon v.reverse) c).mergeSort
    (fun x y => x.m.cmp y.m != .lt)

/-! ### Buchberger

We maintain a queue of pending work. After adding a row we *retire* any
old rows whose leading monomial is divisible by its leading monomial
(and enqueue the retired ones for reduction again). S-polynomials are
formed for all pairs of active rows (unless coprime). Goals are reduced
incrementally, to detect success as soon as possible.

Each reduction keeps a flat trace, expressing the result as a sum
of multiples of older rows (or input constraints), plus the goal itself
in the case of a goal reduction. We can later run this backwards
for the goals to produce certificates in terms of the inputs.
-/

abbrev Trace := List (Nat × Term)
abbrev GM := StateT Nat (Except MessageData)

@[inline] def charge (n : Nat) : GM Unit := do
  if (← get) < n then throw m!"Gröbner search or certificate too large"
  modify (· - n)

def Term.weight (x : Term) : Nat :=
  1 + (x.c.num.natAbs.log2 + x.c.den.log2) / 64

def weight (p : Poly) : Nat :=
  p.foldl (fun n x => n + x.weight) 0

def mulAdd (x : Term) (p q : Poly) : GM Poly := do
  if p.isEmpty then return q
  charge (x.weight * weight p + weight q)
  return add (p.map x.mul) q

structure Row where
  id : Nat
  lead : Mon
  tail : Poly -- monic, leading term implicit

def divider? (x : Term) (basis : List Row) : Option (Row × Term) :=
  basis.findSome? fun r =>
    (x.m.div? r.lead).map fun q => (r, ⟨q, -x.c⟩)

partial def reduce (basis : List Row) (p : Poly) (tr : Trace) (rev : Poly := []) :
    GM (Poly × Trace) := do
  match p with
  | [] => return (rev.reverse, tr)
  | x :: xs =>
    charge (x.weight + basis.length)
    match divider? x basis with
    | none => reduce basis xs tr (x :: rev)
    | some (r, y) =>
      reduce basis (← mulAdd y r.tail xs) ((r.id, y) :: tr) rev

inductive Work where
  | direct (id : Nat) (lead : Term) (tail : Poly)
  | pair (lcm : Mon) (r s : Row)

def Work.mon : Work → Mon
  | .direct _ t _ => t.m
  | .pair m .. => m

def workLe (x y : Work) : Bool := x.mon.cmp y.mon != .gt

def Work.make : Work → GM (Poly × Trace)
  | .direct i x xs => return (x :: xs, [(i, const 1)])
  | .pair m r s => do
    let some a := m.div? r.lead | throw m!"bad lcm"
    let some b := m.div? s.lead | throw m!"bad lcm"
    let x := Term.mk a 1
    let y := Term.mk b (-1)
    return (← mulAdd x r.tail (← mulAdd y s.tail []), [(r.id, x), (s.id, y)])

def workPair? (r s : Row) : Option Work :=
  let m := r.lead.lcm s.lead
  if m.degree == r.lead.degree + s.lead.degree then none
  else some (.pair m r s)

structure Result where
  -- tr[i] records construction of row i; empty for the initial segment of inputs
  tr : Array Trace
  goals : Array (Poly × Trace)

def Result.done (d : Result) : Bool := d.goals.all (·.1.isEmpty)

def makeMonic (lead : Term) (tail : Poly) (tr : Trace) : GM (Poly × Trace) := do
  if lead.c == 1 then return (tail, tr)
  let f := const lead.c⁻¹
  charge (f.weight * tr.foldl (fun n t => n + t.2.weight) 0)
  return (← mulAdd f tail [], tr.map (fun (i, x) => (i, f.mul x)))

def updateQueue (queue : List Work) (retired active : List Row) (r : Row) : List Work :=
  let filtered :=
    if retired.isEmpty then queue
    else
      let set := Std.HashSet.ofList (retired.map (·.id))
      queue.filter fun
        | .pair _ a b => !(set.contains a.id || set.contains b.id)
        | _ => true
  let old := retired.map fun s => Work.direct s.id ⟨s.lead, 1⟩ s.tail
  let new := active.filterMap (workPair? r)
  filtered.merge ((old ++ new).mergeSort workLe) workLe

def updateGoal (basis : List Row) (m : Mon) (g : Poly × Trace) : GM (Poly × Trace) := do
  charge (1 + g.1.length)
  if g.1.any (fun t => (t.m.div? m).isSome) then reduce basis g.1 g.2
  else return g

partial def loop (queue : List Work) (basis : List Row) (d : Result) : GM Result := do
  let w :: rest := queue | return d
  charge 1
  let (p₀, tr₀) ← w.make
  let (p, tr) ← reduce basis p₀ tr₀
  match p with
  | [] => loop rest basis d
  | x :: xs =>
    charge (basis.length * 3)
    let (tail, tr) ← makeMonic x xs tr
    let r := { id := d.tr.size, lead := x.m, tail }
    let (old, active) := basis.partition fun s => (s.lead.div? x.m).isSome
    let basis := r :: active
    let goals ← d.goals.mapM (updateGoal basis x.m)
    let d := Result.mk (d.tr.push tr) goals
    if d.done then return d
    charge rest.length
    loop (updateQueue rest old active r) basis d

def search (inputs goals : Array RN) : GM Result :=
  let queue := inputs.mapIdx fun i x => match ofRN x with
    | [] => none
    | h :: t => some (.direct i h t)
  loop (queue.toList.reduceOption.mergeSort workLe) []
    ⟨Array.replicate inputs.size [], goals.map (fun g => (ofRN g, []))⟩

/-! ### Certificate generation and checking -/

def propagate (x : Poly) (tr : Trace) (coeffs : Array Poly) : GM (Array Poly) :=
  if x.isEmpty then pure coeffs
  else tr.foldlM (fun cs (i, t) => cs.modifyM i (mulAdd t x)) coeffs

def certificate (d : Result) (inputCount : Nat) (goalTrace : Trace) : GM (Array Poly) := do
  let mut coeffs ← propagate [const (-1)] goalTrace (Array.replicate d.tr.size [])
  for k in [:d.tr.size - inputCount] do
    coeffs ← propagate coeffs.back! d.tr[d.tr.size - k - 1]! coeffs.pop
  return coeffs

-- Balanced addition of a nonempty array.
partial def sum {α : Type} [Inhabited α] (xs : Array α) (f : α → α → GM α)
    (i : Nat := 0) (j : Nat := xs.size) : GM α := do
  if i + 1 ≥ j then return xs[i]!
  let k := (i + j) / 2
  f (← sum xs f i k) (← sum xs f k j)

def rnCost (x : RN) : Nat := VectorTactic.weight x.nf

def termRN (vars : Array RN) (t : Term) : GM RN := do
  let mut x := RN.rat t.c
  for (i, d) in t.m.exps.reverse do
    charge (4 * (1 + d.log2))
    x := x.mul (if d == 1 then vars[i]! else vars[i]!.pow d)
  return x

def rnAdd (x y : RN) : GM RN := do
  charge (4 * (rnCost x + rnCost y))
  return x.add y

-- Nonzero polynomial coefficient of an input constraint. Only the computed
-- normal form is needed; how we arrived at that coefficient doesn't matter.
def coeffRN (vars : Array RN) (p : Poly) : GM RN := do
  let x ← sum (← p.toArray.mapM (termRN vars)) rnAdd
  return ⟨x.nf.e, x.nf, mkApp (mkConst ``Est.RingCert.refl) x.nf.e⟩

structure ZeroCert where
  val : RN
  proof : Expr -- val.raw = 0
deriving Inhabited

def inputCert (c : Constraint) : ZeroCert :=
  ⟨c.x.sub c.y, mkApp3 (mkConst ``mk_zero) c.x.raw c.y.raw c.proof⟩

def addCert (a b : ZeroCert) : GM ZeroCert := do
  let h := mkApp4 (mkConst ``add_cert) a.val.raw b.val.raw a.proof b.proof
  return ⟨← rnAdd a.val b.val, h⟩

def scaleCert (x : RN) (a : ZeroCert) : GM ZeroCert := do
  if x.constant? == some 1 then return a
  let size := rnCost x * rnCost a.val
  if size > 16000 then throw m!"certificate too large"
  charge (4 * size)
  let h := mkApp3 (mkConst ``mul_cert) x.raw a.val.raw a.proof
  return ⟨x.mul a.val, h⟩

def goalProof (g : Equation) (diff : RN) (vars : Array RN) (inputs : Array ZeroCert)
    (coeffs : Array Poly) : GM Expr := do
  let mut terms := #[]
  for a in inputs, p in coeffs do
    if !p.isEmpty then terms := terms.push (← scaleCert (← coeffRN vars p) a)
  if terms.isEmpty then throw m!"empty certificate"
  let c ← sum terms addCert
  unless diff.same c.val do throw m!"certificate check failed"
  return mkApp5 (mkConst ``finish_cert) g.x.raw g.y.raw c.val.raw c.proof (diff.eq c.val)

/-! ### Diagnostics -/

def shortNat (n : Nat) : String := if n.log2 > 256 then "…" else s!"{n}"

def termMsg (x : Term) : String :=
  let c := if x.weight > 4 then "…" else s!"{x.c}"
  x.m.exps.foldl (init := c) fun acc (i, d) =>
    acc ++ s!" X{i}" ++ if d == 1 then "" else s!"^{shortNat d}"

def polyMsg (p : Poly) : String :=
  if p.isEmpty then "0" else
  String.intercalate " + " ((p.take 24).map termMsg) ++ if p.length > 24 then " + …" else ""

def atomMsg (e : Expr) (depth : Nat := 8) : MessageData :=
  match depth with
  | 0 => "…"
  | depth + 1 =>
    let msg := (atomMsg · depth)
    match_expr e with
    | ap _ _ f x => m!"({msg f} {msg x})"
    | pairMk _ _ a b => m!"({msg a}, {msg b})"
    | left _ _ x => m!"fst({msg x})"
    | right _ _ x => m!"snd({msg x})"
    | Complex.re x => m!"re({msg x})"
    | Complex.im x => m!"im({msg x})"
    | probe _ _ x => m!"probe({msg x})"
    | zer _ => "0"
    | cOne => "1"
    | Est.RingCert.one => "1"
    | inn _ _ _ => "inner"
    | natCast x => m!"cast({msg x})"
    | intCast x => m!"cast({msg x})"
    | _ => if e.hasLooseBVars then "…" else .ofExpr e

def numMsg (x : Num) : String :=
  let r := polyMsg (ofRN x.re)
  if let some i := x.im? then "(" ++ r ++ "; " ++ polyMsg (ofRN i) ++ ")"
  else r

def varMsg : Expr × Label → MessageData
  | (e, .atom) => atomMsg e
  | (_, .inverse x imag) =>
    let field := if x.im?.isNone then "" else if imag then ".im" else ".re"
    m!"inv({numMsg x}){field}"
  | (_, .support x) => m!"supp({numMsg x})"

def failureMsg (b : Batch) (rem : Poly) : MessageData :=
  let vars := (b.vars.extract 0 24).mapIdx fun i v => m!"\nX{i}: {varMsg v}"
  let more := if b.vars.size > 24 then "\n…" else ""
  m!"vector: unsolved; remainder (for some goal component)\n{polyMsg rem}" ++
    MessageData.joinSep vars.toList "" ++ more

/-! ### Putting it together -/

def main (b : Batch) : GM (Array Expr) := do
  if b.goals.all (fun g => g.x.same g.y) then
    return b.goals.map fun g => g.x.eq g.y
  let inputs := b.constraints.map inputCert
  let goals := b.goals.map fun g => g.x.sub g.y
  let d ← search (inputs.map (·.val)) goals
  for (rem, _) in d.goals do
    if !rem.isEmpty then throw (failureMsg b rem)
  let vars := b.vars.mapIdx fun i v => RN.atom i v.1
  b.goals.mapIdxM fun i g => do
    if g.x.same g.y then return g.x.eq g.y
    goalProof g goals[i]! vars inputs (← certificate d inputs.size d.goals[i]!.2)

def solver : Solver := fun b => (main b).run' 500000

end OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.GB

end

public meta section

namespace OAI.MathematicalPhysics.NewtonianGravity.VectorTactic

open Lean Elab Tactic

/--
Equation solver in normed ℝ-spaces. Supports real and complex field operations
(incl. real/imaginary parts), vector operations, products, CLM application over ℝ,
real inner products. Optional explicit hypotheses (e.g. scalar equations, equations
in the same space, skew-symmetry of a bilinear atom, scalar nonvanishing). See
module doc for `OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector` for usage, details and restrictions.
-/
syntax &"vector" (ppSpace "[" term,* "]")? : tactic

/-- Like `vector`, but tries to merge atoms by defeq on any with the same head. -/
syntax &"vector!" (ppSpace "[" term,* "]")? : tactic

private def solveTactic (bang : Bool)
    (hs : Option (Syntax.TSepArray `term ",")) : TacticM Unit :=
  closeMainGoalUsing `vector fun type _ => do
    let hyps ← match hs with
      | some args => args.getElems.mapM fun arg => elabTerm arg none
      | none => pure #[]
    let hyps ← hyps.mapM instantiateMVars
    let type ← instantiateMVars type
    let target ← instantiateMVars (← Meta.whnf type)
    let p ← Meta.withNewMCtxDepth (parse target hyps bang)
    match p.run GB.solver with
    | .ok proof => pure (Meta.mkExpectedPropHint proof type)
    | .error msg => throwError msg

elab_rules : tactic
  | `(tactic| vector $[[$hs,*]]?) => solveTactic false hs

elab_rules : tactic
  | `(tactic| vector! $[[$hs,*]]?) => solveTactic true hs

end OAI.MathematicalPhysics.NewtonianGravity.VectorTactic
