module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Lemmas

/-!
# Tensor polynomial identities

`tensor_ring` is for component calculations, such as the contractions and curvature
identities used in the manuscript. Expand or differentiate definitions first as needed;
the input should be a **scalar** equality with ordinary ring operations and sums.

## Usage

* `tensor_ring` or `tensor_ring [lemmas]` in a field K of characteristic zero.
* `tensor_ring over F` or `tensor_ring over F [lemmas]` in a commutative algebra K
  over a field F of characteristic zero (no division in K).
* `tensor_ring!` also tries normalizing reducible definitions and instances throughout.
* Types K, F and summed index types should be small (`Type`).

Supported syntax:

* `+ - *`, numerals, literal nat powers up to 12, `•` by a K scalar as multiplication.
* In default (field) mode: `x / y` as `x * y⁻¹`; `y⁻¹` evaluated for numeral `y` and
  otherwise treated as an atom.
* With `over F`: e.g. `algebraMap F K (1/2)` or (for F distinct from K)
  `(1/2 : F) • x`. Coefficient should be a numeral (nonnegative), inverse thereof,
  or quotient of numerals.
* `∑ i, ...` over finite types; domains and their instances must not depend on prior
  bound indices. Sums commute and distribute. In particular the order of summation,
  naming of dummy indices and factor order don't normally matter.
* `if i = j then 1 else 0` as Kronecker delta. Use consistent `DecidableEq` instances.
  Simplifies diagonal and eliminates summed dummy indices; not e.g. external-index
  delta chains or idempotence in general.
* A sum over an unused index multiplies by the cardinality (for `Fin n`: cast `n` if
  variable, numeral if concrete literal `n`). Input Nat-casts are just atoms, no
  `push_cast` or numeral recognition within such casts.

Rules (optional):

* **Symmetry**: `∀ i j ..., atom = atom` or `∀ i j ..., atom = -atom`
  expressing a signed permutation symmetry of an atomic factor (tensor component).
  The tactic canonicalizes modulo these symmetries and detects cancellation from
  antisymmetry. Each parameter should occur on both sides. Use general symmetries
  (so each forward-rewrite orbit is strongly connected).
* **Reduction**: if the lhs starts with a sum or product, a rule is instead a
  left-to-right contraction rewrite. Form: `∀ params, ∑ i, ... ∑ j, product = rhs`
  with one or more atomic factors on the left combined by `*`; also allows no sum for
  at least two factors. All params and summed indices must occur. The rhs will be
  expanded. Typical example: contraction between metric and inverse metric.
* Matching is syntactic, first-order: use exactly the same syntax for atoms (including
  implicit arguments such as types and instances), sum index types, etc. Symmetries
  rewrite whole atomic factors (so e.g. for differentiated tensors one may need to
  supply symmetries lifted to the differentiated tensors). Reduction matches factors
  modulo symmetries, requiring no contracted index occurs elsewhere. Reductions and
  delta elimination apply greedily, before canonicalizing. As usual with rewrite rules,
  beware of overlapping reductions (or interactions with symmetry cancellation)
  and loops: this is not a decision procedure modulo arbitrary rules.
* Rules are terms; supply all arguments other than the parameters to be matched,
  and use explicit `@` if needed to leave implicit parameters. No metavariables
  (in rules or goal).

As with other syntax-based tactics, use standard notation and coherent instances.
The tactic constructs proof terms directly assuming the parsed operations are the
usual ones (e.g. homogeneous field operations, canonical self-algebra); misuse
may result in kernel errors. Use on ordinary lemmas (not e.g. terms involving
recursive calls). Preprocessing includes beta/eta and zeta (not zeta-delta);
bang mode additionally attempts unfolding reducible definitions and resynthesizing
defeq instances for implicit arguments.

If the identity doesn't reduce to zero, reports some noncancelled monomials.
For very large identities consider working in stages: expanding too much, or
pathological symmetry or pattern search, can be expensive. There are guards,
including 2048 leaves at distribution steps, 256 variants per factor and 64
successive reductions, in addition to ordinary resource limits. Use well-behaved
rules and keep expressions reasonably small; as usual some inputs can result in
large terms, timeout or stack overflow.

```lean
variable {I : Type} [Fintype I] (A B : I → I → ℝ)

example (skew : ∀ i j, A i j = -A j i) (sym : ∀ i j, B i j = B j i) :
    ∑ i, ∑ j, A i j * B j i = 0 := by
  tensor_ring [skew, sym]

example [DecidableEq I] (v : I → ℝ)
    (inv : ∀ i j, ∑ k, A i k * B k j = if i = j then 1 else 0)
    (i : I) : ∑ k, A i k * (∑ j, B k j * v j) = v i := by
  tensor_ring [inv]
```

## Implementation outline

* `expandExpr`: distribute into monomials. A monomial (`Mono`) is a rational
  coefficient and a sum over a tuple of indices of a product of atomic factors.
* `permute`: key step for proofs about monomials. Reindexes sums and reorders and
  rewrites factors up to sign. Works on binary trees (recursively `partition` and
  apply simple AC lemmas); tuple permutations use explicit projections.
* `canonLeaf`: canonical form search for a monomial modulo renaming of dummy
  indices, factor permutation and signed symmetries. Picks lexicographically
  least sequence (in an internal ordering); uses BFS with duplicate pruning,
  heuristics for traversal order, and sign tracking to detect cancellation.
* `step` and `polyNorm`: reductions (including `contract`) followed by
  canonicalization, on each monomial. Cancellation proof if the polynomial
  vanishes, grouping equal monomials via recursive `partition`.
* Input and rule parsing, tactic.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

meta section

open Lean Meta

section

/-- Definitional preprocessing ahead of syntactic matching. -/
def tidy (e : Expr) : CoreM Expr :=
  Core.transform e (post := fun e => pure (match e with
    | .letE _ _ v b _ => .visit (b.instantiate1 v)
    | .mdata _ b => .done b
    | .lam _ t b _ => .done (Expr.eta (.lam `x t b .default))
    | .forallE _ t b _ => .done (.forallE `x t b .default)
    | .app .. => if e.isHeadBetaTarget then .visit e.headBeta else .done e
    | .const n us => .done (.const n (us.map Level.normalize))
    | .sort u => .done (.sort u.normalize)
    | _ => .done e))

/-! Proof generation utilities. We work with Expr directly in order to scale to expansions of
hundreds of terms. Every transformation returns a chain of equalities between scalar expressions.
Empty proofs indicate definitional equality. Dummy-index variables are fresh fvars,
abstracted before returning the proof. During proof construction they can occur in raw
terms without being in the local context; type-sensitive operations (e.g. rule matching)
are done in an extended context. -/

structure Division where
  inv : Expr
  lemmaPf : Expr

class Ctx where
  s : Expr
  base : Expr
  div : Option Division

structure Eqn where
  lhs : Expr
  rhs : Expr
  pf : Option Expr
  deriving Inhabited

section
variable [Ctx]

def useL (n : Name) (xs : Array Expr := #[]) := mkAppN (mkApp (mkConst n) Ctx.s) xs
def eqn (x y : Expr) (n : Name) (xs : Array Expr := #[]) : Eqn :=
  ⟨x, y, useL n xs⟩

def refl (x : Expr) : Eqn := ⟨x, x, none⟩
def Eqn.proof (e : Eqn) := e.pf.getD (useL ``refl' #[e.lhs])
def Eqn.trans (e f : Eqn) : Eqn := match e.pf, f.pf with
  | some x, some y => eqn e.lhs f.rhs ``chain #[e.lhs, e.rhs, f.rhs, x, y]
  | x, none => ⟨e.lhs, f.rhs, x⟩
  | none, x => ⟨e.lhs, f.rhs, x⟩

def Eqn.symm (e : Eqn) : Eqn :=
  let ty := mkApp (mkConst ``Scalars.K) Ctx.s
  ⟨e.rhs, e.lhs, e.pf.map (mkApp4 (mkConst ``Eq.symm [1]) ty e.lhs e.rhs)⟩

def emptyE (m : Bool) := if m then useL ``one else useL ``zero
def opE (m : Bool) (x y : Expr) := useL (if m then ``mul else ``add) #[x, y]

def opEq (m : Bool) (e f : Eqn) : Eqn :=
  let x := opE m e.lhs f.lhs
  let y := opE m e.rhs f.rhs
  if e.pf.isNone && f.pf.isNone then ⟨x, y, none⟩
  else eqn x y ``join #[toExpr m, e.lhs, f.lhs, e.rhs, f.rhs, e.proof, f.proof]

end

inductive Tree (α : Type)
| nil
| leaf (a : α)
| pair (x y : Tree α)
deriving Inhabited

namespace Tree
variable {α β : Type}

partial def map (f : α → β) : Tree α → Tree β
 | .nil => .nil
 | .leaf a => .leaf (f a)
 | .pair x y => .pair (x.map f) (y.map f)

partial def list : Tree α → List α
 | .nil => []
 | .leaf a => [a]
 | .pair x y => x.list ++ y.list

partial def balanced : List α → Tree α
 | [] => .nil
 | [a] => .leaf a
 | xs =>
    let n := xs.length / 2
    .pair (balanced (xs.take n)) (balanced (xs.drop n))

partial def eval [Ctx] (m : Bool) (f : α → Expr) : Tree α → Expr
 | .nil => emptyE m
 | .leaf a => f a
 | .pair x y => opE m (eval m f x) (eval m f y)

end Tree

/-- A dummy index with domain (`Dom.mk ...`). -/
structure Index where
  var : Expr
  dom : Expr
  deriving Inhabited

abbrev Doms := Tree Index

partial def Doms.expr : Doms → Expr
 | .nil => mkConst ``Dom.unit
 | .leaf i => i.dom
 | .pair x y => mkApp2 (mkConst ``Dom.prod) (expr x) (expr y)

def domType (d : Expr) := mkApp (mkConst ``Dom.I) d

/-- abstract the tuple: λ y, e[y.1, ...] -/
def Doms.lam (d : Doms) (e : Expr) : Expr :=
  mkLambda `x .default (domType d.expr)
    (e.replaceFVars (d.list.map (·.var)).toArray (proj d (.bvar 0)).toArray)
where
  proj : Doms → Expr → List Expr
   | .nil, _ => []
   | .leaf _, x => [x]
   | .pair a b, x => proj a (.proj ``Prod 0 x) ++ proj b (.proj ``Prod 1 x)

def Index.lam (i : Index) (e : Expr) :=
  mkLambda `x .default (domType i.dom) (e.abstract #[i.var])

/-- `mon`: coefficient times single sum (over a tuple) of the product of factors.
Factors can use any dummy of `d`; dummies are distinct, domains independent of all.
When multiplying monomials use disjoint dummies (hence e.g. we expand all copies
in powers separately). -/
structure Mono where
  d : Doms
  q : Rat
  facts : Tree Expr
  deriving Inhabited

/-! Expand into a polynomial (tree of monomials). -/

variable [Ctx]

def Mono.body (a : Mono) := a.facts.eval true id
def Mono.fn (a : Mono) := a.d.lam a.body
def Mono.args (a : Mono) := #[a.d.expr, toExpr a.q, a.fn]
def Mono.expr (a : Mono) := useL ``mon a.args

-- A tree under +. Cache every polynomial's expression.

inductive Poly
| nil
| leaf (a : Mono) (e : Expr)
| pair (x y : Poly) (e : Expr)
deriving Inhabited

def Poly.expr : Poly → Expr
 | .nil => emptyE false
 | .leaf _ e | .pair _ _ e => e

def Mono.poly (a : Mono) : Poly := .leaf a a.expr
def Poly.plus (x y : Poly) : Poly := .pair x y (opE false x.expr y.expr)

/-- Expanded polynomial with proof equating source expression to it. -/
structure Expand where
  poly : Poly
  pf : Eqn
  deriving Inhabited

def expand (x : Expr) (p : Poly) (n : Name) (xs : Array Expr) : Expand :=
  ⟨p, eqn x p.expr n xs⟩

def Expand.pre (e : Expand) (x : Expr) (n : Name) (xs : Array Expr) : Expand :=
  ⟨e.poly, (eqn x e.pf.lhs n xs).trans e.pf⟩

def Expand.plus (e f : Expand) : Expand :=
  ⟨e.poly.plus f.poly, opEq false e.pf f.pf⟩

partial def Poly.times (a b : Poly) : Expand :=
  let e := opE true a.expr b.expr
  match a, b with
  | .nil, _ => expand e .nil ``zeroL #[b.expr]
  | _, .nil => expand e .nil ``zeroR #[a.expr]
  | .pair x y _, _ =>
    let p := times x b
    let q := times y b
    expand e (p.poly.plus q.poly) ``expandL
      #[x.expr, y.expr, b.expr, p.pf.rhs, q.pf.rhs, p.pf.proof, q.pf.proof]
  | _, .pair x y _ =>
    let p := times a x
    let q := times a y
    expand e (p.poly.plus q.poly) ``expandR
      #[a.expr, x.expr, y.expr, p.pf.rhs, q.pf.rhs, p.pf.proof, q.pf.proof]
  | .leaf x _, .leaf y _ =>
    let combine d facts := expand e (Mono.poly ⟨d, x.q * y.q, facts⟩)
    let facts := Tree.pair x.facts y.facts
    match x.d, y.d, x.facts, y.facts with
    | .nil, _, .nil, _ => combine y.d y.facts ``coeffL (#[toExpr x.q] ++ y.args)
    | _, .nil, _, .nil => combine x.d x.facts ``coeffR (x.args.push (toExpr y.q))
    | .nil, _, _, _ => combine y.d facts ``expandML (#[toExpr x.q, x.body] ++ y.args)
    | _, .nil, _, _ => combine x.d facts ``expandMR (x.args ++ #[toExpr y.q, y.body])
    | _, _, _, _ => combine (.pair x.d y.d) facts ``expandM (x.args ++ y.args)

def Expand.times (e f : Expand) : Expand :=
  let g := e.poly.times f.poly
  ⟨g.poly, (opEq true e.pf f.pf).trans g.pf⟩

def Doms.sum (i : Doms) (x : Expr) := useL ``sum #[i.expr, i.lam x]

partial def Poly.sum (i : Doms) (a : Poly) : Expand :=
  let e := i.sum a.expr
  match a with
  | .nil => expand e .nil ``expandZero #[i.expr]
  | .pair x y _ =>
    let p := Poly.sum i x
    let q := Poly.sum i y
    expand e (p.poly.plus q.poly) ``expandSum
      #[i.expr, i.lam x.expr, i.lam y.expr, p.pf.rhs, q.pf.rhs, p.pf.proof, q.pf.proof]
  | .leaf x _ =>
    let atDom d := expand e (Mono.poly { x with d })
    if let .nil := x.d then
      atDom i ``expandIndex0 #[i.expr, toExpr x.q, i.lam x.body]
    else
      atDom (.pair i x.d) ``expandIndex #[i.expr, x.d.expr, toExpr x.q, i.lam x.fn]

def Doms.sumEqn (i : Doms) (e : Eqn) : Eqn :=
  ⟨i.sum e.lhs, i.sum e.rhs, e.pf.map fun p =>
    useL ``sumEq #[i.expr, i.lam e.lhs, i.lam e.rhs, i.lam p]⟩

def Expand.sum (i : Doms) (e : Expand) : Expand :=
  let f := e.poly.sum i
  ⟨f.poly, (i.sumEqn e.pf).trans f.pf⟩

/-- Between a single sum over (right-nested) tuple and nested sums. -/
partial def toNested (v : Expr) : List Index → Doms × Eqn
 | [] =>
   let d : Doms := .nil
   (d, eqn (d.sum v) v ``unit_sum #[v])
 | [i] =>
   let d : Doms := .leaf i
   (d, refl (d.sum v))
 | i :: js =>
   let (e, p) := toNested v js
   let b : Doms := .leaf i
   let d : Doms := .pair b e
   let h := eqn (d.sum v) (b.sum p.lhs) ``toPair #[i.dom, e.expr, b.lam (e.lam v)]
   (d, h.trans (b.sumEqn p))

def polyQ (q : Rat) := Mono.poly ⟨.nil, q, .nil⟩

def expandNeg (x e : Expr) (f : Expand) : Expand :=
  let a := polyQ (-1)
  (Expand.times ⟨a, refl a.expr⟩ f).pre x ``neg_eq #[e]

/-- Use a standard cast (for compatibility with the factor introduced on summing
out an unused dummy) and in field mode standard inverse (for compatibility with
division expansion). Assumes operations use coherent instances. -/
def wrap (e : Expr) :=
  if e.isAppOfArity ``Nat.cast 3 || e.isAppOfArity ``NatCast.natCast 3 then
    useL ``ncast #[e.appArg!]
  else if e.isAppOfArity ``Inv.inv 3 then
    if let some d := Ctx.div then mkApp d.inv e.appArg! else e
  else e

def expandAtom (e : Expr) :=
  expand e (Mono.poly ⟨.nil, 1, .leaf (wrap e)⟩) ``mon_atom #[e]

def numeral? (x : Expr) : Option Nat := do
  guard (x.isAppOfArity ``OfNat.ofNat 3)
  (x.getArg! 1).rawNatLit?

def asScalar? (e x : Expr) : Option Expand := do
  if let some n := numeral? x then
    return expand e (polyQ n) ``algNat #[toExpr n]
  if x.isAppOfArity ``Inv.inv 3 then
    let n ← numeral? x.appArg!
    return expand e (polyQ (n : Rat)⁻¹) ``algInv #[toExpr n]
  if x.isAppOfArity ``HDiv.hDiv 6 then
    let n ← numeral? (x.getArg! 4)
    let m ← numeral? (x.getArg! 5)
    return expand e (polyQ (n / (m : Rat))) ``algDiv #[toExpr n, toExpr m]
  none

def expandInv (e : Expr) : Expand :=
  let number? := if Ctx.div.isSome then asScalar? e e else none
  number?.getD (expandAtom e)

partial def Tree.size {α : Type} : Tree α → Nat
 | .pair x y => x.size + y.size
 | _ => 1

partial def Poly.size : Poly → Nat × Nat
 | .pair x y _ =>
   let (a, b) := x.size
   let (c, d) := y.size
   (a + c, max b d)
 | .leaf x _ => (1, x.d.size + x.facts.size)
 | .nil => (1, 1)

def checkSize (leaves width : Nat) : MetaM Unit := do
  if leaves > 2048 || width > 96 || leaves * width > 32768 then
    throwError "tensor_ring expansion too large"

def Expand.timesM (e f : Expand) : MetaM Expand := do
  let (a, b) := e.poly.size
  let (c, d) := f.poly.size
  checkSize (a * c) (b + d)
  return e.times f

def Expand.sumM (d : Doms) (e : Expand) : MetaM Expand := do
  let (a, b) := e.poly.size
  checkSize a (b + d.size)
  return e.sum d

def asSum? (e : Expr) : Option (Expr × Expr × Expr) := do
  guard (e.isAppOfArity ``Finset.sum 5)
  let s := e.getArg! 3
  guard (s.isAppOfArity ``Finset.univ 2)
  let ty := s.getArg! 0
  return (ty, mkApp2 (mkConst ``Dom.mk) ty s.appArg!, e.appArg!)

def sameType (α β γ : Expr) : MetaM Bool := do
  return (← isDefEq α γ) && (← isDefEq β γ)

def checkSmall (α : Expr) : MetaM Unit := do
  unless ← isDefEq (← inferType α) (mkSort 1) do
    throwError "expected Type, got type {α}"

def checkIndex (xs : Array Expr) (ty d : Expr) : MetaM Unit := do
  checkSize 1 (xs.size+1)
  checkSmall ty
  if (d.abstract xs).hasLooseBVars then
    throwError "dependent sum domains not supported"

def asMul? (e : Expr) : MetaM (Option (Expr × Expr)) := do
  if e.isAppOfArity ``HMul.hMul 6 || e.isAppOfArity ``HSMul.hSMul 6 then
    if ← sameType (e.getArg! 0) (e.getArg! 1) (e.getArg! 2) then
      return some (e.getArg! 4, e.getArg! 5)
  return none

/-- Recursive expansion; `xs` contains surrounding dummy variables. Successive sums
are batched into one tuple. -/
partial def expandExpr (xs : Array Expr) (e : Expr) : MetaM Expand := Meta.withIncRecDepth do
  Core.checkSystem "tensor_ring expansion"
  if let some (x, y) ← asMul? e then
    return ← (← expandExpr xs x).timesM (← expandExpr xs y)
  match_expr e with
  | HAdd.hAdd α β γ _ x y =>
    unless ← sameType α β γ do return expandAtom e
    return (← expandExpr xs x).plus (← expandExpr xs y)
  | HSub.hSub α β γ _ x y =>
    unless ← sameType α β γ do return expandAtom e
    let g := expandNeg (useL ``minus #[y]) y (← expandExpr xs y)
    return ((← expandExpr xs x).plus g).pre e ``sub_eq #[x, y]
  | Neg.neg _ _ x => return expandNeg e x (← expandExpr xs x)
  | HDiv.hDiv α β γ _ x y =>
    let some d := Ctx.div | return expandAtom e
    unless ← sameType α β γ do return expandAtom e
    if let some r := asScalar? e e then return r
    let g := expandInv (mkApp d.inv y)
    let h ← (← expandExpr xs x).timesM g
    let p := mkApp2 d.lemmaPf x y
    return ⟨h.poly, Eqn.trans ⟨e, h.pf.lhs, p⟩ h.pf⟩
  | Inv.inv _ _ _ => return expandInv e
  | HSMul.hSMul ty β γ _ x y =>
    if (← isDefEq ty Ctx.base) && (← isDefEq β γ) then
      if let some r := asScalar? (useL ``alg #[x]) x then
        return (← r.timesM (← expandExpr xs y)).pre e ``algMul #[x, y]
    return expandAtom e
  | DFunLike.coe _ ty _ _ f x =>
    if f.isAppOf ``algebraMap && (← isDefEq ty Ctx.base) then
      if let some r := asScalar? e x then return r
    return expandAtom e
  | HPow.hPow α nat γ _ x y =>
    if nat.isConstOf ``Nat && (← isDefEq α γ) then
      if let some n ← getNatValue? y then
        if n ≤ 12 then return ← expandPow x n
    return expandAtom e
  | _ =>
    if (asSum? e).isSome then
      expandSum xs e #[]
    else
      return match numeral? e with
      | some 0 => ⟨.nil, refl e⟩
      | some 1 => expand e (polyQ 1) ``mono1 #[]
      | some n => expand e (polyQ n) ``monoN #[toExpr n]
      | none => expandAtom e
where
  expandSum (ys : Array Expr) (v : Expr) (is : Array Index) : MetaM Expand := do
    if let some (ty, d, f) := asSum? v then
      checkIndex ys ty d
      withLocalDeclD `i ty fun x =>
        expandSum (ys.push x) (f.beta #[x]) (is.push ⟨x, d⟩)
    else
      let (d, p) := toNested v is.toList
      let a ← (← expandExpr ys v).sumM d
      return ⟨a.poly, p.symm.trans a.pf⟩

  expandPow (x : Expr) (n : Nat) : MetaM Expand := Meta.withIncRecDepth do
    let e := useL ``pow #[x, toExpr n]
    match n with
    | 0 => return expand e (polyQ 1) ``pow0 #[x]
    | 1 => return (← expandExpr xs x).pre e ``pow1 #[x]
    | n + 1 => return (← (← expandPow x n).timesM (← expandExpr xs x)).pre e ``powN #[x, toExpr n]

end

section

/-! Proofs of monomial equality by reindexing the sum domain (a tuple permutation),
and AC reordering the factors modulo sign and tensor symmetries. -/

/-- Nonempty tree cached with its fold. -/
inductive Fold (α : Type)
| leaf (a : α) (e : Expr)
| node (x y : Fold α) (e : Expr)

variable {α : Type}

def Fold.e : Fold α → Expr
 | .leaf _ e | .node _ _ e => e

inductive Cut (α : Type)
| left
| right
| both (x y : Fold α) (pf : Eqn)
deriving Inhabited

/-- Result with proof that the (pruned) tree folds to a given value. -/
structure FoldEq (α : Type) where
  val : Option (Fold α)
  eqn : Eqn
  deriving Inhabited

section
variable [Ctx] (m : Bool)

def link (x y : Fold α) := Fold.node x y (opE m x.e y.e)

/-- `partition` splits the original tree into left/right projected trees,
proving their combination folds to the same value. -/
partial def partition (p : α → Bool) : Fold α → Cut α
 | .leaf a _ => if p a then .left else .right
 | .node x y e =>
   let both a b n args := Cut.both a b
      (eqn e (opE m a.e b.e) n (#[toExpr m, x.e, y.e] ++ args))
   match partition p x, partition p y with
   | .left, .left => .left
   | .right, .right => .right
   | .left, .right => .both x y (refl e)
   | .right, .left => both y x ``splitRL #[]
   | .left, .both a b pf => both (link m x a) b ``splitLB #[a.e, b.e, pf.proof]
   | .right, .both a b pf => both a (link m x b) ``splitRB #[a.e, b.e, pf.proof]
   | .both a b pf, .left => both (link m a y) b ``splitBL #[a.e, b.e, pf.proof]
   | .both a b pf, .right => both a (link m b y) ``splitBR #[a.e, b.e, pf.proof]
   | .both a b pf, .both c d pg =>
     both (link m a c) (link m b d) ``splitBB #[a.e, b.e, c.e, d.e, pf.proof, pg.proof]

def trimLeft (e : Expr) :=
  eqn (opE m (emptyE m) e) e ``empL #[toExpr m, e]
def trimRight (e : Expr) :=
  eqn (opE m e (emptyE m)) e ``empR #[toExpr m, e]

def FoldEq.nil : FoldEq α := ⟨none, refl (emptyE m)⟩

def FoldEq.merge (f g : FoldEq α) : FoldEq α :=
  let h := opEq m f.eqn g.eqn
  match f.val, g.val with
  | some x, some y => ⟨link m x y, h⟩
  | none, _ => ⟨g.val, h.trans (trimLeft m g.eqn.rhs)⟩
  | _, none => ⟨f.val, h.trans (trimRight m f.eqn.rhs)⟩

end

/-- Signed equation: `lhs = if sign then -rhs else rhs`. No proof means
definitional equality and positive sign. -/
structure SEqn where
  lhs : Expr
  rhs : Expr
  sign : Bool
  pf : Option Expr
  deriving Inhabited

def seqn (e : Eqn) : SEqn := ⟨e.lhs, e.rhs, false, e.pf⟩
def SEqn.refl (x : Expr) := seqn (Gen.refl x)

/-- Occurrence in the target product, carrying the proof from its source factor. -/
structure Vertex where
  id : Nat
  pf : SEqn
  deriving Inhabited

variable [Ctx]

def SEqn.proof (e : SEqn) := e.pf.getD (useL ``refl' #[e.lhs])

def SEqn.trans (e f : SEqn) : SEqn :=
  ⟨e.lhs, f.rhs, e.sign ^^ f.sign,
    match e.pf, f.pf with
    | some p, some q =>
      some (useL ``signChain #[e.lhs, e.rhs, f.rhs, toExpr e.sign, toExpr f.sign, p, q])
    | none, x => x
    | x, none => x⟩

def SEqn.mul (e f : SEqn) : SEqn :=
  ⟨opE true e.lhs f.lhs, opE true e.rhs f.rhs, e.sign ^^ f.sign,
    if e.pf.isNone && f.pf.isNone then none
    else some (useL ``signJoin
      #[e.lhs, f.lhs, e.rhs, f.rhs, toExpr e.sign, toExpr f.sign, e.proof, f.proof])⟩

/-- Number source factors, pruning empty nodes. -/
partial def tagSource : Tree Expr → StateM Nat (FoldEq Nat)
 | .nil => return .nil true
 | .leaf e => do
   let i ← get
   set (i + 1)
   return ⟨some (.leaf i e), refl e⟩
 | .pair x y => do
   return FoldEq.merge true (← tagSource x) (← tagSource y)

/-- The tags of `src` match target vertex ids exactly. Recursively
partition `src` according to the target tree and insert units as needed. -/
partial def reorder (src : Option (Fold Nat)) : Tree Vertex → SEqn
 | .nil => .refl (emptyE true)
 | .leaf v => v.pf
 | .pair x y =>
   let recPair a b e := (seqn e).trans ((reorder a x).mul (reorder b y))
   match src with
   | none => recPair none none (trimLeft true (emptyE true)).symm
   | some s =>
     let xs := x.list.map (·.id)
     match partition true xs.contains s with
     | .left => recPair src none (trimRight true s.e).symm
     | .right => recPair none src (trimLeft true s.e).symm
     | .both a b e => recPair a b e

partial def Doms.pack : Doms → Expr
 | .nil => mkConst ``Unit.unit
 | .leaf i => i.var
 | .pair x y =>
   mkApp4 (mkConst ``Prod.mk [0, 0]) (domType (Doms.expr x)) (domType (Doms.expr y)) (pack x) (pack y)

/-- Explicit tuple permutation and inverse; proofs definitional by eta for
pairs and unit. -/
def Doms.equiv (e d : Doms) : Expr :=
  mkApp6 (mkConst ``equiv) e.expr d.expr (e.lam d.pack) (d.lam e.pack)
    (mkApp (mkConst ``reflD) e.expr) (mkApp (mkConst ``reflD) d.expr)

/-- `d` permutes the dummies of `a`; `t` permutes (and may rewrite) its factors.
Move sign into the coefficient. -/
def permute (a : Mono) (d : Doms) (t : Tree Vertex) : Mono × Eqn :=
  let (src, _) := (tagSource a.facts).run 0
  let pf := (seqn src.eqn).trans (reorder src.val t)
  let b : Mono := ⟨d, if pf.sign then -a.q else a.q, t.map (·.pf.rhs)⟩
  (b, eqn a.expr b.expr ``perm
    (a.args ++ #[d.expr, b.fn, d.equiv a.d, toExpr pf.sign, d.lam pf.proof]))

end

section

/-! Canonicalization modulo symmetry generators (factor rewrites), factor order
and bound-index renaming. -/

/-- A rewrite `∀ i₀ ... iₙ, T i = ±T (σ i)`. Matching is first-order (including
under binders), so one can speak directly about e.g.
`pd i (fun y => pd j (fun z => g z a b) y) x`. -/
structure Symmetry where
  pf : Expr
  n : Nat
  lhs : Expr
  rhs : Expr
  sign : Bool

abbrev Matches := Array (Option Expr)

/-- Match bvars in `pat` against a closed target, possibly through binders. -/
partial def matchPat (pat e : Expr) (m : Matches) : Option Matches :=
  (go 0 pat e m).run' {}
where
  go (depth : Nat) (pat e : Expr) (m : Matches) :
      StateT (Std.HashSet (Nat × Expr × Expr)) Option Matches := do
    if pat == e then return m
    if pat.looseBVarRange ≤ depth then failure
    else
      let k := (depth, pat, e)
      if (← get).contains k then return m
      modify (·.insert k)
      match pat, e with
      | .bvar i, _ =>
        match m[i - depth]! with
        | none => guard (!e.hasLooseBVars); return m.set! (i - depth) e
        | some old => guard (e == old); return m
      | .app p q, .app x y => go depth q y (← go depth p x m)
      | .lam _ t p _, .lam _ u x _
      | .forallE _ t p _, .forallE _ u x _ => go (depth + 1) p x (← go depth t u m)
      | .proj n i p, .proj n' i' x =>
        if n == n' && i == i' then go depth p x m else failure
      | _, _ => failure

structure Delta where
  ty : Expr
  dec : Expr
  i : Expr
  j : Expr
  deriving Inhabited

/-- Recognize delta syntax with a candidate `DecidableEq` (validated by `delta?`). -/
def parseDelta (e : Expr) : Option Delta := do
  guard (e.isAppOfArity ``ite 5)
  guard (numeral? (e.getArg! 3) == some 1 && numeral? (e.getArg! 4) == some 0)
  let some (ty, i, j) := (e.getArg! 1).eq? | none
  let dec := e.getArg! 2
  if dec.isAppOfArity ``Classical.propDecidable 1 then
    let eq := mkApp3 (mkConst ``Eq [1]) ty (.bvar 1) (.bvar 0)
    let lam := mkLambda `x .default ty
    return ⟨ty, lam (lam (mkApp dec.appFn! eq)), i, j⟩
  else if let .app (.app f i') j' := dec then
    if i == i' && j == j' then some ⟨ty, f, i, j⟩ else none
  else none

def delta? (e : Expr) : MetaM (Option Delta) := do
  let some d := parseDelta e | return none
  unless ← isDefEq (← inferType d.ty) (mkSort 1) do return none
  unless ← isDefEq (← inferType d.dec) (← mkAppM ``DecidableEq #[d.ty]) do return none
  return some d

def deltaStep [Ctx] (e : Expr) : MetaM (Option SEqn) := do
  let some d ← delta? e | return none
  let rhs := mkApp5 e.getAppFn (e.getArg! 0) (mkApp3 (mkConst ``Eq [1]) d.ty d.j d.i)
    (d.dec.beta #[d.j, d.i]) (e.getArg! 3) (e.getArg! 4)
  return seqn <| eqn e rhs ``flip #[d.ty, d.dec, d.i, d.j]

/-- Apply a rule with argument type checking. `args` in de Bruijn order. -/
def specialize? (pf : Expr) (args : Array Expr) : MetaM (Option Expr) := do
  let args := args.reverse
  let mut t ← inferType pf
  for x in args do
    unless t.isForall do t ← whnf t
    unless t.isForall do return none
    unless ← isDefEq (← inferType x) t.bindingDomain! do return none
    t := t.bindingBody!.instantiate1 x
  return some (mkAppN pf args)

def Symmetry.step (r : Symmetry) (e : Expr) : MetaM (Option SEqn) := do
  let some m := matchPat r.lhs e (Array.replicate r.n none) | return none
  let some args := m.mapM id | return none
  return (← specialize? r.pf args).map fun pf => ⟨e, r.rhs.instantiate args, r.sign, pf⟩

structure Variant extends Vertex where
  /-- Dummy indices occurring, traversal order -/
  uses : List Index
  /-- `pf.rhs` abstracted over `uses` -/
  tpl : Expr
  deriving Inhabited

structure Orbit where
  root : Vertex
  variants : List Variant
  deriving Inhabited

def usedBy (ds : List Index) (e : Expr) : List Index :=
  (collectFVars {} e).fvarIds.toList.filterMap fun x => ds.find? (·.var == mkFVar x)

/-- BFS of signed rewrites of a factor. -/
def orbit [Ctx] (rs : Array Symmetry) (ds : List Index) (id : Nat) (e : Expr) : MetaM Orbit := do
  let mut pfs := #[SEqn.refl e]
  let mut i := 0
  while h : i < pfs.size do
    Core.checkSystem "tensor_ring orbit"
    if pfs.size > 256 then throwError "symmetry orbit too large (check symmetry rules)"
    let p := pfs[i]
    if p.rhs.approxDepth >= 255 then throwError "factor too deep (check rules)"
    let steps := (← rs.filterMapM (·.step p.rhs)) ++ (← deltaStep p.rhs).toArray
    for q in steps do
      let sign := p.sign ^^ q.sign
      if !pfs.any (fun r => r.sign == sign && r.rhs == q.rhs) then
        pfs := pfs.push (p.trans q)
    i := i + 1
  return ⟨⟨id, .refl e⟩, pfs.toList.map fun p =>
    let uses := usedBy ds p.rhs
    ⟨⟨id, p⟩, uses, p.rhs.abstract (uses.map (·.var)).toArray⟩⟩

/-- Canonical form search: choose the sequence of factors and symmetry variants so that the
sequence of keys is lexicographically least. Label summed indices consecutively in first use
order. Prefer factors using more already labelled indices (fewer new ones) to curb branching. -/
structure Candidate where
  used : List Index := []
  rev : List Vertex := []
  sign : Bool := false
  rest : List Orbit
  deriving Inhabited

/-- Share comparison keys across all monomials of a polynomial. -/
abbrev SearchM := StateT (Std.HashMap Expr Nat) MetaM

def rank (e : Expr) : SearchM Nat :=
  modifyGet fun s =>
    if let some n := s[e]? then (n, s)
    else (s.size, s.insert e s.size)

structure Key where
  fresh : Nat
  slot : List Nat
  tpl : Nat
  dom : List Nat
  deriving Ord

def Candidate.step (c : Candidate) (v : Variant) : SearchM (Key × Candidate) := do
  let new := v.uses.filter fun i => !(c.used.any (·.var == i.var))
  let us := c.used ++ new
  let slot := v.uses.map fun i => us.findIdx (·.var == i.var)
  let dom ← new.mapM fun i => rank i.dom
  return (⟨new.length, slot, ← rank v.tpl, dom⟩,
    ⟨us, v.toVertex :: c.rev, c.sign ^^ v.pf.sign, c.rest.filter (·.root.id != v.id)⟩)

/-- If two candidates for the same key sequence have equal `tailKey`, either both or neither
can continue with the least key sequence (with either sign). -/
def Candidate.tailKey (c : Candidate) :=
  let live := c.rest.flatMap fun o => ((o.variants.head!).uses.map (·.var))
  (c.sign, c.rest.map (·.root.id),
    c.used.map (fun i => if live.contains i.var then some i.var else none))

/-- One BFS layer: keep all candidates tied for best key; prune duplicates. -/
def advance (cs : List Candidate) : SearchM (List Candidate) := do
  let mut best := none
  let mut out := #[]
  for c in cs do
    Core.checkSystem "tensor_ring canonicalization"
    let mut visited := #[]
    for o in c.rest do
      if visited.contains o.root.pf.rhs then continue
      visited := visited.push o.root.pf.rhs
      for v in o.variants do
        let (k, c') ← c.step v
        match best.elim Ordering.lt (compare k) with
        | .lt => best := some k; out := #[c']
        | .eq =>
          if out.size >= 32768 then throwError "canonicalization too many branches"
          out := out.push c'
        | .gt => pure ()
  if out.size <= 1 then return out.toList
  let mut seen : Std.HashSet _ := {}
  let mut res := []
  for c in out do
    Core.checkSystem "tensor_ring canonicalization"
    let key := c.tailKey
    unless seen.contains key do
      seen := seen.insert key
      res := c :: res
  return res

structure Normal where
  val : Option Mono
  pf : Eqn
  deriving Inhabited

/-- Canonicalize. Precondition: `a` has no unused dummies.
Every final candidate gives the same canonical product; if both signs are reachable,
prove zero. -/
def canonLeaf [Ctx] (a : Mono) (os : List Orbit) : SearchM Normal := do
  let mut cs := [{rest := os}]
  for _ in os do cs ← advance cs
  let c := cs.head!
  unless c.used.length == a.d.list.length do
    throwError "symmetry rule lost an index"
  let prove (c : Candidate) :=
    permute a (.balanced c.used) (.balanced c.rev.reverse)
  let (b, pf) := prove c
  if let some c' := cs.find? (·.sign != c.sign) then
    let pf' := (prove c').2
    return ⟨none, eqn a.expr (emptyE false) ``bothSigns
      (#[a.expr] ++ b.args ++ #[pf.proof, pf'.proof])⟩
  else
    return ⟨b, pf⟩

end

section

/-! Reductions. -/

/-- A rewrite `∀ params, ∑ i, ... ∑ j, product = rhs`.
`doms`: list of index domains in binder order. `doms` and `rhs` are in context
of `n` parameters; factors in context parameters then indices. -/
structure Contraction where
  pf : Expr
  n : Nat
  doms : List Expr
  factors : Tree Expr
  rhs : Expr

structure Rules where
  symm : Array Symmetry := #[]
  contract : Array Contraction := #[]

def Index.type (i : Index) := i.dom.getArg! 0
def Index.uses (i : Index) (e : Expr) := (e.abstract #[i.var]).hasLooseBVars

variable [Ctx]

def rest (os : List Orbit) := Tree.balanced (os.map (·.root))

def leaves (t : Tree Vertex) := t.map (·.pf.rhs)
def body (t : Tree Vertex) := (leaves t).eval true id

def without (is js : List Index) := is.filter fun i => !(js.any (·.var == i.var))
def outer (a : Mono) (js : List Index) : Doms := .balanced (without a.d.list js)

/-- Permute to indices `(outer, inner)` and factors `t`, then contract the inner indices
using the given equality (open in outer indices). -/
def reduce (a : Mono) (inner : Doms) (t : Tree Vertex) (new : Tree Expr)
    (pf : Expr) : Mono × Eqn :=
  let d := outer a inner.list
  let (b, p) := permute a (.pair d inner) t
  let c : Mono := ⟨d, b.q, new⟩
  (c, p.trans <| eqn b.expr c.expr ``reduceIndex
    #[d.expr, inner.expr, toExpr b.q, d.lam (inner.lam (body t)), c.fn, d.lam pf])

/-! Delta elimination. -/

def deltaReduce (a : Mono) (os : List Orbit) : MetaM (Option Expand) := do
  let is := a.d.list
  for o in os do
    for v in o.variants do
      let some d ← delta? v.pf.rhs | continue
      let r := rest (os.filter (·.root.id != v.id))
      let t := Tree.pair r (.leaf v.toVertex)
      if d.i == d.j && !(is.any (fun i => i.uses d.ty || i.uses d.dec)) then
        let (b, p) := permute a a.d t
        let c : Mono := { b with facts := leaves r }
        return some ⟨c.poly, p.trans (eqn b.expr c.expr ``diag
          (c.args ++ #[d.ty, d.dec, c.d.lam d.i]))⟩
      if let some i := is.find? (·.var == d.i) then
        if !(i.uses d.j || i.uses d.dec || i.uses d.ty) then
          let new := (leaves r).map (·.replaceFVar d.i d.j)
          let pf := useL ``deltaSub #[i.dom, d.dec, i.lam (body r), d.j]
          let (b, p) := reduce a (.leaf i) t new pf
          return some ⟨b.poly, p⟩
  return none

/-! Unused index: times the cardinality. Special case `Fin n`. -/

def cardExpr (i : Index) : MetaM (Expr × Expr) := do
  let fin := i.dom.appArg!
  if i.type.isAppOfArity ``Fin 1 then
    let n := i.type.appArg!
    return (n, mkApp2 (mkConst ``cardFin) n fin)
  let n := mkApp2 (mkConst ``Fintype.card [0]) i.type fin
  return (n, ← mkEqRefl n)

def unusedReduce (a : Mono) (os : List Orbit) : MetaM (Option Expand) := do
  let some i := a.d.list.find? (fun i => !(a.facts.list.any i.uses)) | return none
  let (n, h) ← cardExpr i
  let d := outer a [i]
  let t := rest os
  let (b, p) := permute a (.pair d (.leaf i)) t
  let (lemmaName, c) : Name × Mono := match ← getNatValue? n with
    | some v => (``unusedFin, ⟨d, b.q * v, b.facts⟩)
    | none => (``unused, ⟨d, b.q, .pair b.facts (.leaf (useL ``ncast #[n]))⟩)
  let pf := eqn b.expr c.expr lemmaName #[d.expr, i.dom, n, h, toExpr b.q, d.lam (body t)]
  return some ⟨c.poly, p.trans pf⟩

/-! Contraction application. -/

/-- `idx` are the contracted dummies. Put contracted factors (`target`) together,
pull out the remaining factors (`rest os`), and use the rule (`pf`) to replace
the contraction with `rhs`. -/
def contractAt (a : Mono) (os : List Orbit) (idx : List Index)
    (target : Tree Vertex) (rhs pf : Expr) : MetaM Expand := do
  let r := rest os
  let (d, h) := toNested (body target) idx
  let p := useL ``pullOut #[d.expr, body r, d.lam (body target), rhs, (h.trans ⟨h.rhs, rhs, pf⟩).proof]
  let (b, pb) := reduce a d (.pair r target) (.pair (leaves r) (.leaf rhs)) p
  let c : Mono := { b with facts := leaves r }
  -- Expand after contracting, distributing the rhs through any remaining factors and sums.
  let t ← expandExpr (c.d.list.map (·.var)).toArray (← tidy rhs)
  let left := Mono.poly { c with d := .nil }
  let e ← Expand.timesM ⟨left, refl left.expr⟩ t
  let g := (← e.sumM c.d).pre b.expr ``plug (c.args.push (c.d.lam rhs))
  return ⟨g.poly, pb.trans g.pf⟩

/-- Replace pattern leaves by matched vertices (in order). -/
partial def attach : Tree Expr → StateM (List Vertex) (Tree Vertex)
 | .nil => return .nil
 | .leaf _ => do
   let vs ← get
   set vs.tail
   return .leaf vs.head!
 | .pair x y => return .pair (← attach x) (← attach y)

/-- Partial match: so far matched contraction indices are distinct dummies
not occurring in parameter values. -/
def indices? (is : List Index) (n : Nat) (m : Matches) : Option (List Index) := do
  let args := (m.toList.drop n).filterMap id
  let mut rem := is
  let mut out := []
  for x in (m.toList.take n).filterMap id do
    let i ← rem.find? (·.var == x)
    guard (!(args.any i.uses))
    out := i :: out
    rem := rem.filter (·.var != x)
  return out

/-- Find a subproduct matching the contraction rule, modulo factor symmetries.
No factor outside the match may use a contracted index. -/
partial def contract (a : Mono) (os : List Orbit) (r : Contraction) : MetaM (Option Expand) :=
  if r.doms.length > a.d.list.length || r.factors.list.length > os.length then pure none
  else go r.factors.list os [] (Array.replicate (r.n + r.doms.length) none)
where
  go (pats : List Expr) (os : List Orbit) (vs : List Vertex) (m : Matches) :
      MetaM (Option Expand) := do
    Core.checkSystem "tensor_ring contraction search"
    let some js := indices? a.d.list r.doms.length m | return none
    if (os.countP fun o => js.any (·.uses o.root.pf.rhs)) > pats.length then return none
    match pats with
    | [] =>
      let some args := m.mapM id | return none
      let args := args.extract r.doms.length
      if js.map (·.dom) != r.doms.map (·.instantiate args) then return none
      let some pf ← specialize? r.pf args | return none
      let t := ((attach r.factors).run vs.reverse).1
      return some (← contractAt a os js t (r.rhs.instantiate args) pf)
    | pat :: pats =>
      for o in os do
        for v in o.variants do
          if let some m' := matchPat pat v.pf.rhs m then
            let output ← go pats (os.filter (·.root.id != v.id)) (v.toVertex :: vs) m'
            if output.isSome then return output
      return none

/-- Greedy normalization step. -/
def step (rs : Rules) (a : Mono) : SearchM (Expand ⊕ Normal) := do
  Core.checkSystem "tensor_ring normalization"
  if a.q == 0 then
    return .inr ⟨none, eqn a.expr (emptyE false) ``cancel #[a.d.expr, a.fn]⟩
  let os ← a.facts.list.zipIdx.mapM fun (x, id) => orbit rs.symm a.d.list id x
  let some e ← tryReduce os | return .inr (← canonLeaf a os)
  return .inl e
where
  tryReduce os : MetaM (Option Expand) := do
    if let some x ← deltaReduce a os then return some x
    for r in rs.contract do
      if let some x ← contract a os r then return some x
    unusedReduce a os

/-- Freshen indices into the local context (for rule application typechecking). -/
def Mono.withLocals {m : Type → Type} [Monad m] [MonadControlT MetaM m]
    {α : Type} [Inhabited α] (a : Mono) (k : Mono → m α) : m α := do
  let decls := a.d.list.zipIdx.map fun (i, j) =>
    (Name.mkSimple ("i" ++ toString j), fun _ => pure i.type)
  withLocalDeclsD decls.toArray fun xs => do
    let ys := (a.d.list.map (·.var)).toArray
    k { a with
      d := a.d.map fun i => { i with var := i.var.replaceFVars ys xs }
      facts := a.facts.map (·.replaceFVars ys xs) }

end

section

/-! Normalize polynomial, gather equal monomials into buckets, cancel. -/

abbrev Buckets := Std.HashMap (Expr × Expr) (Nat × Mono)
abbrev Tag := Nat × Mono

variable [Ctx]

/-- Normalize each monomial and tag it with a bucket index for `(d, fn)`. If it
reduces, recurse on the resulting polynomial. `k` counts successive reductions. -/
partial def polyNorm (rs : Rules) (k : Nat) : Poly → StateT Buckets SearchM (FoldEq Tag)
 | .nil => return .nil false
 | .pair x y _ => Meta.withIncRecDepth do
   return FoldEq.merge false (← polyNorm rs k x) (← polyNorm rs k y)
 | .leaf a _ => do
   if k > 64 then throwError "too many tensor_ring reduction steps"
   match ← a.withLocals (m := SearchM) (step rs) with
   | .inl e =>
     let f ← polyNorm rs (k + 1) e.poly
     return ⟨f.val, e.pf.trans f.eqn⟩
   | .inr n =>
     let some b := n.val | return ⟨none, n.pf⟩
     let key := (b.d.expr, b.fn)
     let i ← modifyGet fun s =>
       let (i, v) := match s[key]? with
         | none => (s.size, b)
         | some (i, v) => (i, { b with q := v.q + b.q })
       (i, s.insert key (i, v))
     return ⟨some (.leaf (i, b) n.pf.rhs), n.pf⟩

/-- Add coefficients. All tags belong to one bucket. -/
partial def gather : Fold Tag → Mono × Eqn
 | .leaf (_, a) e => (a, refl e)
 | .node x y _ =>
   let (a, p) := gather x
   let (b, q) := gather y
   let c := { a with q := a.q + b.q }
   let z := opEq false p q
   (c, z.trans (eqn z.rhs c.expr ``combine #[a.d.expr, toExpr a.q, toExpr b.q, a.fn]))

/-- Divide in half by bucket index; assuming each bucket cancels. -/
partial def cancelAll (lo hi : Nat) (t : Fold Tag) : Eqn :=
  if hi ≤ lo + 1 then
    let (a, p) := gather t
    p.trans (eqn p.rhs (emptyE false) ``cancel #[a.d.expr, a.fn])
  else
    let mid := (lo + hi) / 2
    match partition false (·.1 < mid) t with
    | .left => cancelAll lo mid t
    | .right => cancelAll mid hi t
    | .both x y pf =>
      (pf.trans (opEq false (cancelAll lo mid x) (cancelAll mid hi y))).trans
        (trimLeft false (emptyE false))

def Mono.message (a : Mono) : MetaM MessageData := a.withLocals fun b => do
  let is := b.d.list.map fun i => m!"({i.var}:{i.type})"
  let fs := b.facts.list.map fun x => m!" * ({x})"
  addMessageContext <|
    (if is.isEmpty then m!"" else m!"∑ {MessageData.joinSep is " "}, ") ++
    m!"{b.q}" ++ MessageData.joinSep fs ""

def checkBuckets (s : Buckets) : MetaM Unit := do
  let bad := s.toList.filterMap fun (_, _, a) => if a.q == 0 then none else some a
  unless bad.isEmpty do
    let msgs ← (bad.take 16).mapM (·.message)
    throwError "tensor_ring: {bad.length} uncancelled monomial(s):\n{MessageData.joinSep msgs "\n"}"

def proveZero (rs : Rules) (x : Expand) : MetaM Expr := do
  let (n, s) ← ((polyNorm rs 0 x.poly).run {}).run' {}
  checkBuckets s
  let p := x.pf.trans n.eqn
  let some t := n.val | return p.proof
  return (p.trans (cancelAll 0 s.size t)).proof

def proveEq (rs : Rules) (x y : Expr) : MetaM Expr := do
  let b := expandNeg (useL ``minus #[y]) y (← expandExpr #[] y)
  let pf ← proveZero rs ((← expandExpr #[] x).plus b)
  return useL ``done #[x, y, pf]

end

section

/-! Input preprocessing. -/

def closed (e : Expr) : MetaM Expr := do
  let e ← instantiateMVars e
  if e.hasMVar then throwError "tensor_ring: unexpected metavariables"
  return e

/-- Attempt to use standard defeq instances for implicit arguments.
Keep new dependencies scoped—the transform cache may reuse results across binders. -/
def standard (root : LocalContext) (ty x : Expr) : MetaM Expr := do
  unless (← isClass? ty).isSome do return x
  let .some y ← trySynthInstance ty | return x
  let y ← instantiateMVars y
  if y.hasMVar then return x
  for f in (collectFVars {} y).fvarIds do
    unless root.contains f || (x.abstract #[mkFVar f]).hasLooseBVars do return x
  if ← withImplicit (isDefEq y x) then return y
  return x

def stdStep (root : LocalContext) (e : Expr) : MetaM TransformStep := do
  unless e.isApp do return .done e
  let mut f := e.getAppFn
  let mut ty ← inferType f
  for arg in e.getAppArgs do
    unless ty.isForall do ty ← whnf ty
    let .forallE _ d b bi := ty | return .done e
    let arg ← if bi.isExplicit then pure arg else standard root d arg
    f := mkApp f arg
    ty := b.instantiate1 arg
  return .done f

def preprocess (bang : Bool) (e : Expr) : MetaM Expr := do
  let e ← tidy (← closed e)
  if !bang then return e
  let e ← tidy (← Sym.unfoldReducible e)
  let e ← transform e (post := stdStep (← getLCtx))
  closed (← tidy e)

/-! Parse rules. -/

def checkUses (xs es : Array Expr) : MetaM Unit := do
  for x in xs do
    unless es.any (fun e => (e.abstract #[x]).hasLooseBVars) do
      throwError "variable {x} not used in pattern"

section
variable [Ctx]

partial def factors (e : Expr) : MetaM (Tree Expr) := do
  let some (x, y) ← asMul? e | return .leaf (wrap e)
  let t := Tree.pair (← factors x) (← factors y)
  checkSize 1 t.size
  return t

partial def parseRule (rs : Rules) (pf : Expr) (params : Array Expr)
    (lhs rhs : Expr) (doms xs : Array Expr := #[]) : MetaM Rules := do
  let abstract e := Expr.abstract e params
  if let some (ty, d, f) := asSum? lhs then
    checkIndex xs ty d
    return ← withLocalDeclD `i ty fun x =>
      parseRule rs pf params (f.beta #[x]) rhs (doms.push (abstract d)) (xs.push x)
  let t ← factors lhs
  if xs.isEmpty && t.size == 1 then
    let neg := rhs.isAppOfArity ``Neg.neg 3
    let lhs := wrap lhs
    let rhs := wrap (if neg then rhs.appArg! else rhs)
    checkUses params #[lhs]
    checkUses params #[rhs]
    return { rs with symm := rs.symm.push ⟨pf, params.size, abstract lhs, abstract rhs, neg⟩ }
  else
    let ys := params ++ xs
    checkUses ys t.list.toArray
    let r := ⟨pf, params.size, doms.toList, t.map (·.abstract ys), abstract rhs⟩
    return { rs with contract := rs.contract.push r }

def addRule (bang : Bool) (K : Expr) (rs : Rules) (pf : Expr) : MetaM Rules := do
  let ty ← preprocess bang (← inferType pf)
  forallTelescope ty fun params body => do
    let some (α, lhs, rhs) := body.eq? | throwError "rule must be a (∀-)equality, got {ty}"
    unless ← isDefEq α K do throwError "rule for {α}, expected {K}"
    parseRule rs pf params lhs rhs

end

def mkDivision (K : Expr) : MetaM Division := do
  let inv ← closed (← mkAppOptM ``Inv.inv #[some K, none])
  return ⟨← tidy inv, ← closed (← mkAppOptM ``div_eq_mul_inv #[some K, none])⟩

def solve (bang : Bool) (goal : Expr) (base? : Option Expr) (pfs : Array Expr) : MetaM Expr :=
  withNewMCtxDepth do
    let some (K, x, y) := (← preprocess bang goal).eq? | throwError "expected equality"
    let F ← closed (base?.getD K)
    checkSmall K
    checkSmall F
    let s ← closed (← mkAppOptM ``Scalars.mk #[some K, none, some F, none, none, none])
    let div ← if base?.isSome then pure none else pure (some (← mkDivision K))
    let _ctx : Ctx := ⟨← tidy s, F, div⟩
    let rs ← (← pfs.mapM closed).foldlM (addRule bang K) {}
    let proof := Lean.ShareCommon.shareCommon (← closed (← proveEq rs x y))
    let lctx ← getLCtx
    if proof.hasLooseBVars || (collectFVars {} proof).fvarIds.any (fun i => !lctx.contains i) then
      throwError "tensor_ring: internal error (free variable)"
    return proof

public section
open Lean.Elab Tactic

/-- Normalize polynomial scalar equality with finite sums, modulo dummy-index
renaming and optional rules (symmetries and contractions).  -/
scoped syntax (name := tensorRing)
  "tensor_ring" (&" over " term:max)? (" [" term,* "]")? : tactic

/-- `tensor_ring` with extra normalization of reducible defs and instances. -/
scoped syntax (name := tensorRingBang)
  "tensor_ring!" (&" over " term:max)? (" [" term,* "]")? : tactic

def run (bang : Bool) (b : Option Term) (pfs : Option (Syntax.TSepArray `term ",")) :
    TacticM Unit := withMainContext do
  let base ← b.mapM fun e => elabTerm e (some (mkSort 1))
  let pfs ← (pfs.map (·.getElems)).getD #[] |>.mapM (fun e => elabTerm e none)
  closeMainGoal ``tensorRing (← solve bang (← getMainTarget) base pfs)

elab_rules : tactic
| `(tactic| tensor_ring $[over $b]? $[[$pfs,*]]?) => run false b pfs
| `(tactic| tensor_ring! $[over $b]? $[[$pfs,*]]?) => run true b pfs

end
end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen
