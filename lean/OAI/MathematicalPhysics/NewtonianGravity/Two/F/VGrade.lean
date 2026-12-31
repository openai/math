module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.F.Grade
public import OAI.MathematicalPhysics.NewtonianGravity.Two.F.VGradeCert

/-!
# The `vgrade` tactic

Vector version of `grade` (see `OAI.MathematicalPhysics.NewtonianGravity.Two.F.Grade` for the scalar story).
Polynomial and rational algebra in `Ul ℝ`, also with vector variables in `Ul E`.
Includes **approximate rewrites** with error terms at different grades.
Useful for leading-order cancellation, perturbative calculations, and exact identities.

```lean
open OAI.MathematicalPhysics.NewtonianGravity Gauge Ul
variable [World] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (g : Gauge (Ul ℝ)) (A B C D M : Ul (E →L[ℝ] E)) (x : Ul E)

example (hA : un (A - M * C) ≺⟦g⟧ 1) (hB : un (B - D) ≺⟦g⟧ 1)
    (hC : un C ≼⟦g⟧ 1) (hD : un D ≼⟦g⟧ 1) (hM : un M ≼⟦g⟧ 1)
    (hx : un x ≼⟦g⟧ 1) (h : C * D = 1) :
    un (A * B - M) ≺⟦g⟧ 1 ∧
    un (uclm A (uclm B x) - uclm M x) ≺⟦g⟧ 1 := by
  vgrade [hA, hB, hC, hD, hM, hx, h]
```

## Use

`vgrade [hints]`, or `vgrade hs [hints]` with scale (`hs : s.Small` or
`hs : s 1 ≺⟦g⟧ 1`; powers of `s` with concrete rational exponents can be used).
Optional suffix `unfolding [names]`. As for `grade` (without `varying`).

* Terms in `Ul E` (`E : Type`, real normed spaces). Scalar if `E` is `ℝ`.
  Assume conventional instances, including for arithmetic; spaces like products and
  real CLMs on spaces of the same kind; reducible space aliases; one `World`.
  May get kernel errors otherwise.
* Hints (terms of proof):
  * `x = y`: rewrite `x` as `y`;
  * `un (x - y) ≼ w`: rewrite `x` as `y` + an error with that bound;
  * `un x ≼ w` (`x` not syntactically a subtraction): treat `x` as atomic with bound.
  * Both bound forms also with `≺`, `≍`; `un` can be omitted if lhs scalar without `un` head.
* Goals: equality, disequality, comparison. Both hints and goals can be conjunctions.
* Matching for hints: as `grade` (syntactic modulo some implicit args, last hint wins).
  Write acyclic hints. Uses a matching hint in preference to unfolding or expanding
  the expression. In particular giving the bound on a compound expression can inhibit
  cancellation. Avoid loops, including via associativity (hints on words).
* Intended for *small* algebraic manipulations. Control expansion, e.g., introduce bounds
  or work in stages so there aren't too many monomials. This does full polynomial expansion
  including all error cross-terms.

## Scope

* Vector space operations (`0`, `+`, `-`, `•`), also scalar arithmetic (`*`, division,
  Nat powers, etc., as `grade`). No special support for `max`.
* `uclm` (bilinearity). E.g., use `unfolding [uarea]` to use bilinearity of `uarea`;
  for additional relations (e.g., alternating), might need hints on individual monomials.
* Multiplication `*` and identity `1` on endomorphisms and their action.
* `Ul.pair`, `Ul.fst`, `Ul.snd`, projecting from pairs. But *not* splitting Prod-valued
  atoms into their components. To prove eta-style goals, try projecting first.
* Standard constants bounded automatically. `un x` (or `|x|` for scalar `x`) in an expression
  is treated as an atom after grading `x` (even if it cancels). But at the root of a comparison
  goal operand, `un` is treated specially.
* Need exact grade of scalar denominators, right side of comparison goal, both sides for
  equivalence, difference for disequality. For an exact grade look for a single dominant
  term; e.g., the norm of a pair may not get exact grade if components tie. CLM ops and
  projections typically only give upper bounds.

### Matching on vector monomials

Besides matching hints during recursive parsing, we also try them when constructing a vector
monomial (or a scalar atom by an operation on vector monomials). This is still matched against
the literal pattern in the hint (not itself normalized). Tips:

* Ignoring opaque parts, a monomial doesn't contain scalar factors except `1` (the only scalar
  treated as a vector monomial). A pair splits into injections (pair with 0).
* If unfolding, a monomial is typically in terms of the primitive operations (`uclm` etc.),
  unless a part was kept opaque via a hint. E.g., if using `unfolding [uarea]`, you might want
  to supply hints (also) in unfolded form.
* Try writing endomorphism products/applications associated to the right (`uclm A (uclm B x)`).
  Also, hints on `A * B` can work even when followed by more factors or acting on vectors, as
  in example above.
* Best effort: no completeness/confluence; strategy and priority can affect result.
  Overlapping hints, intermediate scalar spaces (scalar result of a projection or application
  is immediately taken out as coefficient), etc., may interfere with reductions.

## Implementation

Ordinary proof terms via `Grade` scalar certificates and `VGradeCert` for vectors.
-/

public meta section

open Lean Meta

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.F.VGrade
open Grade (Fraction Rank Bound Wt diag)
open Grade.Rank

/-! ### Representation

Scalar normal forms, bounds and their arithmetic are Grade's. Vector normal forms are
formal linear combinations of monomials. A vector monomial is an atom or e.g. application,
composition or injection of vector monomials. Any operation returning *scalar* contributes
instead an atom for the scalar ring. To treat a scalar value as vector, its single monomial
is the unit.

We store linear combinations sparsely, sorted by vector monomial id. Proofs only need to
split off the first summand at a time (or recognize a nil value or a monomial).
-/

structure Space where
  e : Expr -- VGradeCert.Space
  real : Bool
deriving Inhabited

structure Mon where
  id : Nat
  x : Expr
  b? : Option Bound -- for un x
deriving Inhabited

/-- Tags enabling reductions at parent nodes. -/
inductive Tag where
  | none
  | one -- endomorphism identity
  | inj (right : Bool) (m : Mon)
  | mul (l r : Mon)
  | endApp (m x : Mon) -- app of an endomorphism
deriving Inhabited

inductive Val where
  | scalar (c : Fraction)
  -- remaining cases for nonscalars
  | atom (m : Mon)
  | nil (x pf : Expr) -- x = 0
  | cons (x : Expr) (c : Fraction) (m : Mon) (t : Val) (pf : Expr)
    -- c not formally zero, pf : Peels x c.x m.x t.x
deriving Inhabited

def Val.x : Val → Expr
  | .scalar c => c.x
  | .atom m => m.x
  | .nil x .. | .cons x .. => x

def Val.setX (x : Expr) : Val → Val
  | .scalar c => .scalar { c with x }
  | .atom m => .atom m -- preserve syntax in monomials for hint matching
  | .nil _ pf => .nil x pf
  | .cons _ c m t pf => .cons x c m t pf

/-- Rewrites. A bound hint applies either to x itself or its difference from a given base;
`viaUn` records whether comparison of that scalar directly (false) or its norm (true). -/
inductive Hint where
  | eq (y pf : Expr)
  | bound (viaUn : Bool) (rank : Rank) (lhs : Expr) (base? : Option Expr) (rhs pf : Expr)

structure State where
  spaces : Std.HashMap Expr Space := {}
  atoms : Std.HashMap Expr Val := {}
  tags : Array Tag := #[.none] -- id 0 reserved for scalar unit
  hints : Std.HashMap Expr Hint := {}
  parsed : Std.HashMap Expr (Option Val) := {}

abbrev M := StateRefT State Grade.M

def Val.scalar! : Val → M Fraction
  | .scalar c => return c
  | _ => throwError "scalar space mismatch"

structure Ctx where
  g : Grade.Context
  unit : Expr -- scalar 1

variable (C : Ctx)

@[inline] def Ctx.mk' (nm : Name) (args : Array Expr) : Expr :=
  mkAppN (mkApp (mkConst (`OAI.MathematicalPhysics.NewtonianGravity.Two.F.VGradeCert ++ nm))
    C.g.world) args

@[inline] def Ctx.cert (nm : Name) (args : Array Expr) : Expr :=
  mkAppN (C.mk' nm #[C.g.g, C.g.s, C.g.frame]) args

def Ctx.norm (A : Space) (x : Expr) := C.mk' `norm #[A.e, x]

def Ctx.one := Grade.oneF C.g

def Ctx.toUn (x : Expr) (b : Bound) : Bound :=
  { b with pf := C.cert `to_un #[b.wt.e, b.rank.e, x, b.pf] }

def Ctx.ofUn (x : Expr) (b : Bound) : Bound :=
  { b with pf := C.cert `of_un #[b.wt.e, b.rank.e, x, b.pf] }

def Ctx.unitMon : Mon :=
  ⟨0, C.unit, C.one.fast?.map (C.toUn C.unit)⟩

def embed (m : Mon) : Val :=
  if m.id == 0 then .scalar C.one else .atom m

def formalZero (c : Fraction) := Grade.isZeroNF c.n.nf

/-! ### Linear combination arithmetic -/

def zero (A : Space) : Val :=
  let x := C.mk' `zero #[A.e]
  if A.real then .scalar { x, n := Est.RN.zero, pf := C.g.ratio `lit0 #[] }
  else .nil x (C.mk' `nil #[A.e])

inductive View where
  | nil (pf : Expr)
  | cons (c : Fraction) (m : Mon) (t : Val) (pf : Expr)

def view (A : Space) : Val → M View
  | .nil _ pf => return .nil pf
  | .cons _ c m t pf => return .cons c m t pf
  | .atom m => return .cons C.one m (zero C A) (C.mk' `atom #[A.e, m.x])
  | .scalar c => do
    if formalZero c then return .nil (← Grade.zeroProof C.g c)
    return .cons c C.unitMon (zero C A) (C.mk' `unit #[c.x])

def via (A : Space) (x pf : Expr) (v : Val) : M Val := do
  if A.real then return .scalar (Grade.rewriteF C.g x pf (← v.scalar!))
  match ← view C A v with
  | .nil h => return .nil x (C.mk' `trans_zero #[A.e, x, v.x, pf, h])
  | .cons c m t h =>
    return .cons x c m t
      (C.mk' `trans_peel #[A.e, x, v.x, c.x, m.x, t.x, pf, h])

/-- Drop a zero coefficient eagerly. -/
def cons (A : Space) (x : Expr) (c : Fraction) (m : Mon) (t : Val) (pf : Expr) :
    M Val := do
  unless formalZero c do return .cons x c m t pf
  via C A x (C.mk' `drop #[A.e, x, c.x, m.x, t.x, pf, ← Grade.zeroProof C.g c]) t

partial def add (A : Space) (x y : Val) : M Val := withIncRecDepth do
  if A.real then return .scalar (← Grade.addF C.g (← x.scalar!) (← y.scalar!))
  checkSystem "vgrade"
  let args := #[A.e, x.x, y.x]
  let z := C.mk' `add args
  match ← view C A x, ← view C A y with
  | .nil h, _ => via C A z (C.mk' `zero_add' (args.push h)) y
  | _, .nil h => via C A z (C.mk' `add_zero' (args.push h)) x
  | .cons c m t hx, .cons d n u hy =>
    if m.id < n.id then
      let pf := C.mk' `add_left (args ++ #[c.x, m.x, t.x, hx])
      return .cons z c m (← add A t y) pf
    if n.id < m.id then
      let pf := C.mk' `add_right (args ++ #[d.x, n.x, u.x, hy])
      return .cons z d n (← add A x u) pf
    let pf := C.mk' `add_both (args ++ #[c.x, d.x, m.x, t.x, u.x, hx, hy])
    cons C A z (← Grade.addF C.g c d) m (← add A t u) pf

partial def smul (A : Space) (k : Fraction) (x : Val) : M Val := withIncRecDepth do
  checkSystem "vgrade"
  let args := #[A.e, k.x, x.x]
  let y := C.mk' `smul args
  if k.x == C.unit || k.x == C.one.x then
    return ← via C A y (C.mk' `one_mul' #[A.e, x.x]) x
  match x with
  | .scalar c => return .scalar (← Grade.mulF C.g k c)
  | .atom m => cons C A y k m (zero C A) (C.mk' `mul_atom args)
  | .nil _ h => return .nil y (C.mk' `mul_nil (args.push h))
  | .cons _ c m t h =>
    let pf := C.mk' `mul_peel (args ++ #[c.x, m.x, t.x, h])
    cons C A y (← Grade.mulF C.g k c) m (← smul A k t) pf

def neg (A : Space) (x : Val) : M Val := do
  if let .scalar c := x then return .scalar (Grade.negF C.g c)
  let args := #[A.e, x.x]
  via C A (C.mk' `neg args) (C.mk' `neg_eq args) (← smul C A (Grade.negF C.g C.one) x)

def sub (A : Space) (x y : Val) : M Val := do
  let args := #[A.e, x.x, y.x]
  via C A (C.mk' `sub args) (C.mk' `sub_eq args) (← add C A x (← neg C A y))

/-- Apply a linear operator: distribute over the sparse sum, performing arbitrary reductions
on each monomial via `act`. -/
partial def map (A B : Space) (f hf : Expr) (act : Mon → M Val)
    (x : Val) : M Val := withIncRecDepth do
  checkSystem "vgrade"
  if let .atom m := x then return ← act m
  let args := #[A.e, B.e, f, hf, x.x]
  let z := mkApp f x.x
  match ← view C A x with
  | .nil h => via C B z (C.mk' `map_nil (args.push h)) (zero C B)
  | .cons c m t h =>
    let pf := C.mk' `map_peel (args ++ #[c.x, m.x, t.x, h])
    via C B z pf (← add C B (← smul C B c (← act m)) (← map A B f hf act t))

def lin (A B : Space) (op : Name) (args : Array Expr) (x : Val) (act : Mon → M Val) :
    M Val :=
  map C A B (C.mk' op args) (C.mk' (op.appendAfter "_lin") args) act x

/-! ### Spaces, monomials and atoms -/

def same (x y : Expr) : MetaM Bool :=
  if x == y then return true else withReducibleAndInstances (isDefEq x y)

def scalar : Space := ⟨mkConst ``VGradeCert.real, true⟩
def prod (A B : Space) : Space := ⟨mkApp2 (mkConst ``VGradeCert.prod) A.e B.e, false⟩
def hom (A B : Space) : Space := ⟨mkApp2 (mkConst ``VGradeCert.hom) A.e B.e, false⟩

def clm? (ty : Expr) : MetaM (Option (Expr × Expr)) :=
  withReducibleAndInstances do
    match_expr (← whnf ty) with
    | ContinuousLinearMap r s _ _ _ e _ _ f _ _ _ _ =>
      if ← same r Grade.realTy <&&> same s Grade.realTy then return some (e, f)
      return none
    | _ => return none

partial def space (ty : Expr) : M Space := withIncRecDepth do
  if let some A := (← get).spaces[ty]? then return A
  let A ← if ← same ty Grade.realTy then pure scalar
    else if let some (e, f) ← clm? ty then pure (hom (← space e) (← space f))
    else do pure ⟨← mkAppOptM ``VGradeCert.Space.mk #[some ty, none, none], false⟩
  modify fun s => { s with spaces := s.spaces.insert ty A }
  return A

def base (x : Expr) : MetaM Expr := do
  let type ← whnfUntil (← instantiateMVars (← inferType x)) ``Ul
  let some type := type | throwError "expected object in Ul: {x}"
  Grade.ensureSame C.g.world type.getAppArgs[0]!
  return type.appArg!

def spaceOf (x : Expr) : M Space := do space (← base C x)

def endo? (x : Expr) : M (Option Space) := do
  let some (e, f) ← clm? (← base C x) | return none
  if ← same e f then return some (← space e)
  return none

def keyOf (x : Expr) : M Expr := do Grade.canonical (← Grade.head x)

def tag (m : Mon) : M Tag := return (← get).tags[m.id]!

/-- Create an atom (scalar or vector). First occurrence wins on bound and tag. -/
def atom (A : Space) (x : Expr) (b? : Option Bound := none) (t : Tag := .none) :
    M Val := do
  let key ← keyOf x
  if let some v := (← get).atoms[key]? then return v
  let v ←
    if A.real then
      pure (Val.scalar (← Grade.newAtom C.g x (b?.map (C.ofUn x))))
    else
      let id := (← get).tags.size
      modify fun s => { s with tags := s.tags.push t }
      pure (Val.atom ⟨id, x, b?⟩)
  modify fun s => { s with atoms := s.atoms.insert key v }
  return v

/-- Unfold a primitive operation into ordinary input syntax for matching. -/
def raw (e : Expr) : MetaM Expr := do
  let some x ← unfoldDefinition? e | throwError "expected definition {e}"
  return x

/-! ### Bounds -/

def Mon.bound (m : Mon) : M Bound := do
  let some b := m.b? | throwError "missing bound for vector monomial{indentExpr m.x}"
  return b

def unary (lossy : Bool) (op : Name) (args : Array Expr) (m : Mon) : Option Bound := do
  let b ← m.b?
  return {
    wt := b.wt
    rank := if lossy then weak.compose b.rank else b.rank
    pf := C.cert (op.appendAfter "_size") (args ++ #[b.wt.e, b.rank.e, m.x, b.pf])
  }

def binary (lossy : Bool) (op : Name) (args : Array Expr) (x y : Expr) (a b : Bound) :
    Bound :=
  let wt : Wt := a.wt + b.wt
  let rank := a.rank.compose b.rank
  let pf := C.cert (op.appendAfter "_size")
    (args ++ #[a.wt.e, b.wt.e, wt.e, a.rank.e, b.rank.e, x, y, a.pf, b.pf, Grade.ttEq])
  ⟨wt, if lossy then weak.compose rank else rank, pf⟩

/-- Grade the norm of a value. At a nil tail, use the supplied weight. -/
partial def bound (A : Space) (x : Val) (atZero : Wt) : M Bound := withIncRecDepth do
  match x with
  | .scalar c => return C.toUn c.x (← Grade.inferBound C.g c atZero)
  | .nil y h =>
    return ⟨atZero, light, C.cert `nil_size #[A.e, atZero.e, y, h]⟩
  | .atom m => m.bound
  | .cons y c m t h =>
    let a := binary C false `smul #[A.e] c.x m.x (← Grade.inferBound C.g c) (← m.bound)
    let b ← bound A t a.wt
    let wt := Grade.wmin a.wt b.wt
    let a ← Grade.relax C.g (C.norm A (C.mk' `smul #[A.e, c.x, m.x])) a wt
    let b ← Grade.relax C.g (C.norm A t.x) b wt
    return ⟨wt, a.rank.add b.rank, C.cert `peel_size
      #[A.e, wt.e, a.rank.e, b.rank.e, y, c.x, m.x, t.x, h, a.pf, b.pf]⟩

/-! ### Projection and pairing -/

abbrev Match := Expr → M (Option Val)

def project (hint : Match) (A B : Space) (right : Bool) (x : Val) : M Val :=
  let op := if right then `snd else `fst
  let D := if right then B else A
  let args := #[A.e, B.e]
  lin C (prod A B) D op args x fun m => do
    let y ← raw (C.mk' op (args.push m.x))
    if let some v ← hint y then return v
    if let .inj side n ← tag m then
      let lemmaName := op.appendAfter (if side then "_inr" else "_inl")
      let v := if right == side then embed C n else zero C D
      return ← via C D y (C.mk' lemmaName (args.push n.x)) v
    atom C D y (unary C true op args m)

def inject (hint : Match) (A B : Space) (right : Bool) (x : Val) : M Val :=
  let op := if right then `inr else `inl
  let args := #[A.e, B.e]
  lin C (if right then B else A) (prod A B) op args x fun m => do
    let y ← raw (C.mk' op (args.push m.x))
    if let some v ← hint y then return v
    atom C (prod A B) y (unary C false op args m) (.inj right m)

def pair (hint : Match) (A B : Space) (z : Expr) (x y : Val) : M Val := do
  let l ← inject C hint A B false x
  let r ← inject C hint A B true y
  let D := prod A B
  via C D z (C.mk' `pair_eq #[A.e, B.e, x.x, y.x]) (← add C D l r)

/-! ### Multiplication and application

Either `mul` or `app` can have associativity moves if its first argument is an endomorphism.
On monomials:

* Try a hint on the entire expression.
* Associate to the right, so e.g. `app (m*n) x` becomes `app m (app n x)`.
* Then if possible eliminate a pair: e.g. `app m (app n x)` with a hint on `m*n`.

The pair move lets hints like `A * B = 1` act deeper inside words.
-/

structure Action where
  op : Name
  args : Array Expr
  left : Space
  right : Space
  out : Space
  /-- Vector space for endomorphism operations when applicable. -/
  base : Space
  endApp : Bool := false

def mul (A : Space) : Action :=
  let D := hom A A
  { op := `mul, args := #[A.e], left := D, right := D, out := D, base := A }

def app (A B : Space) : M Action := do return {
  op := `app
  args := #[A.e, B.e]
  left := hom A B
  right := A
  out := B
  base := A
  endApp := ← same A.e B.e
}

def next? (a : Action) (t : Tag) : Option (Mon × Mon) :=
  match t with
  | .mul n x => if a.op == `mul then some (n, x) else none
  | .endApp n x => if a.endApp then some (n, x) else none
  | _ => none

partial def act (hint : Match) (a : Action) (x y : Val) : M Val :=
  lin C a.left a.out (a.op.appendAfter "'") (a.args.push y.x) x fun m =>
    lin C a.right a.out a.op (a.args.push m.x) y (onMon m)
where
  onMon (m n : Mon) : M Val := withIncRecDepth do
    let z ← raw (C.mk' a.op (a.args ++ #[m.x, n.x]))
    if let some v ← hint z then return v
    let A := a.base.e
    let prod := a.op == `mul
    let tm ← tag m
    let tn ← tag n
    if let .one := tm then
      let pf := C.mk' (if prod then `mul_one_left else `app_one) #[A, n.x]
      return ← via C a.out z pf (embed C n)
    if prod && tn matches .one then
      return ← via C a.out z (C.mk' `mul_one_right #[A, m.x]) (embed C m)
    if let .mul u v := tm then
      let pf := C.mk' (if prod then `mul_assoc' else `app_assoc) #[A, u.x, v.x, n.x]
      let rhs ← act hint a (embed C u) (← act hint a (embed C v) (embed C n))
      return ← via C a.out z pf rhs
    if let some (v, w) := next? a tn then
      if let some t ← hint (← raw (C.mk' `mul #[A, m.x, v.x])) then
        let pf := C.mk' (a.op.appendAfter "_unassoc") #[A, m.x, v.x, w.x]
        return ← via C a.out z pf (← act hint a t (embed C w))
    let b? := binary C true a.op a.args m.x n.x <$> m.b? <*> n.b?
    atom C a.out z b?
      (if prod then .mul m n else if a.endApp then .endApp m n else .none)

/-! ### Parsing -/

abbrev Parse := Expr → M Val

def Parse.coeff (p : Parse) (x : Expr) : M Fraction := do (← p x).scalar!

def viaHint (p : Parse) (A : Space) (x : Expr) : Hint → M Val
  | .eq y pf => do via C A x pf (← p y)
  | .bound viaUn rank lhs base? rhs pf => do
    let b ← Grade.inferBound C.g (← p.coeff rhs)
    let val := if viaUn then C.norm A lhs else lhs
    let cert := C.g.cert `hint #[b.wt.e, rank.e, b.rank.e, val, rhs, pf, b.pf]
    let a : Bound := ⟨b.wt, rank.compose b.rank, cert⟩
    let v ← atom C A lhs (some (if viaUn then a else C.toUn lhs a))
    let some y := base? | return v
    via C A x (C.mk' `error #[A.e, x, y]) (← add C A (← p y) v)

def lookup? (x : Expr) : M (Option Hint) := return (← get).hints[x]?

def ifHint (p : Parse) : Match := fun x => do
  let key ← keyOf x
  if (← lookup? key).isSome then return some (← p key)
  return none

def vectorOps (p : Parse) (A : Space) (x : Expr) : M Val := do
  let hint := ifHint p
  match_expr x with
  | Ul.pair _ e f x₁ x₂ =>
    pair C hint (← space e) (← space f) x (← p x₁) (← p x₂)
  | Ul.fst _ e f y => project C hint (← space e) (← space f) false (← p y)
  | Ul.snd _ e f y => project C hint (← space e) (← space f) true (← p y)
  | uclm _ e f _ _ _ _ m y =>
    act C hint (← app (← space e) (← space f)) (← p m) (← p y)
  | HSMul.hSMul k b d _ c y =>
    if ← same k (Grade.scalarTy C.g.world) <&&> same b d then
      smul C A (← p.coeff c) (← p y)
    else atom C A x
  | Ul.std _ _ y =>
    atom C A x (some ⟨diag 0, weak, C.cert `std_size #[A.e, y]⟩)
  | Ul.un _ e _ y =>
    atom C A x (some (C.toUn x (← bound C (← space e) (← p y) (diag 0))))
  | Gauge.Scale.toFun _ _ _ s q =>
    atom C A x ((← Grade.scaleBound? C.g s q).map (C.toUn x))
  | abs _ _ _ y =>
    if !A.real then return ← atom C A x
    let b ← Grade.inferBound C.g (← p.coeff y)
    let pf := C.g.cert `abs_bound #[b.wt.e, b.rank.e, y, b.pf]
    atom C A x (some (C.toUn x { b with pf }))
  | _ => atom C A x

def arithmetic (p : Parse) (A : Space) (x : Expr) : M Val := do
  match ← Grade.op x, A.real with
  | .add a b, _ => add C A (← p a) (← p b)
  | .sub a b, _ => sub C A (← p a) (← p b)
  | .neg a, _ => neg C A (← p a)
  | .num 0, _ => return zero C A
  | .num 1, false =>
    let some E ← endo? C x | atom C A x
    atom C A x (some ⟨diag 0, weak, C.cert `one_size #[E.e]⟩) .one
  | .mul a b, false =>
    let some E ← endo? C x | atom C A x
    act C (ifHint p) (mul E) (← p a) (← p b)
  | .mul a b, true => return .scalar (← Grade.mulF C.g (← p.coeff a) (← p.coeff b))
  | .inv a, true => return .scalar (← Grade.invF C.g (← p.coeff a))
  | .pow a n, true => return .scalar (← Grade.powF C.g (← p.coeff a) n)
  | .div a b, true =>
    let f ← Grade.mulF C.g (← p.coeff a) (← Grade.invF C.g (← p.coeff b))
    return .scalar (Grade.rewriteF C.g x (Grade.emitW C.g.world `div_eq #[a, b]) f)
  | .num _, true | .nat _, true | .sci .., true => return .scalar (← Grade.parse C.g x)
  | _, _ => vectorOps C p A x

partial def parse (x : Expr) : M Val := withIncRecDepth do
  -- Don't replace the expression by its key: the key may be a generated
  -- monomial with type in less convenient form for instance synthesis.
  let x ← Grade.head x
  let key ← keyOf x
  if let some v := (← get).parsed[key]? then
    if let some v := v then return v
    throwError "cyclic hints at{indentExpr x}"
  checkSystem "vgrade"
  modify fun s => { s with parsed := s.parsed.insert key none }
  let A ← spaceOf C x
  let v ←
    if let some h ← lookup? key then viaHint C parse A x h
    else if let some y ← Grade.unfoldHere? C.g x then parse y
    else arithmetic C parse A x
  let v := v.setX x
  modify fun s => { s with parsed := s.parsed.insert key (some v) }
  return v

/-! ### Goals and hints -/

-- Extend Grade.claimOf to allow vector (dis)equalities.
partial def claimOf (world type : Expr) : MetaM Grade.Claim := withIncRecDepth do
  let heads := [``Eq, ``Ne, ``Gauge.LE, ``Gauge.LT, ``Gauge.Eqv, ``And]
  let p ← whnfHeadPred type (fun e => return !(heads.any e.isAppOf))
  match_expr p with
  | Eq _ x y => return .eq x y
  | Ne _ x y => return .ne x y
  | And a b => return .and a b (← claimOf world a) (← claimOf world b)
  | _ => Grade.claimOf world type

def record (x : Expr) (hint : Hint) : M Unit := do
  let key ← keyOf x
  modify fun s => { s with hints := s.hints.insert key hint }

def register (pf : Expr) : Grade.Claim → M Unit
  | .eq x y => record x (.eq y pf)
  | .cmp rank g x y => do
    Grade.ensureSame C.g.g g
    let (viaUn, lhs) :=
      match_expr ← Grade.head x with
      | Ul.un _ _ _ v => (true, v)
      | _ => (false, x)
    let h := fun base? => Hint.bound viaUn rank lhs base? y pf
    let z ← Grade.head lhs
    if z.isAppOf ``HSub.hSub then
      if let .sub a b ← Grade.op z then return ← record a (h (some b))
    record lhs (h none)
  | .and _ _ l r => do
    register (.proj ``And 0 pf) l
    register (.proj ``And 1 pf) r
  | .ne .. => throwError "disequality hint not supported"

/-- Diagnosis: display initial terms on grading failure. -/
def report (v : Val) : M MessageData := go 4 v
where
  go : Nat → Val → M MessageData
    | _, .nil .. => return m!""
    | _, .atom m => return m!"\nmonomial {m.x}"
    | _, .scalar c => return m!"\nscalar numerator:{← Grade.leading c.n}"
    | 0, _ => return m!"\n(terms omitted)"
    | n+1, .cons _ c m t _ =>
      return m!"\nmonomial {m.x}, coefficient numerator:{← Grade.leading c.n}{← go n t}"

def estimate (x : Expr) (atZero : Wt) : M (Val × Bound) := do
  if (← lookup? (← keyOf x)).isNone then
    match_expr (← Grade.head x) with
    | Ul.un _ e _ y =>
      let v ← parse C y
      return (v, ← bound C (← space e) v atZero)
    | _ => pure ()
  let v ← parse C x
  return (v, ← Grade.inferBound C.g (← v.scalar!) atZero)

def tightNeeded (v : Val) (b : Bound) : M Unit := do
  unless b.rank == tight do
    throwError "need exact grade, got {toString b}.{← report v}"

def prove : Grade.Claim → M Expr
  | .and a b l r => do
    return mkApp4 (mkConst ``And.intro) a b (← prove l) (← prove r)
  | .eq x y => do
    let A ← spaceOf C x
    let v ← sub C A (← parse C x) (← parse C y)
    let .nil h ← view C A v | throwError "nonzero normal form.{← report v}"
    return C.mk' `target #[A.e, x, y, h]
  | .ne x y => do
    let A ← spaceOf C x
    let v ← sub C A (← parse C x) (← parse C y)
    let b ← bound C A v (diag 0)
    tightNeeded v b
    return C.cert `target_ne #[A.e, b.wt.e, x, y, b.pf]
  | .cmp rank g x y => do
    Grade.ensureSame C.g.g g
    let (vy, b) ← estimate C y (diag 0)
    tightNeeded vy b
    let (vx, a) ← estimate C x b.wt
    if Grade.wmin a.wt b.wt == b.wt then
      let a ← Grade.relax C.g x a b.wt
      if rank == weak || rank == a.rank then
        let nm := if rank == weak then `goal_le else `goal
        return C.g.cert nm #[b.wt.e, a.rank.e, x, y, a.pf, b.pf]
    throwError "insufficient: left {toString a}, right {toString b}. Left:{← report vx}"

def solve (type : Expr) (hints : Array Expr) (scale? : Option Expr := none)
    (unfold : Array Name := #[]) : MetaM Expr :=
  withNewMCtxDepth <| withTransparency .default <| (go.run' {}).run' {}
where
  go : M Expr := do
    if type.hasExprMVar then throwError "goal has metavariables"
    let w ← synthInstance (mkConst ``World)
    let goal ← claimOf w type
    let hs ← hints.mapM fun pf => do
      return (pf, ← claimOf w (← instantiateMVars (← inferType pf)))
    let g ← match scale? with
      | none => pure (Grade.bareCtx w goal hs)
      | some pf => Grade.scaleCtx w pf
    let ctx := Ctx.mk { g with unfold } (← raw (Grade.oneF g).x)
    for (pf, h) in hs do register ctx pf h
    prove ctx goal

open Elab Tactic

def run (scale : Option Term) (hints : Array Term) (unfold : Array Ident) : TacticM Unit :=
  closeMainGoalUsing `vgrade fun type _ => do
    let hs ← hints.mapM Grade.input
    let scale ← scale.mapM Grade.input
    solve (← instantiateMVars type) hs scale (← unfold.mapM Grade.unfoldName)

/-- Vector version of `grade`; see module docs of `OAI.MathematicalPhysics.NewtonianGravity.Two.F.VGrade`. -/
syntax &"vgrade" " [" term,* "]" (&" unfolding" " [" ident,* "]")? : tactic
/-- Vector version of `grade`; see module docs of `OAI.MathematicalPhysics.NewtonianGravity.Two.F.VGrade`. -/
syntax &"vgrade " term:max " [" term,* "]" (&" unfolding" " [" ident,* "]")? : tactic

elab_rules : tactic
  | `(tactic| vgrade [$[$hs],*] $[unfolding [$[$us],*]]?) =>
    run none hs (us.getD #[])
  | `(tactic| vgrade $s:term [$[$hs],*] $[unfolding [$[$us],*]]?) =>
    run (some s) hs (us.getD #[])

end OAI.MathematicalPhysics.NewtonianGravity.Two.F.VGrade
