module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen
public import Mathlib.Data.Matrix.Mul

/-!
# Linear tensor calculations with identities

A prover for small-to-medium component calculations. For example:

```lean
open scoped Matrix

abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℚ

example (A B W : Mat3) (h : W * A = B * W) (ha : Aᵀ = A) (hb : Bᵀ = B) :
    (Wᵀ * W) * A = A * (Wᵀ * W) := by
  tensor_linear [h, ha, hb]

example (T : Fin 3 → Mat3) (g : Mat3)
    (skew : ∀ i, (T i)ᵀ = -T i)
    (cyc : ∀ i j k, T i j k + T j k i + T k i j = 0)
    (h : ∀ k, ∑ i, ∑ j, g i j * T i j k = 0) (k : Fin 3) :
    ∑ i, ∑ j, g i j * T k i j =
    ∑ i, ∑ j, g i j * T j i k := by
  tensor_linear [cyc, skew, h]

example (x y : ℚ) (h : x = 2*y) : y^2 = x*y/2 := by
  tensor_linear [h => [1]]
```

It's an alternative to `tensor_ring`, with:

* more specialized indexing (`Fin` of concrete dimension);
* support for tensor-valued equations, matrix operations;
* relations needn't be symmetries or rewrite rules. E.g. cyclic sums.
  Uses linear algebra: generates consequences in a directed way on the
  fly and checks span membership. Overlaps/inconvenient orientations
  are often OK. Not a decision procedure.

It still uses `tensor_ring` as the algebra backend to check the certificate.

## Inputs

`tensor_linear over F degree 4 unfolding [foo, bar] [rules]` (all four parts optional).

Rules are terms; supply all arguments except index parameters. No metavariables.
The goal and rule types are tensor equations (including scalar) or `∀`
such. Each parameter should be an index variable.

* Scalar type K (not pi), a field of characteristic zero. Or, with
  `over F`, commutative algebra K over such a field F. Both in `Type`.
* Tensor types are K and arrays thereof (pi types, matrices). Index types
  `Fin` with literal dimension; use bare variables and literal indices.
* Operations: additive group, scalar multiplication and `•`, scalar
  numerals, literal natural powers of scalars through exponent 12; sum
  over an entire index type.
* In field mode: simple division (`x / y` as `x * y⁻¹`; inversion evaluated
  on numerals, an atom otherwise).
* With `over F`: e.g. `algebraMap F K (1/2)` or (for F distinct from K)
  `(1/2 : F) • x`. Evaluated for numerals, their inverses, quotients of numerals.
* Matrix (K entries) multiplication, transpose, rows, columns,
  `Matrix.of`, dot product, `mulVec`, `vecMul`, `vecMulVec`.
* Kronecker delta (`if i = j then 1 else 0` with the *standard* decidable
  equality), identity matrix. Limited simplification, like `tensor_ring`.
* `unfolding` to list constants (definitions) to automatically expand
  when encountered as the head of an expression during scalarization.
  Not a recursive simplifier: doesn't unfold inside atoms.
* Outside this syntax (e.g. other definitions): atomic tensors. Matching
  basically syntactic (some defeq, after filtering on head symbol).
  Use consistent syntax.

As with `tensor_ring`, intended for ordinary lemma proofs. Operates on
syntax and constructs raw proof terms assuming standard instances and
operators with their usual types (e.g. homogeneous addition). Avoid exotic,
overloaded or heterogeneous operations; misuse can result in kernel errors
or other bad behavior.

## Search strategy

Scalarize (along with proofs, mostly definitional), associating to each
equation the tensor polynomial for its difference. A monomial can have
dummy indices summed over. We use a simple labelling algorithm to collect
likes (up to renaming dummy indices). Delta can eliminate indices at
this stage.

Each rule's **trigger** is by default the first monomial in its polynomial
(after cancellation). Optionally give one or more triggers by index:
`h => [0,2]` (flat list, left-to-right through distribution, left side of
equation first).

We try to solve for the goal polynomial as a linear combination of
consequences of the rules. Generate these starting with the monomials
in the goal polynomial and trying to match triggers into them. A trigger
matches as a sub-monomial (can use a subset of factors), assigning
parameter indices and respecting internal contractions. Each match
produces a consequence: instantiate the rule, multiply by the leftover
factors and sum. Recurse on all new monomials encountered; do Gaussian
elimination concurrently and stop as soon as the generated rows span the
goal. `degree n` omits newly generated rows where some monomial has
more than n factors, after each normalization.

## Tips and limitations

* For directed rewrite rules, orient with intended trigger first.
  Make sure it can match (every rule parameter occurs), the orientation
  won't create infinite growth, etc. Symmetries are also directed (one
  generator usually enough); supply explicitly. If search terminates
  without solving, reports some residual monomials.
* No trying to guess intermediate terms: if the search needs a new
  monomial to trigger a rule (e.g. inserting identity or expanding a
  term that canceled), try breaking the proof with `calc`.
* As in the Einstein convention, dummy indices in a monomial should each
  occur twice. Others may also work, but the labelling algorithm is meant
  for this case. And contraction matching is incomplete, especially with
  deltas. Use small degrees, simple syntax. There are guards, e.g. 2048
  discovered monomials; see also limitations of `tensor_ring`. As usual,
  some inputs can lead to expensive search or checking, large terms,
  timeouts or stack overflows. Even if it succeeds, consider simplification
  or staging if the certificate checking is slow.
* Slot recognition: treats occurrences of variables typed `Fin <literal>`
  (use this type syntactically), and simple closed literals of that type,
  as index slots on the atom. These can even be nested inside it, e.g.
  indexing a coordinate derivative. Should be able to abstract them
  independently (no dependence typing); beware hidden occurrences as
  well as slots duplicated or missing through definitional reduction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorLinear

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

open Lean Meta

/-! ## Search

The search problem is to derive a tensor identity as a linear combination of
instances of the given ones. An instance as used here plugs a relation into
a wiring diagram: assign indices to its slots, multiply by other factors, sum.

We represent sparse tensor polynomials for search only. Certificates are
checked separately with `tensor_ring`.
-/

meta section

inductive Wire where
  | free (i : Nat)
  | bound (i : Nat)
  deriving Inhabited, BEq, Ord, Hashable

inductive Symbol where
  | atom (id : Nat)
  | delta (dim : Nat)
  deriving Inhabited, BEq, Ord, Hashable

structure Factor where
  key : Symbol
  slots : List Wire
  deriving Inhabited, BEq, Ord, Hashable

/-- Sum over dummies of the product of these tensor components. -/
structure Net where
  dims : Array Nat := #[]
  fs : List Factor := []
  deriving Inhabited, BEq, Ord, Hashable

abbrev Term := Net × Rat
abbrev Tensor := Array Term

def Factor.delta (f : Factor) := f.key matches .delta ..

def Factor.map (f : Factor) (g : Wire → Wire) : Factor :=
  { f with slots := f.slots.map g }

def Wire.rename (g : Nat → Nat) : Wire → Wire
  | .free i => .free i
  | .bound i => .bound (g i)

def Net.mul (a b : Net) : Net :=
  ⟨a.dims ++ b.dims, a.fs ++ b.fs.map (·.map (Wire.rename (a.dims.size + ·)))⟩

def Factor.dummies (f : Factor) : List Nat :=
  f.slots.filterMap fun | .bound i => some i | _ => none

/-- Eliminate delta loops/edges and order surviving boundary deltas. -/
partial def Net.removeDelta (a : Net) : Net := Id.run do
  for f in a.fs do
    if !f.delta then continue
    let [x, y] := f.slots | continue
    if x == y then return Net.removeDelta {a with fs := a.fs.erase f}
    let (.bound i, z) := (if compare x y == .gt then (x, y) else (y, x)) | continue
    let g w := Wire.rename (fun k => if i < k then k-1 else k)
      (if w == .bound i then z else w)
    return Net.removeDelta ⟨a.dims.eraseIdx! i, (a.fs.erase f).map (·.map g)⟩
  return {a with fs := a.fs.map order}
where
  order f :=
    if f.delta && compare f.slots f.slots.reverse == .gt then
      {f with slots := f.slots.reverse}
    else f

/-- BFS of a component from one factor, following ports in order.
For Einstein monomials (each dummy has multiplicity two), this order
is independent of input factor order. -/
partial def walk (fs : List Factor) (root : Factor) : List Factor × List Factor :=
  loop (fs.erase root) [root] root.dummies
where
  loop fs acc
    | [] => (acc, fs)
    | i :: todo =>
      let (more, rest) := fs.partition fun f => f.slots.contains (.bound i)
      let more := more.mergeSort fun x y => (compare x.key y.key).isLE
      loop rest (acc ++ more) (todo ++ more.flatMap Factor.dummies)

def labelled (dims : Array Nat) (fs : List Factor) : Net :=
  let ds := (fs.flatMap Factor.dummies).eraseDups
  ⟨ds.toArray.map (dims[·]!), fs.map (·.map (Wire.rename (ds.idxOf ·)))⟩

partial def components (dims : Array Nat) (fs : List Factor) : List Net := Id.run do
  let root :: _ := fs | return []
  let (first, rest) := walk fs root
  let mut best := labelled dims first
  for f in first.tail do
    let u := labelled dims (walk first f).1
    if compare u best == .lt then best := u
  return best :: components dims rest

def canonical (term : Term) : Term := Id.run do
  let a := term.1.removeDelta
  let mut q := term.2
  let used := a.fs.flatMap Factor.dummies
  for i in [:a.dims.size] do
    if !used.contains i then q := q * a.dims[i]!
  let cs := (components a.dims a.fs).mergeSort (fun x y => (compare x y).isLE)
  return (cs.foldl Net.mul {}, q)

/-- Guard for simple monomial algorithms, also avoiding very large certificate terms. -/
def checkSize (a : Net) : CoreM Unit := do
  if a.fs.length > 32 || a.dims.size > 32 ||
      a.fs.foldl (fun n f => n + f.slots.length) 0 > 128 then
    throwError "tensor_linear monomial too large"

def Tensor.collect (t : Tensor) : CoreM Tensor := do
  let mut ids : Std.HashMap Net Nat := {}
  let mut out := #[]
  for term in t do
    Core.checkSystem "tensor_linear"
    checkSize term.1
    let (a, q) := canonical term
    if let some i := ids[a]? then
      out := out.modify i (fun (b, r) => (b, r + q))
    else
      ids := ids.insert a out.size
      out := out.push (a, q)
  return out.filter (·.2 != 0)

/-! ### Matching a trigger in a discovered monomial -/

structure Rule where
  vars : Array Nat
  poly : Tensor
  triggers : Array Net
  deriving Inhabited

structure Plug where
  args : Array Wire
  context : Net
  deriving Inhabited, BEq, Hashable

def Plug.apply (p : Plug) (r : Rule) : Tensor :=
  let g : Wire → Wire
    | .bound i => .bound (p.context.dims.size + i)
    | .free i => p.args[r.vars.idxOf i]?.getD (.free i)
  r.poly.map fun (a, q) =>
    (⟨p.context.dims ++ a.dims, p.context.fs ++ a.fs.map (·.map g)⟩, q)

/-- Partial relabelling of pattern slots. Dummies inject to dummies
which don't occur in parameters or unused factors. -/
abbrev Lab := List (Wire × Wire)

def matchSlots (vs : Array Nat) (lab : Lab) (xs ys : List Wire) : Option Lab := do
  let mut l := lab
  for x in xs, y in ys do
    if let some z := l.lookup x then
      guard (z == y)
      continue
    match x with
    | .bound .. =>
      guard (y matches .bound ..)
      guard (!(l.any fun it => it.2 == y))
    | .free i =>
      guard (vs.contains i || x == y)
      guard (!(l.any fun it => it.2 == y && (it.1 matches .bound ..)))
    l := (x, y) :: l
  return l

def asPlug (vs : Array Nat) (lab : Lab) (dims : Array Nat) (rest : List Factor) : Option Plug := do
  let args ← vs.mapM (fun v => lab.lookup (.free v))
  let internal := lab.filterMap fun
    | (.bound _, .bound i) => some i
    | _ => none
  guard (!(rest.any fun f => f.dummies.any internal.contains))
  let ds := (Array.range dims.size).filter (!internal.contains ·)
  let g := Wire.rename (ds.idxOf ·)
  return ⟨args.map g, ds.map (dims[·]!), rest.map (·.map g)⟩

partial def Rule.plugs (r : Rule) (target : Net) : CoreM (Array Plug) := do
  let mut out := #[]
  for trigger in r.triggers do
    out ← loop trigger.fs [] target.fs out
  return out
where
  loop xs lab ys out := do
    Core.checkSystem "tensor_linear matching"
    if out.size > 256 then throwError "too many tensor matches"
    let x :: xs := xs |
      if let some p := asPlug r.vars lab target.dims ys then return out.push p
      else return out
    let mut acc := out
    for y in ys.eraseDups do
      if x.key != y.key then continue
      for zs in variants y do
        if let some l := matchSlots r.vars lab x.slots zs then
          acc ← loop xs l (ys.erase y) acc
    return acc
  variants y := if y.delta then [y.slots, y.slots.reverse] else [y.slots]

/-! ### Breadth-first search, Gaussian elimination -/

abbrev Sparse := Std.TreeMap Nat Rat

structure Row where
  /-- monomial coefficients -/
  lhs : Sparse := {}
  /-- certificate coefficients -/
  rhs : Sparse := {}
  deriving Inhabited

def Sparse.axpy (x : Sparse) (c : Rat) (y : Sparse) : CoreM Sparse := do
  let mut z := x
  for (i, r) in y do
    let q := z[i]?.getD 0 + c * r
    if q.num.natAbs.log2 + q.den.log2 > 512 then
      throwError "large coefficients in tensor elimination"
    z := if q == 0 then z.erase i else z.insert i q
  return z

/-- Reduce until we find the first nonzero non-pivot column (or the whole way
when reporting the residual to the user). -/
def Row.reduce (x : Row) (basis : Std.HashMap Nat Row) (full := false) : CoreM Row := do
  let mut x := x
  let mut skip := #[]
  repeat
    let some (i, v) := x.lhs.minEntry? | break
    let some y := basis[i]? |
      if !full then break
      x := {x with lhs := x.lhs.erase i}
      skip := skip.push (i, v)
      continue
    Core.checkSystem "tensor_linear elimination"
    let c := -v / y.lhs[i]!
    x := ⟨← x.lhs.axpy c y.lhs, ← x.rhs.axpy c y.rhs⟩
  return {x with lhs := skip.foldl (fun s (i, v) => s.insert i v) x.lhs}

structure System where
  atoms : Array Net := #[]
  ids : Std.HashMap Net Nat := {}
  basis : Std.HashMap Nat Row := {}
  origins : Array (Nat × Plug) := #[]
  goal : Row := {}

def System.intern (t : Tensor) : StateM System Sparse := do
  let mut v := {}
  for (a, q) in t do
    let i ← modifyGet fun s =>
      if let some i := s.ids[a]? then (i, s)
      else
        let i := s.atoms.size
        (i, {s with ids := s.ids.insert a i, atoms := s.atoms.push a})
    v := v.insert i q
  return v

def System.insert (s : System) (r : Rule) (i : Nat) (p : Plug) (deg : Option Nat) :
    CoreM System := do
  let t ← (p.apply r).collect
  if let some n := deg then
    if t.any (fun term => term.1.fs.length > n) then return s
  let (v, s) := System.intern t s
  let row ← Row.reduce ⟨v, (∅ : Sparse).insert s.origins.size 1⟩ s.basis
  let some (j, _) := row.lhs.minEntry? | return s
  let basis := s.basis.insert j row
  return {s with basis, origins := s.origins.push (i, p), goal := ← s.goal.reduce basis}

structure Piece where
  rule : Nat
  plug : Plug
  coeff : Rat

def System.cert (s : System) : Array Piece :=
  s.goal.rhs.toArray.map fun (i, c) =>
    let (r, p) := s.origins[i]!
    ⟨r, p, -c⟩

def search (goal : Tensor) (rules : Array Rule) (deg : Option Nat) :
    CoreM (Tensor ⊕ Array Piece) := do
  if goal.isEmpty then return .inr #[]
  let (v, s) := System.intern goal {}
  let mut s := {s with goal := {lhs := v}}
  let mut j := 0
  repeat
    let some a := s.atoms[j]? | break
    j := j+1
    if s.atoms.size > 2048 then throwError "too many monomials; check trigger orientation"
    for r in rules, i in [:rules.size] do
      for p in ← r.plugs a do
        s ← s.insert r i p deg
        if s.goal.lhs.isEmpty then return .inr s.cert
  let rest ← s.goal.reduce s.basis true
  return .inl (rest.lhs.toArray.map fun (k, q) => (s.atoms[k]!, q))

end

/-! ## Scalarization -/

public section

variable (K : Type)

/-- Congruence under a projected sum. We use reflexive proofs for zero and
additivity of component projection. -/
theorem sumStep [CommRing K] (d : ℕ) (E : Type) [AddCommMonoid E]
    (f : Fin d → E) (p : E → K) (hz : p 0 = 0) (ha : ∀ x y, p (x + y) = p x + p y)
    (g : Fin d → K) (h : ∀ i, p (f i) = g i) :
    p (∑ i, f i) = ∑ i, g i := by
  let l : E →+ K := ⟨⟨p, hz⟩, ha⟩
  exact (map_sum l f _).trans (Finset.sum_congr rfl fun i _ => h i)

/-- Keep downstream checker from interpreting the inside as more syntax. -/
@[expose] def factor (x : K) : K := x

theorem refl (x : K) : x = x := rfl

theorem unary (f : K → K) (x y : K) (e : x = y) : f x = f y := congrArg f e

theorem binary (f : K → K → K) (x y u v : K) (e : x = y) (h : u = v) :
    f x u = f y v := by rw [e, h]

theorem divStep [Field K] (x y z : K) (e : x * y⁻¹ = z) : x / y = z :=
  (div_eq_mul_inv _ _).trans e

theorem smulStep [CommRing K] (F : Type) [Field F] [Algebra F K]
    (x : F) (y z : K) (e : algebraMap F K x * y = z) : x • y = z :=
  (Algebra.smul_def _ _).trans e

end

meta section

open Qq

class Context where
  /-- The scalar type. -/
  K : Expr
  comm : Expr
  /-- Base field (equal to K in field mode). -/
  F : Expr
  field : Expr
  /-- In algebra mode, the algebra instance. -/
  algebra : Option Expr

variable [Context]

def proofApp (n : Name) (args : Array Expr) : Expr := mkAppN (mkConst n) args
def typed (n : Name) (args : Array Expr) := proofApp n (#[Context.K] ++ args)
def overRing (n : Name) (args : Array Expr) := typed n (#[Context.comm] ++ args)

def rflE (x : Expr) := typed ``refl #[x]

def finTy (n : Nat) : Expr := mkApp (mkConst ``Fin) (mkNatLit n)

def scalar (template : Expr) := template.beta #[Context.K, Context.comm]

def zero := scalar q(fun (K : Type) [CommRing K] => (0 : K))
def negE := scalar q(fun (K : Type) [CommRing K] => (Neg.neg : K → K))
def addE := scalar q(fun (K : Type) [CommRing K] => (HAdd.hAdd : K → K → K))
def subE := scalar q(fun (K : Type) [CommRing K] => (HSub.hSub : K → K → K))
def mulE := scalar q(fun (K : Type) [CommRing K] => (HMul.hMul : K → K → K))

def sumE := scalar q(fun (K : Type) [CommRing K] (d : ℕ) (f : Fin d → K) => ∑ i, f i)
def powE := scalar q(fun (K : Type) [CommRing K] (n : ℕ) (x : K) => x ^ n)
def deltaE := scalar q(fun (K : Type) [CommRing K] (d : ℕ) (i j : Fin d) =>
  if i = j then (1 : K) else 0)

def invE : Expr :=
  let t : Expr := q(fun (F : Type) [Field F] => (Inv.inv : F → F))
  t.beta #[Context.F, Context.field]

def fromBase (x : Expr) : Expr :=
  match Context.algebra with
  | none => x
  | some inst =>
    let t : Expr := q(fun (K : Type) [CommRing K] (F : Type) [Field F] [Algebra F K] (x : F) =>
      algebraMap F K x)
    t.beta #[Context.K, Context.comm, Context.F, Context.field, inst, x]

def negate := mkApp negE
def mul := mkApp2 mulE
def sumFin (d : Nat) (f : Expr) := sumE.beta #[mkNatLit d, f]

inductive Port where
  | var (id : FVarId)
  | lit (dim n : Nat)
  deriving BEq, Hashable

/-- Free index values (including temporary fvars) and atomic tensors.
The latter abstract *each occurrence* of a slot separately. -/
structure Tables where
  slots : Array Expr := #[]
  slotIds : Std.HashMap Port Nat := {}
  atoms : Array Expr := #[]
  atomIds : Std.HashMap Expr Nat := {}
  byHead : Std.HashMap (Expr × Array Nat) (Array Nat) := {}
  /-- subexpressions containing no potential slots -/
  fixed : Std.HashSet Expr := {}

abbrev ParseM := StateT Tables MetaM

def num? (e : Expr) : Option Nat :=
  if e.isAppOfArity ``OfNat.ofNat 3 then (e.getArg! 1).rawNatLit? else none

def finDim? (ty : Expr) : Option Nat := do
  guard (ty.isAppOfArity ``Fin 1)
  num? ty.appArg! <|> ty.appArg!.rawNatLit?

def dimOf (ty : Expr) : MetaM Nat := do
  let t ← withReducible (whnf ty)
  let some d := finDim? t | throwError "expected Fin with literal dimension, got {ty}"
  return d

/-- Recognize fvars of syntactic Fin type and closed Fin numerals. -/
def port? (e : Expr) : MetaM (Option Nat) := do
  if let .fvar id := e then
    return finDim? (← instantiateMVars (← id.getDecl).type)
  if e.isAppOfArity ``OfNat.ofNat 3 && !e.hasLooseBVars &&
      (num? e).isSome && !e.hasFVar then
    return finDim? (e.getArg! 0)
  return none

/-- Intern a free slot or temporary variable. Term is a variable or a closed
literal (see port?). For literals ignore syntactic differences that can come
from the proof argument in the instance. -/
def slotId (e : Expr) : ParseM Nat := do
  let key ← match e with
    | .fvar id => pure (Port.var id)
    | _ =>
      let some n := num? e | throwError "expected index literal"
      let some d := finDim? (e.getArg! 0) | throwError "expected dimension"
      pure (.lit d n)
  modifyGet fun s =>
    if let some i := s.slotIds[key]? then (i, s)
    else
      let i := s.slots.size
      (i, {s with slots := s.slots.push e, slotIds := s.slotIds.insert key i})

/-- Collect slot occurrences (new bvar zero for first occurrence, etc.).
May traverse implicit arguments; cache untouched subexpressions.
Input has no mvars, only slots are recognized. -/
partial def slotsAux (e : Expr) (depth : Nat) :
    StateT (Array (Nat × Nat)) ParseM Expr := Meta.withIncRecDepth do
  if (← getThe Tables).fixed.contains e then return e
  Core.checkSystem "tensor_linear slots"
  let n := (← get).size
  if let some d ← port? e then
    if n >= 128 then throwError "too many slot occurrences"
    let i ← slotId e
    modify (·.push (i, d))
    return .bvar (depth+n)
  let out ← match e with
    | .app f x => pure (mkApp (← slotsAux f depth) (← slotsAux x depth))
    | .lam k t b i => pure (.lam k (← slotsAux t depth) (← slotsAux b (depth+1)) i)
    | .forallE k t b i => pure (.forallE k (← slotsAux t depth) (← slotsAux b (depth+1)) i)
    | .letE k t v b _ => pure (.letE k (← slotsAux t depth) (← slotsAux v depth)
        (← slotsAux b (depth+1)) false)
    | .proj k i b => pure (.proj k i (← slotsAux b depth))
    | .mdata d b => pure (.mdata d (← slotsAux b depth))
    | _ => pure e
  if (← get).size == n then
    modifyThe Tables (fun s => {s with fixed := s.fixed.insert e})
  return out

def atomId (head : Expr) (dims : Array Nat) (tpl : Expr) : ParseM Nat := do
  if let some i := (← get).atomIds[tpl]? then return i
  check tpl
  let key := (if let some n := head.constName? then mkConst n else head, dims)
  let ids := (← get).byHead[key]?.getD #[]
  for i in ids do
    if ← withImplicit (isDefEq (← get).atoms[i]! tpl) then
      modify fun s => {s with atomIds := s.atomIds.insert tpl i}
      return i
  modifyGet fun s =>
    let i := s.atoms.size
    (i, {s with atoms := s.atoms.push tpl,
                atomIds := s.atomIds.insert tpl i,
                byHead := s.byHead.insert key (ids.push i)})

def parseAtom (e : Expr) : ParseM Factor := do
  let (b, slots) ← (slotsAux e 0).run #[]
  let dims := slots.map (·.2)
  let tpl := dims.foldl (fun v d => mkLambda `i .default (finTy d) v) b
  let id ← atomId b.getAppFn dims tpl
  return ⟨.atom id, slots.toList.reverse.map (fun (i, _) => .free i)⟩

def Tables.wire (s : Tables) (ds : Array Expr) : Wire → Expr
  | .free i => s.slots[i]!
  | .bound i => ds[i]!

def Tables.factorE (s : Tables) (ds : Array Expr) (f : Factor) : Expr :=
  let args := (f.slots.map (s.wire ds)).toArray
  match f.key with
  | .atom i => typed ``factor #[s.atoms[i]!.beta args]
  | .delta d => deltaE.beta (#[mkNatLit d] ++ args)

/-- At each scalar node we both parse as a tensor and produce an actual expression
in `tensor_ring` syntax. Mostly these are definitionally equal (no certificate). -/
structure Parsed where
  tensor : Tensor
  old : Expr
  val : Expr
  eqn : Option Expr
  deriving Inhabited

def Parsed.proof (p : Parsed) := p.eqn.getD (rflE p.val)

def Parsed.just (t : Tensor) (e : Expr) : Parsed := ⟨t, e, e, none⟩

def parsedFactor (f : Factor) : ParseM Parsed := do
  return .just #[(⟨#[], [f]⟩, 1)] ((← get).factorE #[] f)

def Parsed.unary (f : Expr) (p : Parsed) (result : Tensor) : Parsed :=
  ⟨result, mkApp f p.old, mkApp f p.val, p.eqn.map fun h =>
    typed ``unary #[f, p.old, p.val, h]⟩

def Parsed.binary (f : Expr) (p q : Parsed) (result : Tensor) : Parsed :=
  ⟨result, mkApp2 f p.old q.old, mkApp2 f p.val q.val,
    if p.eqn.isNone && q.eqn.isNone then none
    else some (typed ``binary #[f, p.old, p.val, q.old, q.val, p.proof, q.proof])⟩

def number (q : Rat) : Tensor := #[({}, q)]
def Tensor.neg (x : Tensor) : Tensor := x.map fun (a, q) => (a, -q)

def Tensor.mul (x y : Tensor) : CoreM Tensor := do
  if x.size * y.size > 2048 then throwError "large tensor expansion"
  let mut z := #[]
  for (a, q) in x do
    for (b, r) in y do
      let p := q*r
      if p.num.natAbs.log2 + p.den.log2 > 512 then throwError "large tensor coefficient"
      let c := a.mul b
      checkSize c
      z := z.push (c, p)
  return z

def Parsed.mul (p q : Parsed) : CoreM Parsed := do
  return p.binary mulE q (← p.tensor.mul q.tensor)

def parsePow (n : Nat) (p : Parsed) : CoreM Parsed := do
  if n > 12 then throwError "tensor exponent too large"
  let mut t := number 1
  for _ in [:n] do t ← t.mul p.tensor
  return p.unary (powE.beta #[mkNatLit n]) t

def Tensor.sumOut (d id : Nat) (t : Tensor) : Tensor :=
  t.map fun (a, q) =>
    let g w := if w == .free id then .bound a.dims.size else w
    (⟨a.dims.push d, a.fs.map (·.map g)⟩, q)

/-- Handles genuine Pi-valued sums as well as scalar sums. When the body
requires only definitional equality and no projection (as, typically,
when a matrix product is lowered), avoid any proof. -/
def parseSum (recFn : Expr → ParseM Parsed) (e : Expr) : ParseM Parsed := do
  let args := e.getAppArgs
  unless args[3]!.isAppOfArity ``Finset.univ 2 do throwError "expected sum over univ"
  let d ← dimOf args[0]!
  let f := args[4]!
  let slots := args.extract 5
  withLocalDeclD `i (finTy d) fun i => do
    let p ← recFn (mkAppN (mkApp f i) slots)
    let t := p.tensor.sumOut d (← slotId i)
    let lam v := mkLambda `i .default (finTy d) (v.abstract #[i])
    let body := lam p.val
    let val := sumFin d body
    if slots.isEmpty && p.eqn.isNone then return .just t val
    let l := mkLambda `x .default args[1]!
    let apply j := mkAppN (.bvar j) slots
    let ha := l (l (rflE (mkApp2 addE (apply 1) (apply 0))))
    let proof := overRing ``sumStep #[mkNatLit d, args[1]!, args[2]!, f, l (apply 0),
      rflE zero, ha, body, lam p.proof]
    return ⟨t, e, val, some proof⟩

def delta (i j : Expr) : ParseM Parsed := do
  let some d ← port? i | throwError "expected literal or variable index, got {i}"
  unless (← port? j).isSome do throwError "expected literal or variable index, got {j}"
  parsedFactor ⟨.delta d, [.free (← slotId i), .free (← slotId j)]⟩

def coefficient? (x : Expr) : Option Rat := do
  if let some n := num? x then return n
  if x.isAppOfArity ``Inv.inv 3 then return (↑(← num? x.appArg!) : Rat)⁻¹
  if x.isAppOfArity ``HDiv.hDiv 6 then
    return (↑(← num? (x.getArg! 4)) : Rat) / ↑(← num? x.appArg!)
  none

/-- A small vocabulary of operations that lower definitionally to component
expressions. We recurse from the root at *scalar* type, lowering along the
way; further definitions can be named for unfolding at this step. -/
partial def parse (defs : Array Name) (e : Expr) : ParseM Parsed := Meta.withIncRecDepth do
  Core.checkSystem "tensor_linear"
  let recFn := parse defs
  let a := e.getAppArgs
  let atom := fun _ : Unit => do parsedFactor (← parseAtom e)
  if e.isHeadBetaTarget then return ← recFn e.headBeta
  if let .letE _ _ v b _ := e.getAppFn then return ← recFn (mkAppN (b.instantiate1 v) a)
  if let .mdata _ f := e.getAppFn then return ← recFn (mkAppN f a)
  let some n := e.getAppFn.constName? | return ← atom ()
  let again i k := recFn (mkAppN a[i]! (a.extract k))
  match n with
  | ``Finset.sum => parseSum recFn e
  | ``Neg.neg =>
    let p ← again 2 3
    return p.unary negE p.tensor.neg
  | ``HAdd.hAdd | ``HSub.hSub =>
    let p ← again 4 6
    let q ← again 5 6
    if p.tensor.size + q.tensor.size > 2048 then throwError "large tensor expansion"
    return if n == ``HAdd.hAdd then p.binary addE q (p.tensor ++ q.tensor)
      else p.binary subE q (p.tensor ++ q.tensor.neg)
  | ``HMul.hMul =>
    if a.size == 6 then return ← (← recFn a[4]!).mul (← recFn a[5]!)
    let some m ← whnfUntil a[0]! ``Matrix | return ← atom ()
    unless a.size == 8 do return ← atom ()
    let d ← dimOf (m.getArg! 1)
    let body := mul (mkApp2 a[4]! a[6]! (.bvar 0)) (mkApp2 a[5]! (.bvar 0) a[7]!)
    recFn (sumFin d (mkLambda `k .default (finTy d) body))
  | ``HSMul.hSMul =>
    if ← isDefEq a[0]! Context.K then
      (← recFn a[4]!).mul (← again 5 6)
    else
      let some inst := Context.algebra | return ← atom ()
      unless ← isDefEq a[0]! Context.F do return ← atom ()
      let y := mkAppN a[5]! (a.extract 6)
      let p ← recFn (mul (fromBase a[4]!) y)
      let proof := overRing ``smulStep
        #[Context.F, Context.field, inst, a[4]!, y, p.val, p.proof]
      return ⟨p.tensor, e, p.val, some proof⟩
  | ``HDiv.hDiv =>
    unless Context.algebra.isNone && a.size == 6 do return ← atom ()
    let p ← recFn (mul a[4]! (mkApp invE a[5]!))
    let proof := typed ``divStep #[Context.field, a[4]!, a[5]!, p.val, p.proof]
    return ⟨p.tensor, e, p.val, some proof⟩
  | ``Inv.inv =>
    if Context.algebra.isNone && a.size == 3 then
      if let some k := num? a[2]! then return .just (number (k : Rat)⁻¹) e
    atom ()
  | ``HPow.hPow =>
    if a.size == 6 && a[1]!.isConstOf ``Nat then
      if let some k := num? a[5]! then return ← parsePow k (← recFn a[4]!)
    atom ()
  | ``OfNat.ofNat =>
    let some k := a[1]!.rawNatLit? | return ← atom ()
    if a.size == 3 then return .just (number k) e
    if k == 0 then return .just (number 0) zero
    if k == 1 && a.size == 5 then
      if (← whnfUntil a[0]! ``Matrix).isSome then return ← delta a[3]! a[4]!
    atom ()
  | ``ite =>
    if a.size == 5 && num? a[3]! == some 1 && num? a[4]! == some 0 then
      if let some (_, i, j) := a[1]!.eq? then return ← delta i j
    atom ()
  | ``DFunLike.coe =>
    if a[4]!.isAppOfArity ``Matrix.of 3 then return ← again 5 6
    if a.size == 6 && a[4]!.isAppOf ``algebraMap && Context.algebra.isSome then
      if let some q := coefficient? a[5]! then
        if ← isDefEq a[1]! Context.F then return .just (number q) e
    atom ()
  | _ =>
    if defs.contains n then
      let some v ← unfoldDefinition? e | throwError "cannot unfold {n}"
      return ← recFn v
    atom ()

def builtins := #[``Matrix.mulVec, ``Matrix.vecMul, ``Matrix.vecMulVec, ``Matrix.transpose,
  ``Matrix.row, ``Matrix.col, ``dotProduct, ``Function.comp]

end

/-! ## Certificates

To solve goal `G = 0`, assemble from search output a witness

`W := ∑ (coeff * ∑ (otherFactors * instantiatedRelation))`.

`W = 0` directly by the supplied equations. Prove `G = W` with tensor_ring.
-/

public section

variable (K : Type) [CommRing K]

theorem mkGoal (x y x' y' : K) (ex : x = x') (ey : y = y') (h : x = y) :
    x' - y' = 0 := by rw [← ex, ← ey, h, sub_self]

theorem finish (x y x' y' w : K) (ex : x = x') (ey : y = y') (hw : w = 0)
    (e : x' - y' = w) : x = y := by
  rw [ex, ey]
  exact sub_eq_zero.mp (e.trans hw)

theorem congrPt (d : ℕ) (E : Type) (x y : Fin d → E) (i : Fin d) (h : x = y) :
    x i = y i := congrFun h i

theorem extPt (d : ℕ) (E : Type) (x y : Fin d → E) (h : ∀ i, x i = y i) : x = y :=
  funext h

theorem scale (x y : K) (e : y = 0) : x * y = 0 := by rw [e, mul_zero]

theorem sum (d : ℕ) (x : Fin d → K) (h : ∀ i, x i = 0) : ∑ i, x i = 0 :=
  Finset.sum_eq_zero (fun i _ => h i)

theorem add (x y : K) (h : x = 0) (h' : y = 0) : x+y = 0 := by rw [h, h', add_zero]

end

meta section

variable [Context]

structure Witness where
  val : Expr
  proof : Expr
  deriving Inhabited

structure Equation where
  lhs : Parsed
  rhs : Parsed
  poly : Tensor

def equation (defs : Array Name) (x y : Expr) : ParseM Equation := do
  let lhs ← parse defs x
  let rhs ← parse defs y
  let poly ← Tensor.collect (lhs.tensor ++ rhs.tensor.neg)
  return {lhs, rhs, poly}

def Equation.val (e : Equation) := mkApp2 subE e.lhs.val e.rhs.val

/-- Peel off a forall binder or a tensor slot. -/
inductive Peel where
  | param (d : Nat) (body : Expr)
  | slot (d : Nat) (type lhs rhs : Expr)
  | scalar (type lhs rhs : Expr)

def peel (eq : Expr) : MetaM Peel := do
  let eq ← whnf eq
  if let .forallE _ t b _ := eq then return .param (← dimOf t) b
  let some (α, lhs, rhs) := eq.eq? | throwError "expected tensor equation, got {eq}"
  if let .forallE _ t b _ ← whnf α then
    if b.hasLooseBVars then throwError "dependent tensor type {α}"
    return .slot (← dimOf t) b lhs rhs
  return .scalar α lhs rhs

def slotEq (type lhs rhs i : Expr) : Expr :=
  mkApp3 (mkConst ``Eq [1]) type (mkApp lhs i) (mkApp rhs i)

structure Lemma where
  rule : Rule
  /-- terms abstracted over slots -/
  witness : Witness
  deriving Inhabited

partial def parseLemma (defs : Array Name) (ts : Option (Array Nat)) (pf eq : Expr)
    (xs : Array Expr := #[]) : ParseM Lemma := Meta.withIncRecDepth do
  match ← peel eq with
  | .param d b =>
    withLocalDeclD `i (finTy d) fun i =>
      parseLemma defs ts (mkApp pf i) (b.instantiate1 i) (xs.push i)
  | .slot d type x y =>
    withLocalDeclD `i (finTy d) fun i =>
      let pf' := proofApp ``congrPt #[mkNatLit d, type, x, y, i, pf]
      parseLemma defs ts pf' (slotEq type x y i) (xs.push i)
  | .scalar α x y =>
    unless ← isDefEq α Context.K do throwError "expected {Context.K}, got {α}"
    let e ← equation defs x y
    let vars ← xs.mapM slotId
    let triggers ← match ts with
      | none => pure ((e.poly.extract 0 1).map (·.1))
      | some ts => ts.mapM fun t => do
          let some (a, _) := e.poly[t]? | throwError "no monomial at index {t}"
          return a
    let proof := overRing ``mkGoal #[x, y, e.lhs.val, e.rhs.val, e.lhs.proof, e.rhs.proof, pf]
    return ⟨⟨vars, e.poly, triggers⟩, ← mkLambdaFVars xs e.val, ← mkLambdaFVars xs proof⟩

def Witness.scale (w : Witness) (x : Expr) : Witness :=
  ⟨mul x w.val, overRing ``scale #[x, w.val, w.proof]⟩

def Witness.add (w v : Witness) : Witness :=
  ⟨mkApp2 addE w.val v.val, overRing ``add #[w.val, v.val, w.proof, v.proof]⟩

def Witness.sum (w : Witness) (d : Nat) : Witness :=
  let lam := mkLambda `i .default (finTy d)
  ⟨sumFin d (lam w.val), overRing ``sum #[mkNatLit d, lam w.val, lam w.proof]⟩

def ratE (q : Rat) : MetaM Expr := do
  let n ← mkNumeral Context.K q.num.natAbs
  let n := if q.num < 0 then negate n else n
  if q.den == 1 then return n
  return mul n (fromBase (mkApp invE (← mkNumeral Context.F q.den)))

def pieceWitness (s : Tables) (lemmas : Array Lemma) (piece : Piece) : MetaM Witness := do
  let w := lemmas[piece.rule]!.witness
  let ctx := piece.plug.context
  let ds := (Array.range ctx.dims.size).map Expr.bvar
  let args := piece.plug.args.map (s.wire ds)
  let mut result : Witness := ⟨mkAppN w.val args, mkAppN w.proof args⟩
  if let x :: xs := ctx.fs.map (s.factorE ds) then
    result := result.scale (xs.foldl mul x)
  result := ctx.dims.foldl Witness.sum result
  if piece.coeff != 1 then
    result := result.scale (← ratE piece.coeff)
  return result

partial def combine (ws : Array Witness) : Witness :=
  if ws.isEmpty then ⟨zero, rflE zero⟩
  else if ws.size == 1 then ws[0]!
  else
    let m := ws.size / 2
    (combine (ws.extract 0 m)).add (combine (ws.extract m))

/-! ## Tactic -/

def report (s : Tables) (t : Tensor) : MetaM MessageData := do
  let msgs ← (t.extract 0 12).mapM fun (a, q) => do
    let decls := a.dims.map (fun d => (`i, fun _ => pure (finTy d)))
    withLocalDeclsD decls fun ds =>
      let fs := a.fs.map fun f =>
        let e := s.factorE ds f
        let e := if e.isAppOfArity ``factor 2 then e.appArg! else e
        m!" * ({e})"
      let vs := ds.toList.map (fun d => m!"∑ {d}, ")
      addMessageContext m!"{MessageData.joinSep vs ""}{q}{MessageData.joinSep fs ""}"
  return m!"{t.size} monomial(s):\n{MessageData.joinSep msgs.toList "\n"}"

structure Input where
  defs : Array Name
  rules : Array (Option (Array Nat) × Expr)
  deg : Option Nat
  base : Option Expr

def closed (e : Expr) : MetaM Expr := do
  let e ← instantiateMVars e
  let ctx ← getLCtx
  if e.hasMVar then throwError "tensor_linear: unexpected metavariable"
  if e.hasLooseBVars || (collectFVars {} e).fvarIds.any (fun i => !ctx.contains i) then
    throwError "tensor_linear internal free variable"
  return e

/-- Definitional normalization on inputs, as in tensor_ring. -/
def tidy (e : Expr) : MetaM Expr := do
  Core.transform (← closed e) (post := fun e =>
    pure (match e with
    | .letE _ _ v b _ => .visit (b.instantiate1 v)
    | .mdata _ b => .done b
    | .const k us => .done (.const k (us.map Level.normalize))
    | _ => if e.isHeadBetaTarget then .visit e.headBeta else .done e))

/-- Produce a new goal (the algebra certificate) and a function from this goal to
the original one. -/
def certificate (input : Input) (x y : Expr) : MetaM (Expr × Expr) := do
  let process : ParseM (Equation × Array Lemma) := do
    let goal ← equation input.defs x y
    let lemmas ← input.rules.mapM fun (ts, pf) => do
      let type ← tidy (← inferType pf)
      parseLemma input.defs ts pf type
    return (goal, lemmas)
  let ((g, lemmas), s) ← process.run {}
  for e in s.atoms do discard <| closed e
  match ← search g.poly (lemmas.map (·.rule)) input.deg with
  | .inl rest => throwError "tensor_linear residual {← report s rest}"
  | .inr cert =>
    let w := combine (← cert.mapM fun p => pieceWitness s lemmas p)
    let goal := mkApp3 (mkConst ``Eq [1]) Context.K g.val w.val
    let pf := overRing ``finish #[x, y, g.lhs.val, g.rhs.val, w.val, g.lhs.proof,
      g.rhs.proof, w.proof]
    return (← closed goal, ← closed pf)

end

meta section

def makeContext (K : Expr) (base : Option Expr) : MetaM Context := do
  let K ← tidy K
  unless ← isDefEq (← inferType K) (mkSort 1) do
    throwError "expected small scalar type, got {K}"
  let comm ← tidy (← synthInstance (mkApp (mkConst ``CommRing [0]) K))
  let F := base.getD K
  let field ← tidy (← synthInstance (mkApp (mkConst ``Field [0]) F))
  let algebra ← base.mapM fun _ => do
    let ty ← mkAppOptM ``Algebra #[some F, some K, none, none]
    tidy (← synthInstance ty)
  return {K, comm, F, field, algebra}

open Lean.Elab

def checkCertificate (base : Option Expr) (goal : Expr) : TermElabM Expr := do
  let syn ← base.mapM Term.exprToSyntax
  let e ← mkFreshExprSyntheticOpaqueMVar goal
  let goals ← Tactic.run e.mvarId! (TensorRing.Gen.run false syn none)
  unless goals.isEmpty do throwError "failed to verify tensor identity"
  closed e

partial def solve (input : Input) (goal : Expr) : TermElabM Expr := Meta.withIncRecDepth do
  match ← peel goal with
  | .param d b =>
    withLocalDeclD `i (finTy d) fun i => do
      mkLambdaFVars #[i] (← solve input (b.instantiate1 i))
  | .slot d type x y =>
    let pf ← withLocalDeclD `i (finTy d) fun i => do
      mkLambdaFVars #[i] (← solve input (slotEq type x y i))
    return proofApp ``extPt #[mkNatLit d, type, x, y, pf]
  | .scalar K x y =>
    let (g, pf) ← withNewMCtxDepth do
      let _ctx ← makeContext K input.base
      certificate input x y
    return mkApp pf (← checkCertificate input.base g)

open Lean.Elab.Tactic

public section

syntax triggerRule := term (" => " "[" num,* "]")?

/-- Solve componentwise tensor identity by sparse search over contraction
consequences of given identities. -/
scoped syntax (name := tensorLinear) "tensor_linear"
  (&" over " term:max)?
  (&" degree " num)?
  (&" unfolding " "[" ident,* "]")? (" [" triggerRule,* "]")? : tactic

elab_rules : tactic
| `(tactic| tensor_linear $[over $F]? $[degree $deg]? $[unfolding [$ds,*]]? $[[$rules,*]]?) =>
  withMainContext do
    let defs ← (ds.map (·.getElems)).getD #[] |>.mapM fun d =>
      realizeGlobalConstNoOverloadWithInfo d
    let rs ← (rules.map (·.getElems)).getD #[] |>.mapM fun rule => do
      let `(triggerRule| $h $[=> [$ts,*]]?) := rule | throwUnsupportedSyntax
      let pf ← closed (← elabTerm h none)
      return (ts.map (fun t => t.getElems.map (·.getNat)), pf)
    let base ← F.mapM fun t => do tidy (← elabTerm t (some (mkSort 1)))
    let goal ← tidy (← getMainTarget)
    let pf ← solve ⟨builtins ++ defs, rs, deg.map (·.getNat), base⟩ goal
    closeMainGoal ``tensorLinear (ShareCommon.shareCommon (← closed pf))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorLinear
