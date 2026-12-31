module

public import OAI.Analysis.AsymptoticField.Tropical.Trop.Internal.Cert

/-!
# Tropical solver search

The search is over
* Horn rules on propositions such as strict positivity of terms,
* LP constraints that activate given certain such propositions, and
* binary disjunctions of comparisons.

For example `x ≤ y` yields the rules:
`x positive → y positive`,
`x positive → log x ≤ log y`.

Crucially we **don't** split over each term's positivity. The intuition,
for nonnegative tropical terms: fix the branches of the disjunctions.
Look for a *least* positivity assignment: propagate and set all terms
not forced positive to zero. In the proposed assignment, we could check
all comparisons on positive terms using an LP in their logs.

In fact we only split on a disjunction when all its non-strict comparisons
have positive left sides — otherwise it would hold in that prospective
model without our doing anything.

This is to get efficient search in our applications; we don't rely on
completeness, and all that a successful search returns is a proof of
contradiction to be checked by the kernel.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters

namespace OAI.Analysis.AsymptoticField

meta section
namespace Tropical.Trop.Internal

open Lean Meta

/-! ## Problem representation -/

public section

abbrev Entries := List (Nat × Int)

structure Form where
  /-- A term of type `L`. -/
  expr : Expr
  /-- Unsorted; one entry per occurrence of a variable. -/
  entries : Entries
  deriving Inhabited

def Form.atom (i : Nat) : Form := ⟨app ``L.atom #[mkRawNatLit i], [(i, 1)]⟩
def Form.zero : Form := ⟨mkConst ``L.zero, []⟩

private def mapCoeffs (f : Int → Int) (v : Entries) : Entries := v.map fun (i, c) => (i, f c)

def Form.neg (x : Form) : Form :=
  ⟨app ``L.neg #[x.expr], mapCoeffs (-·) x.entries⟩

def Form.add (x y : Form) : Form :=
  ⟨app ``L.add #[x.expr, y.expr], x.entries ++ y.entries⟩

def Form.sub (x y : Form) : Form :=
  ⟨app ``L.sub #[x.expr, y.expr], x.entries ++ mapCoeffs (-·) y.entries⟩

def Form.scale (x : Form) (n : Nat) : Form :=
  ⟨app ``L.scale #[mkRawNatLit n, x.expr], mapCoeffs (n * ·) x.entries⟩

def Form.scaleZ (x : Form) (z : Int) : Form :=
  ⟨app ``L.scaleZ #[intE z, x.expr], mapCoeffs (z * ·) x.entries⟩

inductive Rel
  | eq | le | lt
  deriving Inhabited, BEq

structure Constraint where
  x : Form
  rel : Rel
  y : Form
  deriving Inhabited

/--
An LP column stands for a real expression `val`.

Some columns can be **fixed** to separated scalars: `scalar?` is set if the
column represents a scalar, possibly after division by a common positive unit.
Thus the sign of a residual (integer linear combination of fixed columns)
can be checked in separated arithmetic. We ultimately need a Lean proof of
the sign on the original real expressions.
-/
structure Column where
  val : Expr
  scalar? : Option Scalar := none
  deriving Inhabited

/--
Recipes to produce sign proofs for residuals on fixed columns.

Given a residual, we encode its linear combination as a single `Expr` (using
`atom` on the scalar codes for the columns, then `neg`, `add`, `smul`). If we've
calculated that the residual is positive (respectively zero), `certify`
must return a proof of `0 <` (respectively `0 =`) the *same combination* on
the original real expressions (`val` of the columns).

`point?` is the first separation witness, if any, in the residual.
-/
structure Certifier where
  atom : Expr → Expr
  neg : Expr → Expr
  add : Expr → Expr → Expr
  smul : Int → Expr → Expr
  certify (pos : Bool) (point? : Option (Expr × Expr)) (code : Expr) : Expr

/-- Fixed columns represent separated scalars directly (common unit is 1). -/
def Certifier.ordinary : Certifier where
  atom := id
  neg x := app ``Separate.Code.neg #[x]
  add x y := app ``Separate.Code.add #[x, y]
  smul n x := app ``Separate.Code.mul #[Scalar.codeInt n, x]
  certify pos point? x := Scalar.certify pos Scalar.zero.code x point?

/-- Registered tropical term. -/
structure Term where
  val : Expr
  /-- LP column for its logarithm. -/
  col : Nat
  /-- Horn variable number for its nonnegativity. -/
  nn : Nat
  /-- Horn variable number for its positivity. -/
  pos : Nat
  /-- This term is literally zero (after head reduction). -/
  zero : Bool

def Term.form (t : Term) : Form := .atom t.col

inductive Conclusion where
  | atom (i : Nat)
  | lp (c : Constraint)
  | absurd
  deriving Inhabited

/-- If all of the atoms in `deps` (Horn variables) are true we have conclusion
`concl`; its proof given proofs of the dependencies is `proof`. -/
structure Rule where
  deps : List Nat
  concl : Conclusion
  proof : Expr

structure Branch where
  atom : Nat
  type : Expr
  /-- For a non-strict comparison, the LHS positivity to wait for. -/
  wait? : Option Nat
  deriving Inhabited

/-- Binary disjunction (with its proof) that we can branch on. For choices
not yet involved in any conflict: prefer non-deferred ones and then lower
priority numbers. -/
structure Split where
  deferred : Bool
  priority : Nat
  left : Branch
  right : Branch
  proof : Expr
  deriving Inhabited

structure Problem where
  cols : Array Column := #[]
  terms : Array Term := #[]
  nAtoms : Nat := 0
  rules : Array Rule := #[]
  splits : Array Split := #[]
  certifier : Certifier := .ordinary

end

/-- A proof in the search. It may refer to temporary fvars (for branch
assumptions and for the LP environment). The fvars and these proof terms
are only for proof construction; they don't enter the Lean context. -/
structure Proof where
  expr : Expr
  /-- Decision dependency mask for backtracking. -/
  deps : Nat := 0
  /-- Which LP variables occur (to prune the environment term). -/
  used : Nat := 0
  deriving Inhabited

def Proof.app (p q : Proof) : Proof :=
  ⟨mkApp p.expr q.expr, p.deps ||| q.deps, p.used ||| q.used⟩

/-!
## Linear arithmetic

We do incremental feasibility in a dual simplex tableau over rationals,
except constants are rational linear combinations of some fixed columns
(the separated scalars). We work as if the latter live in a linearly
ordered group, with a positive infinitesimal δ below everything (used
for strict inequalities). In the actual proof we need only certify
certain sign queries about these scalars.

Given a conflict we generate a Farkas certificate, using reflection (see
`Cert.lean`). The sparse implementation here is aimed at the nearly
triangular, equality-heavy LPs of the tropical tactic, rather
than general LPs.
-/

/-- Balanced reduction of a nonempty array. -/
partial def tree {α} [Inhabited α] (f : α → α → α) (xs : Array α) : α :=
  go 0 xs.size
where
  go l r :=
    if r ≤ l + 1 then xs[l]!
    else let i := (l + r) / 2; f (go l i) (go i r)

namespace LP

structure Fact where
  c : Constraint
  /-- Proof of the corresponding inequality between the form values. -/
  proof : Proof
  deriving Inhabited

structure Context where
  cols : Array Column
  certifier : Certifier
  env : Expr
  cache : IO.Ref (Std.HashMap Entries Ordering)

def mkContext (p : Problem) : MetaM Context := do
  if p.cols.size > 4096 then throwError "too many tropical terms"
  return ⟨p.cols, p.certifier, .fvar (← mkFreshFVarId), ← IO.mkRef ∅⟩

/-- For a fixed column. -/
def Context.scalar (g : Context) (i : Nat) : Scalar :=
  g.cols[i]!.scalar?.get!

/-- Shape used for residual linear combinations (`cs` nonempty and on fixed columns).
Share it for sign queries, reification of the combination (`Form`), and certification. -/
def residual {α} [Inhabited α] (cs : Entries) (atom : Nat → α)
    (neg : α → α) (add : α → α → α) (smul : Int → α → α) : α :=
  tree add (cs.map fun (i, c) =>
    let x := atom i
    if c == 1 then x
    else if c == -1 then neg x
    else smul c x).toArray

def query (g : Context) (cs : Entries) : MetaM Ordering := do
  if let some o := (← g.cache.get)[cs]? then return o
  let some r := residual cs
      (fun i => some (g.scalar i).val)
      (Option.map P.neg)
      (fun x y => do (← x).add (← y))
      (fun n x => x.bind ((P.int n).mul))
    | throwError "trop: separated arithmetic too large"
  let some o := r.sign | throwError "trop: failed sign query"
  g.cache.modify (·.insert cs o)
  return o

/-! ### Tableau rows

Columns: free (ordinary LP variables), slack (one per constraint),
and constant (separated columns and δ).

A row says a linear expression in the columns is zero. Initially a
constraint `x ≤ y` adds the row

    s + x - y = 0

where the new slack `s` should be nonnegative. Strict inequalities
add δ to this. Equalities instead require `s = 0`. At conflict time
the slack coefficients also serve as dual certificate.
-/

structure Row where
  free : Entries := []
  slack : Entries := []
  consts : Entries := []
  δ : Int := 0
  deriving Inhabited

-- Sparse vectors are sorted; we store only nonzero coefficients.
def insert (i : Nat) (c : Int) : Entries → Entries
  | [] => [(i, c)]
  | e@(j, d) :: es =>
    if i == j then
      let z := c + d
      if z == 0 then es else (i, z) :: es
    else if i < j then (i, c) :: e :: es
    else e :: insert i c es

def mkRow (g : Context) (k : Nat) (c : Constraint) : Row := Id.run do
  let mut r : Row := { slack := [(k, 1)], δ := if c.rel == .lt then 1 else 0 }
  for (i, z) in c.x.entries ++ mapCoeffs (-·) c.y.entries do
    if z == 0 then continue
    if g.cols[i]!.scalar?.isSome then
      r := { r with consts := insert i z r.consts }
    else
      r := { r with free := insert i z r.free }
  return r

def scale (n : Int) (v : Entries) :=
  if n == 1 then v else mapCoeffs (n * ·) v

partial def merge (a b : Int) (x y : Entries) : Entries := go [] x y
where
  go acc x y := match x, y with
    | [], _ => acc.reverseAux (scale b y)
    | _, [] => acc.reverseAux (scale a x)
    | (i, c) :: xs, (j, d) :: ys =>
      if i == j then
        let z := a * c + b * d
        go (if z == 0 then acc else (i, z) :: acc) xs ys
      else if i < j then go ((i, a * c) :: acc) xs y
      else go ((j, b * d) :: acc) x ys

def Row.map (r : Row) (f : Int → Int) : Row :=
  ⟨mapCoeffs f r.free, mapCoeffs f r.slack, mapCoeffs f r.consts, f r.δ⟩

def Row.norm (r : Row) : Row :=
  let gcd n (xs : Entries) := xs.foldl (fun k x => Nat.gcd k x.2.natAbs) n
  let g := gcd (gcd (gcd r.δ.natAbs r.free) r.slack) r.consts
  if g ≤ 1 then r else r.map (· / (g : Int))

/-- Eliminate a variable (nonzero coefficients c, d resp.) from r using s. -/
def elim (c d : Int) (r s : Row) : Row :=
  let a := if d < 0 then -d else d
  let b := if d < 0 then c else -c
  let t : Row := ⟨merge a b r.free s.free, merge a b r.slack s.slack,
    merge a b r.consts s.consts, a * r.δ + b * s.δ⟩
  if a == 1 && c.natAbs == 1 then t else t.norm

def find (i : Nat) : Entries → Int
  | [] => 0
  | (j, c) :: xs => if i == j then c else if i < j then 0 else find i xs

/-! ### Conflict proof

We have obtained a row of the form

    ∑ᵢ wᵢ sᵢ + C + d δ = 0

where

* `wᵢ` is nonnegative for inequality constraints (for equalities, `sᵢ = 0`),
* either `C` (the residual) is positive, or it's zero and `d` is positive.

In the tableau, the row is the weighted sum of the initial rows with weights
`wᵢ` (look at the slack coefficients). In particular,

    ∑ᵢ wᵢ (yᵢ − xᵢ) + C = 0   formally,

and if `d` is positive at least one strict inequality has positive weight.
So we can certify a conflict: take proofs of the contributing comparisons,
take one sign proof about `C` if needed, weight and combine.
-/

def scalarFact (g : Context) (cs : Entries) : MetaM Fact := do
  let o ← query g cs
  if o == .lt then throwError "internal error in trop: bad conflict sign"
  let lt := o == .gt
  let form := residual cs Form.atom Form.neg Form.add (fun n x => x.scaleZ n)
  let u := g.certifier
  let code := residual cs (fun i => u.atom (g.scalar i).code) u.neg u.add u.smul
  let point? := cs.findSome? (fun (i, _) => (g.scalar i).point?)
  let expr := u.certify lt point? code
  return ⟨⟨.zero, if lt then .lt else .eq, form⟩, { expr }⟩

structure SumProof where
  form : Expr
  cost : Nat
  strict : Bool
  proof : Proof
  deriving Inhabited

def weighted (g : Context) (w : Int) (f : Fact) : SumProof := Id.run do
  let x := f.c.x.expr
  let y := f.c.y.expr
  let strict := f.c.rel == .lt
  let (sub1, sub2, leafThm) :=
    if w < 0 then (x, y, ``L.ofEQ')
    else (y, x, match f.c.rel with
      | .le => ``L.ofLE
      | .lt => ``L.ofLT
      | .eq => ``L.ofEQ)
  let n := w.natAbs
  let mut form := app ``L.sub #[sub1, sub2]
  let mut pf := app leafThm #[g.env, x, y, f.proof.expr]
  if n != 1 then
    let k := mkRawNatLit (if strict then n - 1 else n)
    pf := app (if strict then ``L.mulLT else ``L.mulLE) #[g.env, form, pf, k]
    -- Match mulLT's syntax (n.succ) for sharing.
    form := app ``L.scale #[if strict then app ``Nat.succ #[k] else k, form]
  let mut cost := 0
  let mut used := f.proof.used
  for (i, c) in f.c.x.entries ++ f.c.y.entries do
    cost := cost + c.natAbs
    used := used ||| (1 <<< i)
  return ⟨form, cost * n, strict, ⟨pf, f.proof.deps, used⟩⟩

def add (g : Context) (x y : SumProof) : SumProof :=
  let (x, y) := if !x.strict && y.strict then (y, x) else (x, y)
  let thm := if y.strict then ``L.plusBoth else if x.strict then ``L.plusLT else ``L.plusLE
  let p : Proof := { expr := app thm #[g.env, x.form, y.form] }
  ⟨app ``L.add #[x.form, y.form], x.cost + y.cost, x.strict, (p.app x.proof).app y.proof⟩

def conflict (g : Context) (facts : Array Fact) (row : Row) : MetaM Proof := do
  let row := row.norm
  let mut leaves := #[]
  for (i, w) in row.slack do
    leaves := leaves.push (weighted g w facts[i]!)
  if !row.consts.isEmpty then
    leaves := leaves.push (weighted g 1 (← scalarFact g row.consts))
  let s := tree (add g) leaves
  unless s.strict do throwError "internal error in trop: non-strict conflict"
  -- Often the same base can be used for multiple conflicts.
  let k := max 12 (s.cost.log2 + 1)
  if k * (1 + s.proof.used.log2) > 262144 then
    throwError "trop: certificate numbers too large"
  let expr := app ``L.conflict #[g.env, s.form, s.proof.expr, mkRawNatLit (1 <<< k), okE]
  return { s.proof with expr }

/-! ### Incremental simplex -/

/--
Initially all variables are nonbasic (assigned zero, except constants).
A row is stored under its basic variable.

* Slack-basic rows involve only slacks and constants, and are kept in
  reduced form (no other basic variable appears).
* Free-basic rows are triangular: the first free variable is the basic one.
  Once a free variable becomes basic, its row need never be changed.
-/
structure Table where
  facts : Array Fact
  free : Array (Option Row)
  slack : Array (Option Row)
  active : Nat := 0  -- basic slacks

def empty (g : Context) : Table :=
  { facts := #[], free := Array.replicate g.cols.size none, slack := #[] }

def sign (g : Context) (r : Row) : MetaM Ordering := do
  if !r.consts.isEmpty then
    let o ← query g r.consts
    if o != .eq then return o
  return compare r.δ 0

-- Dual simplex, with zero costs; Bland rule (prefer higher indices).
def pivot (i j : Nat) (r : Row) (t : Table) (dirty : Nat) : Table × Nat := Id.run do
  let d := find j r.slack
  let mut rows := t.slack.set! i none
  let keep := t.active ^^^ (1 <<< i)
  let mut dirty := dirty
  let mut todo := keep
  while todo != 0 do
    let k := todo.log2
    let bit := 1 <<< k
    todo := todo ^^^ bit
    let s := rows[k]!.get!
    let c := find j s.slack
    if c != 0 then
      rows := rows.set! k (some (elim c d s r))
      dirty := dirty ||| bit
  -- The entering slack j is now feasible.
  return ({ t with slack := rows.set! j (some r), active := keep ||| (1 <<< j) }, dirty)

/-- Restore feasibility (dirty mask tracks slacks to check) or find conflict. -/
def restore (g : Context) (t : Table) (dirty : Nat) : MetaM (Except Proof Table) := do
  let mut t := t
  let mut dirty := dirty
  while dirty != 0 do
    Core.checkSystem "trop"
    let i := dirty.log2
    dirty := dirty ^^^ (1 <<< i)
    let r := t.slack[i]!.get!
    let o ← sign g r
    if o == .eq then continue
    -- Up to a sign, the row has positive constant term. Look for
    -- a slack that can grow from zero to compensate (not constrained
    -- to zero; negative coefficient w.r.t. this orientation).
    let neg := o == .lt
    let canGrow (j : Nat) (c : Int) :=
      decide (c < 0) != neg && t.facts[j]!.c.rel != .eq
    if canGrow i (find i r.slack) then continue -- slack i already feasible
    let mut enter := none
    for (j, c) in r.slack do
      if canGrow j c then enter := some j
    let some j := enter | return .error (← conflict g t.facts (if neg then r.map (-·) else r))
    (t, dirty) := pivot i j r t dirty
  return .ok t

def assertFact (g : Context) (t : Table) (f : Fact) : MetaM (Except Proof Table) := do
  let k := t.facts.size
  let t := { t with facts := t.facts.push f, slack := t.slack.push none }
  let mut r := mkRow g k f.c
  repeat
    let (i, c) :: _ := r.free | break
    let some s := t.free[i]! | return .ok { t with free := t.free.set! i (some r) }
    r := elim c s.free.head!.2 r s
  -- No free variables left. Eliminate the basic slacks
  -- (this doesn't introduce new basic slacks).
  for (i, _) in r.slack do
    if let some s := t.slack[i]! then
      r := elim (find i r.slack) (find i s.slack) r s
  let bit := 1 <<< k
  restore g { t with slack := t.slack.set! k (some r), active := t.active ||| bit } bit

/-! ### Closing a proof -/

open Qq in
def mkEnv (g : Context) (mask : Nat) : Expr := Id.run do
  let mut leaves := #[]
  let mut mask := mask
  let leaf := mkApp (mkConst ``Lean.RArray.leaf [.zero]) realE
  while mask != 0 do
    let i := mask.log2
    leaves := leaves.push (i, mkApp leaf g.cols[i]!.val)
    mask := mask ^^^ (1 <<< i)
  if leaves.isEmpty then
    -- If the certificate used no columns, env may still be needed.
    return q(fun (_ : ℕ) => (0 : ℝ))
  -- Leaves are indexed in descending order. Carry the min index
  -- in each subtree; the branch pivot is the min in the higher half.
  let branch := mkApp (mkConst ``Lean.RArray.branch [.zero]) realE
  let r := tree (fun x y => (y.1, mkApp3 branch (mkRawNatLit x.1) y.2 x.2)) leaves
  return mkApp2 (mkConst ``Lean.RArray.get [.zero]) realE r.2

def close (g : Context) (p : Proof) : Expr :=
  p.expr.replaceFVar g.env (mkEnv g p.used)

end LP

/-! ## Proof search -/

namespace Search

structure Message where
  c : Conclusion
  proof : Proof
  deriving Inhabited

structure Context where
  terms : Array Term
  watchers : Array (Array Rule)
  splits : Array Split
  lp : LP.Context
  score : IO.Ref (Array Nat)
  phase : IO.Ref Nat

structure State where
  known : Array (Option Proof)
  tab : LP.Table

def fire? (known : Array (Option Proof)) (r : Rule) : Option Message := do
  let mut p := { expr := r.proof }
  for i in r.deps do p := p.app (← known[i]!)
  return ⟨r.concl, p⟩

/-- Horn propagation followed by asserting new LP constraints. -/
def propagate (g : Context) (s : State) (seed : Array Message) :
    MetaM (Except Proof State) := do
  let mut known := s.known
  let mut facts := #[]
  let mut queue := seed
  let mut i := 0
  while i < queue.size do
    let m := queue[i]!
    i := i + 1
    match m.c with
    | .atom j =>
      if known[j]!.isNone then
        known := known.set! j (some m.proof)
        for r in g.watchers[j]! do
          if let some msg := fire? known r then queue := queue.push msg
    | .lp c => facts := facts.push ⟨c, m.proof⟩
    | .absurd => return .error m.proof
  let mut tab := s.tab
  for f in facts do
    match ← LP.assertFact g.lp tab f with
    | .ok t => tab := t
    | .error p => return .error p
  return .ok ⟨known, tab⟩

def ready (s : State) (b : Branch) : Bool :=
  s.known[b.atom]!.isNone && b.wait?.all (fun i => s.known[i]!.isSome)

def stuck (g : Context) (s : State) : MetaM Proof := do
  let missing := g.terms.filter fun t => s.known[t.nn]!.isNone
  let mut msg := m!"trop could not derive a contradiction"
  if missing.size != 0 then
    msg := msg ++ m!"\nTerms not known nonnegative (showing up to 10):"
    for t in missing[:10] do msg := msg ++ m!"{indentExpr t.val}"
  throwError msg

-- Prefer splits that have been involved in more conflicts.
def pick (g : Context) (s : State) : MetaM (Option Nat) := do
  let mut best := 0
  let mut pick := none
  let score ← g.score.get
  for i in [:g.splits.size] do
    if score[i]! ≥ best then
      let d := g.splits[i]!
      if ready s d.left && ready s d.right then
        best := score[i]! + 1
        pick := some i
  return pick

def bump (score : Array Nat) (deps : Nat) : Array Nat := Id.run do
  let mut xs := score
  let mut bits := deps
  while bits != 0 do
    let i := bits.log2
    bits := bits ^^^ (1 <<< i)
    xs := xs.modify i (· + 1)
  return xs

/--
Depth-first splitting with dependency tracking. A branch proof that
doesn't use the decision can be returned as-is.
-/
partial def go (g : Context) (s : State) (seed : Array Message) :
    MetaM Proof := withIncRecDepth do
  match ← propagate g s seed with
  | .error pf =>
    g.score.modify fun xs => bump xs pf.deps
    return pf
  | .ok s =>
    let some i ← pick g s | stuck g s
    let d := g.splits[i]!
    let bit := 1 <<< i
    let run (b : Branch) : MetaM (Bool × Proof) := do
      let x := Expr.fvar (← mkFreshFVarId)
      let p ← go g s #[⟨.atom b.atom, { expr := x, deps := bit }⟩]
      if p.deps &&& bit == 0 then return (false, p)
      let lam := mkLambda `h .default b.type (p.expr.abstract #[x])
      return (true, { p with expr := lam, deps := p.deps ^^^ bit })
    -- Try the branch used last time first.
    let left := (← g.phase.get) &&& bit == 0
    let (used, p₁) ← run (if left then d.left else d.right)
    if !used then return p₁
    g.phase.modify (· ^^^ bit)
    let (used, p₂) ← run (if left then d.right else d.left)
    if !used then return p₂
    let (l, r) := if left then (p₁, p₂) else (p₂, p₁)
    let p : Proof := { expr := app ``Steps.cases_or #[d.left.type, d.right.type, d.proof] }
    return (p.app l).app r

def earlier (x y : Split) : Bool :=
  if x.deferred != y.deferred then y.deferred else x.priority ≤ y.priority

/-- Build a proof of False. -/
public def refute (p : Problem) : MetaM Expr := do
  let mut watchers := Array.replicate p.nAtoms #[]
  let mut seed := #[]
  for r in p.rules do
    if r.deps.isEmpty then seed := seed.push ⟨r.concl, { expr := r.proof }⟩
    for i in r.deps.eraseDups do watchers := watchers.modify i (·.push r)
  let lp ← LP.mkContext p
  let score ← IO.mkRef (Array.replicate p.splits.size 0)
  let phase ← IO.mkRef 0
  let g := ⟨p.terms, watchers, p.splits.mergeSort earlier, lp, score, phase⟩
  let proof ← go g ⟨Array.replicate p.nAtoms none, LP.empty lp⟩ seed
  return LP.close lp proof

end Search
end Tropical.Trop.Internal

end

end OAI.Analysis.AsymptoticField
