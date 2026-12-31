module

public import OAI.MathematicalPhysics.NewtonianGravity.LP
import Std.Data.HashMap.Basic
import Std.Data.HashSet.Basic

/-!
# Polynomial inequality search for `est`

Works on a conjunction of polynomial comparisons plus some binary disjunctions of
comparisons. Linear programming relaxation with a form of relevance-directed RLT (adding
products of valid polynomial constraints). Incomplete. If successful, returns a certificate
of unsatisfiability, for translation into a kernel proof.

Algorithm notes below.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Est.Solver

/-!
## Interface

`solve` maps a Problem to error or Cert (and some stats). The solver manipulates purely
syntactic sign constraints and derivations. It's upstream of the proof-producing part
of the tactic; this algorithm isn't trusted.
-/

-- Sparse polynomials with integer coefficients.
-- For speed, pack exponents in 32-bit lanes. We limit total degree.
public structure Mono where
  val : Nat
deriving Inhabited, BEq

namespace Mono

public instance : Hashable Mono := ⟨fun m => hash (m.val % 1000000007)⟩

public def one : Mono := ⟨0⟩
public def var (i : Nat) : Mono := ⟨1 <<< (32 * i)⟩
public def ofList (l : List (Nat × Nat)) : Mono :=
  ⟨l.foldl (fun x (i, k) => x + (k <<< (32 * i))) 0⟩

public partial def toList (m : Mono) : List (Nat × Nat) :=
  go m.val []
where
  go (n : Nat) (acc : List (Nat × Nat)) : List (Nat × Nat) :=
    if n == 0 then acc
    else
      let i := n.log2 / 32
      let k := n >>> (32 * i)
      go (n - (k <<< (32 * i))) ((i, k) :: acc)

end Mono

/--
A polynomial, used as an unoriented reference direction (up to scalar multiples).
Invariant: the terms are in strict descending lexicographic order (largest-index variable
most significant), coefficients nonzero and relatively prime, leading coefficient positive.
-/
public abbrev Poly := List (Mono × Int)

/-- A sign constraint (nonnegative, positive, or zero) on ± a polynomial. -/
public structure Sign where
  rel : LP.Rel
  neg : Bool := false
deriving Inhabited, BEq

public abbrev Comparison := Poly × Sign

public def onePos : Comparison := ([(.one, 1)], { rel := .gt })

/-- Initial total degrees at most 10^8. The units should include onePos. -/
public structure Problem where
  /-- number of variables -/
  vars : Nat
  units : Array Comparison
  clauses : Array (Comparison × Comparison)
  /-- Pairs of extra polynomial directions, helpful to the search heuristics.
  Both should be nonconstant. -/
  factors : Array (Poly × Poly)
  /-- Additional clauses useful as shortcuts: see `shortcut`. -/
  extras : Array (Comparison × Comparison) := #[]

/-- Inference rules. Antecedents refer to earlier steps by index. -/
public inductive Rule
  | unit (i : Nat)
  | hyp (label : Nat)
  | mul (a b : Nat)
  | sq (p : Poly)
  | times (a : Nat) (p : Poly) -- a equality, multiply by unconstrained polynomial p
  | antisymm (a b : Nat) -- opposite non-strict inequalities imply equality (a orientation)
  | combo (terms : List (Rat × Nat)) -- linear combination (can output .ge even if stronger)
deriving Inhabited

public structure Step where
  fact : Comparison
  rule : Rule
deriving Inhabited

/--
At a leaf we have derived 0 > 0. A fork splits on the given clause (index into clauses
concatenated with extras); its label refers to the new hypothesis in each arm.
-/
public inductive Tree
  | leaf (index : Nat)
  | fork (label : Nat) (clause : Nat) (left right : Tree)
deriving Inhabited

public structure Cert where
  steps : Array Step
  tree : Tree

public structure Stats where
  spent : Nat := 0
  splits : Nat := 0
  pushes : Nat := 0
  maxLevel : Nat := 0
deriving Inhabited, Repr

public structure Result where
  outcome : Except String Cert
  stats : Stats

/-!
## Algorithm

We keep an LP relaxation over polynomials: each monomial is its own LP variable. Strict
inequalities are fine. For example, x≤a, y≤b, x,y≥0, xy>ab is inconsistent; one wants
to add the inequalities y(a−x)≥0, a(b−y)≥0 to make it LP-inconsistent.

We generate **demand pairs** (p,q) of polynomial questions, asking to find out the signs of
p and q and include the resulting sign constraint on p*q. We keep learned sign information,
and a pair can refire as this improves. For focus directions (the original constraint
polynomials and factors from parsing the problem) in particular we may probe for implied sign
information using LP.

Demand heuristic: start from the "hot" nonlinear monomials in the problem (here xy and ab).
Try to hit each of these with further constraints. E.g., to hit xy we can multiply a constraint
involving x (like a−x) by y, or by another constraint involving y. Also try to sign xy itself.
Monomials in the new constraints can in turn be targets in the next round.

Split on disjunctions. Use an agenda to try cheaper reasoning first.
-/

/-! ## Operations -/

private def maxDegree : Nat := 1073741823

private def Mono.degree (m : Mono) : Nat :=
  -- sum of lanes
  m.val % 4294967295

private def Mono.mul (m n : Mono) : Mono := ⟨m.val + n.val⟩

-- Top bit of each lane.
private def mkMask (vars : Nat) : Nat := Id.run do
  let mut w := 0
  for i in [:vars] do w := w ||| (1 <<< (32 * i + 31))
  return w

private def Mono.divProper? (m d : Mono) (mask : Nat) : Option Mono :=
  let q := m.val - d.val
  -- Both have top bits clear; subtraction borrows iff result has a top bit
  -- (when m>d).
  if q != 0 && q &&& mask == 0 then some ⟨q⟩ else none

-- Split for learning sign. If not a square, prefer splitting off an odd factor.
private def Mono.split (m : Mono) (mask : Nat) : Mono × Mono :=
  let odd := m.val &&& (mask >>> 31)
  if odd == 0 then
    let x := m.val / 2
    (⟨x⟩, ⟨x⟩)
  else
    let x := 1 <<< odd.log2
    (⟨x⟩, ⟨m.val - x⟩)

private def Poly.mono (m : Mono) : Poly := [(m, 1)]

private def Poly.degree (p : Poly) : Nat :=
  p.foldl (fun n (m, _) => max n m.degree) 0

private partial def Poly.add (p q : Poly) (acc : Poly := []) : Poly :=
  match p, q with
  | [], _ => acc.reverseAux q
  | _, [] => acc.reverseAux p
  | (a, x) :: p', (b, y) :: q' =>
    if a == b then
      let z := x + y
      Poly.add p' q' (if z == 0 then acc else (a, z) :: acc)
    else if a.val > b.val then Poly.add p' q ((a, x) :: acc)
    else Poly.add p q' ((b, y) :: acc)

-- Only generating small products.
private def Poly.mul (p q : Poly) : Poly :=
  -- No normalization required. In particular, product of primitive is primitive.
  let (p, q) := if p.length > q.length then (q, p) else (p, q)
  p.foldl (fun r (m, x) => Poly.add r (q.map fun (n, y) => (m.mul n, x * y))) []

private def Sign.implies (s t : Sign) : Bool :=
  if s.rel == .eq then t.rel != .gt
  else s.neg == t.neg && (t.rel == .ge || s.rel == t.rel)

private def Sign.holds (s : Sign) (x : Rat) : Bool :=
  let x := if s.neg then -x else x
  match s.rel with
  | .eq => x == 0
  | .ge => x ≥ 0
  | .gt => x > 0

/-! ## State -/

private abbrev Idx := Nat -- index of interned polynomial
private abbrev Atom := Idx × Sign

-- The proof of an established sign constraint.
private structure Receipt where
  sign : Sign
  step : Nat
  deps : Nat -- bitset on hypothesis labels
deriving Inhabited

private structure Cell where
  p : Poly
  degree : Nat
  v : LP.Vec
  known : Option Receipt := none
  watchers : List (Nat × Idx) := [] -- level, partner
  needed : Bool := false
deriving Inhabited

private def Cell.implies (c : Cell) (s : Sign) : Bool :=
  c.known.any (fun f => f.sign.implies s)

private def Cell.eval (c : Cell) (t : LP.Tab) : Rat :=
  c.v.foldl (fun r (i, x) => r + x * t.eval i) 0

-- Jobs have a heuristic priority (level), cheaper first.
private inductive Job
  | hot (m : Mono)
  | pair (a b : Idx)
  | refire (a b : Idx)

private structure Context where
  limit : Nat := 0
  mask : Nat := 0
  clauses : Array (Atom × Atom) := #[]
  extras : Array (Atom × Atom) := #[]
  focus : Array Idx := #[]
  probes : Array Idx := #[]
  hits : Array (Mono × Idx) := #[] -- support of focus
  hitMap : Std.HashMap Mono (List Idx) := {}

private def cap : Nat := 6

private structure State where
  -- global across branches:
  ctx : Context
  steps : Array Step := #[]
  stats : Stats := {}
  -- branch-local:
  depth : Nat := 0
  level : Nat := 0
  dict : Std.HashMap Poly Idx := {}
  cells : Array Cell := #[]
  vars : Std.HashMap Mono Nat := {}
  tab : LP.Tab := .empty
  rows : Array Receipt := #[] -- justification for each LP constraint
  lastProbe : Nat := 0
  jobs : Array (List Job) := Array.replicate (cap + 1) []
  seen : Std.HashSet Mono := {}
  pairs : Std.HashSet (Idx × Idx) := {}

private inductive Stop
  | fail (msg : String)
  | done (deps : Nat) (tree : Tree)

private abbrev M := EStateM Stop State

private def tick (n := 1) : M Unit := do
  modify fun s => { s with stats := { s.stats with spent := s.stats.spent + n } }
  if (← get).stats.spent > (← get).ctx.limit then throw (.fail "search limit reached")

private def cell (i : Idx) : M Cell := return (← get).cells[i]!

private def put (i : Idx) (c : Cell) : M Unit :=
  modify fun s => { s with cells := s.cells.set! i c }

private def var (m : Mono) : M Nat := do
  if let some i := (← get).vars[m]? then return i
  let i := (← get).vars.size
  modify fun s => { s with vars := s.vars.insert m i }
  return i

private def intern (p : Poly) : M Idx := do
  if let some i := (← get).dict[p]? then return i
  let i := (← get).cells.size
  let v ← p.mapM fun (m, x) => return (← var m, x)
  modify fun s => { s with
    cells := s.cells.push { p, degree := p.degree, v }
    dict := s.dict.insert p i }
  return i

private def save (c : Comparison) (deps : Nat) (r : Rule) : M Receipt := do
  let i := (← get).steps.size
  modify fun s => { s with steps := s.steps.push ⟨c, r⟩ }
  return ⟨c.2, i, deps⟩

private def enqueue (level : Nat) (job : Job) : M Unit := do
  if level ≤ cap then
    modify fun s => { s with jobs := s.jobs.modify level (job :: ·) }

private def next? : M (Option (Nat × Job)) := do
  for k in [:(← get).level + 1] do
    if let job :: rest := (← get).jobs[k]! then
      modify fun s => { s with jobs := s.jobs.set! k rest }
      return some (k, job)
  return none

/-! ## LP interaction -/

private def push (c : Cell) (σ : Sign) : M (Except LP.Vec LP.Tab) := do
  tick (5 + (← get).tab.size / 10)
  modify fun s => { s with stats := { s.stats with pushes := s.stats.pushes + 1 } }
  let v := if σ.neg then c.v.map fun (i, x) => (i, -x) else c.v
  match (← get).tab.pushCounting σ.rel v 256 with
  | none => throw (.fail "simplex pivot limit reached")
  | some (n, r) =>
    if n > 0 then tick (n * (5 + (← get).tab.size / 4))
    return r

private def combo (rows : Array Receipt) (cert : LP.Vec) (d : Int := 1) : Nat × Rule :=
  let rs := cert.map fun (i, k) => ((k : Rat) / d, rows[i]!)
  (rs.foldl (fun acc (_, r) => acc ||| r.deps) 0, .combo (rs.map fun (k, r) => (k, r.step)))

private def addLP (c : Cell) (f : Receipt) : M Unit := do
  modify fun s => { s with rows := s.rows.push f }
  match ← push c f.sign with
  | .ok t => modify fun s => { s with tab := t }
  | .error cert =>
    let (deps, r) := combo (← get).rows cert
    let f ← save ([], { rel := .gt }) deps r
    throw (.done deps (.leaf f.step))

/-- Add an established sign given its proof. With implied=true it's already LP-entailed;
otherwise we also assert the polynomial constraint in LP. -/
private def learn (a : Atom) (deps : Nat) (r : Rule) (implied := false) : M Bool := do
  let (i, σ) := a
  let c ← cell i
  if c.implies σ then return false
  let mut f ← save (c.p, σ) deps r
  if !implied then addLP c f
  if let some old := c.known then
    if !σ.implies old.sign then
      -- LP still feasible: opposite nonstrict
      f ← save (c.p, { σ with rel := .eq }) (deps ||| old.deps) (.antisymm f.step old.step)
  put i { c with known := some f }
  for (k, j) in c.watchers do
    enqueue k (.refire i j)
  return true

-- Use the LP oracle to try proving a sign. Returns true if we tried strict
-- unsuccessfully but the countermodel doesn't rule out trying weak.
private def tryProof (i : Idx) (neg strict : Bool) : M Bool := do
  let c ← cell i
  let σ := Sign.mk (if strict then .gt else .ge) neg
  if c.implies σ then return false
  match ← push c ⟨if strict then .ge else .gt, !neg⟩ with
  | .ok t => return strict && c.eval t == 0
  | .error cert =>
    let rows := (← get).rows
    let (hs, rest) := cert.partition (fun z => z.1 == rows.size)
    let d := hs.head!.2 -- this coefficient is necessarily present
    let (deps, r) := combo rows rest d
    discard <| learn (i, σ) deps r true
    return false

private def probe (i : Idx) : M Unit := do
  let c ← cell i
  if c.known.any (fun r => r.sign.rel != .ge) then return
  let x := c.eval (← get).tab
  if x == 0 then
    discard <| tryProof i false false
    discard <| tryProof i true false
  else
    if ← tryProof i (x < 0) true then
      discard <| tryProof i (x < 0) false

/-! ## Product generation -/

private def mulRule? (a b : Cell) (square : Bool) : Option (Sign × Nat × Rule) := Id.run do
  if let some f := a.known then
    if f.sign.rel == .eq then return some (f.sign, f.deps, .times f.step b.p)
  if let some f := b.known then
    if f.sign.rel == .eq then return some (f.sign, f.deps, .times f.step a.p)

  if let (some f, some g) := (a.known, b.known) then
    let strict := f.sign.rel == .gt && g.sign.rel == .gt
    if strict || !square then
      return some (⟨if strict then .gt else .ge, f.sign.neg != g.sign.neg⟩,
        f.deps ||| g.deps, .mul f.step g.step)
  if square then return some (⟨.ge, false⟩, 0, .sq a.p)
  return none

private def fire (k : Nat) (i j : Idx) : M Unit := do
  let a ← cell i
  let b ← cell j
  if let some (σ, deps, r) := mulRule? a b (i == j) then
    if a.degree + b.degree > maxDegree || a.p.length * b.p.length > 1024 then return
    let p := a.p.mul b.p
    if ← learn (← intern p, σ) deps r then
      for (m, _) in p do
        if m.degree ≥ 2 then enqueue (k + 1) (.hot m)

private def watch (k : Nat) (i j : Idx) : M Unit := do
  let a ← cell i
  put i { a with watchers := (k, j) :: a.watchers }

private def mono (m : Mono) : M Idx :=
  intern (Poly.mono m)

/-- For a monomial used as multiplier, decompose to learn its sign. -/
private def need (k : Nat) (i : Idx) : M Unit := do
  let c ← cell i
  unless c.needed do
    put i { c with needed := true }
    if c.degree ≥ 2 then
      if let [(m, _)] := c.p then
        let (a, b) := m.split (← get).ctx.mask
        enqueue k (.pair (← mono a) (← mono b))

/-- Generate demand pairs anchored at the hot monomial m. -/
private def expand (k : Nat) (m : Mono) : M Unit := do
  if (← get).seen.contains m then return
  modify fun s => { s with seen := s.seen.insert m }
  need k (← mono m)
  let ctx := (← get).ctx
  tick (1 + ctx.hits.size / 10)
  for (d, i) in ctx.hits do
    if let some q := m.divProper? d ctx.mask then
      for j in ctx.hitMap.getD q [] do
        if i ≤ j then enqueue (k + 1) (.pair i j)
      enqueue k (.pair i (← mono q))

private def pair (k : Nat) (i j : Idx) : M Unit := do
  let key := if i ≤ j then (i, j) else (j, i)
  if (← get).pairs.contains key then return
  modify fun s => { s with pairs := s.pairs.insert key }
  watch k i j
  if i != j then watch k j i
  need k i
  need k j
  fire k i j

/-- At a fixed level, saturate jobs. -/
private def saturate : M Unit := do
  repeat
    tick 1
    if let some (k, job) ← next? then
      match job with
      | .hot m => expand k m
      | .pair i j => pair k i j
      | .refire i j => fire k i j
    else if (← get).lastProbe < (← get).tab.size then
      modify fun s => { s with lastProbe := s.tab.size }
      for i in (← get).ctx.probes do probe i
    else break

/-! ## Search -/

private structure Choice where
  clause : Nat
  a : Atom
  b : Atom

-- Use a main clause (never required to use an extra).
private def clause? (violated : Bool) (s : State) : Option Choice := Id.run do
  let solved (a : Atom) := s.cells[a.1]!.implies a.2
  let holds (a : Atom) := a.2.holds (s.cells[a.1]!.eval s.tab)
  for j in [:s.ctx.clauses.size] do
    let i := s.ctx.clauses.size - 1 - j
    let (a, b) := s.ctx.clauses[i]!
    if !(solved a || solved b) && !(violated && (holds a || holds b)) then
      return some ⟨i, a, b⟩
  return none

-- Sometimes both arms of a split are feasible, but (under current LP constraints)
-- one implies the other. To avoid duplicated work, we support extra clauses.
-- E.g. when splitting max(x,y) and we already know x ≤ y, split instead on
--   max(x,y)=y ∨ y<x.
private def shortcut (c : Choice) : M Choice := do
  let ctx := (← get).ctx
  for (p, q) in ctx.extras, i in [:ctx.extras.size] do
    if p == c.a || p == c.b then
      if let .error _ ← push (← cell q.1) q.2 then
        return ⟨ctx.clauses.size + i, p, q⟩
  return c

/-- The search at a given decision level (ends with proof, failure, or a new decision).
We interleave increasing saturation and clause splitting. This is all heuristic. -/
private def choose : M Choice := do
  -- Linear-only fast route, outside-in order for nested disjunctions like max
  if (← get).ctx.focus.isEmpty then
    if (clause? true (← get)).isSome then
      if let some c := clause? false (← get) then return c
    throw (.fail "no linear contradiction")
  if let some c := clause? true (← get) then return c
  for _ in [0:cap + 1] do
    saturate
    if let some c := clause? true (← get) then return c
    if (← get).level ≥ 1 then
      if let some c := clause? false (← get) then return c
    if (← get).level == cap then break
    let k := (← get).level + 1
    modify fun s => { s with
      level := k
      stats := { s.stats with maxLevel := max k s.stats.maxLevel }
    }
    if k == 3 then
      for i in (← get).ctx.focus do probe i
      -- fallback all pairs
      for i in (← get).ctx.focus do
        tick (← get).ctx.focus.size
        for j in (← get).ctx.focus do
          if i ≤ j then enqueue k (.pair i j)
  throw (.fail "no contradiction found")

private def assumeAtom (a : Atom) : M Unit := do
  let d := (← get).depth
  modify fun s => { s with depth := d + 1 }
  discard <| learn a (1 <<< d) (.hyp d)

/-- If this branch got a proof using the decision, return it and roll back. If it got
one not using the decision (or failed), propagate up. -/
private def branch (c : M Empty) : M (Nat × Tree) :=
  fun s => match c s with
  | .error (.done deps tree) s' =>
    if deps.testBit s.depth then .ok (deps - (1 <<< s.depth), tree)
      { s with steps := s'.steps, stats := s'.stats }
    else .error (.done deps tree) s'
  | .error e s' => .error e s'
  | .ok impossible _ => impossible.elim

private def search : Nat → M Empty
  | 0 => throw (.fail "split depth limit")
  | fuel + 1 => do
    let c ← shortcut (← choose)
    modify fun s => { s with stats := { s.stats with splits := s.stats.splits + 1 } }
    let (d, l) ← branch (do assumeAtom c.a; search fuel)
    let (e, r) ← branch (do assumeAtom c.b; search fuel)
    throw (.done (d ||| e) (.fork (← get).depth c.clause l r))

/-! ## Setup -/

private def toAtom (cmp : Comparison) : M Atom := do
  return (← intern cmp.1, cmp.2)

private def run (p : Problem) : M Empty := do
  for u in p.units, i in [:p.units.size] do
    discard <| learn (← toAtom u) 0 (.unit i)
  let clauses ← p.clauses.mapM fun (a, b) => return (← toAtom a, ← toAtom b)
  let factors ← p.factors.mapM fun (f, g) => return (← intern f, ← intern g)
  let fac : Std.HashSet Idx := factors.foldl (fun s (a, b) => (s.insert a).insert b) {}
  let mut ctx := { (← get).ctx with mask := mkMask p.vars, clauses }
  let mut nonlinear := false
  for i in [:(← get).cells.size] do
    let c ← cell i
    if c.degree > 0 then
      ctx := { ctx with focus := ctx.focus.push i }
    for (m, _) in c.p do
      if m == .one then continue
      ctx := { ctx with
        hits := ctx.hits.push (m, i)
        hitMap := ctx.hitMap.insert m (i :: ctx.hitMap.getD m []) }
      for (j, _) in m.toList do discard <| mono (.var j)
      if m.degree ≥ 2 then
        nonlinear := true
        enqueue 0 (.hot m)
  if nonlinear then
    for (i, j) in factors do enqueue 0 (.pair i j)
    for i in [:(← get).cells.size] do
      if fac.contains i || (← cell i).p.length == 1 then
        ctx := { ctx with probes := ctx.probes.push i }
  else
    ctx := { ctx with focus := #[] }
  let extras ← p.extras.mapM fun (a, b) => return (← toAtom a, ← toAtom b)
  modify fun s => { s with ctx := { ctx with extras } }
  search 128

public def solve (p : Problem) (limit := 20000) : Result :=
  match run p { ctx := { limit } } with
  | .error (.done _ tree) s => ⟨.ok ⟨s.steps, tree⟩, s.stats⟩
  | .error (.fail msg) s => ⟨.error msg, s.stats⟩
  | .ok impossible _ => impossible.elim

end OAI.MathematicalPhysics.NewtonianGravity.Est.Solver
