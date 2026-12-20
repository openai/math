module

/-!
# A sparse incremental simplex for `money`

Constraints and solutions for the input are homogeneous. A strict row `v > 0`
is imposed as `v ≥ 1` (rescale solutions; no issue since finitely many rows).
Slack columns for equations are suspended; conflict certificates include them.

## Dictionary invariants (intended; proof search heuristic)

One slack variable per input constraint: defined equal to the linear form `v`.
Each has a lower bound `0` (or `1` for strict); for equations it's also
an upper bound. A slack can be out of bounds if basic.

As usual each basic variable is expressed in terms of the nonbasic variables
as a homogeneous linear form (`Row`). We have "suspended" columns:
nonbasic slacks of equations, which can never move from zero. Their contributions
to the row are stored lazily (`trace`). The other columns are "live".

A basic slack never depends on a nonbasic original variable. If a new input constraint
would introduce such a dependency, pivot immediately (such an entering column doesn't
occur in other slack rows). The feasibility check pivots only on slack-for-slack.
-/

public meta section

namespace OAI.NumberTheory.HeckeWeil.Money

/-- Relation of a constraint. -/
inductive Rel where | le | lt | eq
  deriving Inhabited, Repr, BEq

abbrev Vec := List (Nat × Rat)

namespace Simplex

/-- Linear combination for suspended columns. -/
inductive Trace where
| zero
| unit (x : Nat)
| axpy (a : Nat) (k : Rat) (b : Nat)
  deriving Inhabited

/-- Dictionary row: linear combination of live variables (nonzero coefficients,
strictly descending indices), plus suspended variables (encoded by `trace`). -/
structure Row where
  live : Vec := []
  trace : Nat := 0
  deriving Inhabited

/-- Variable status (original or slack). -/
structure Cell where
  /-- For slacks only. -/
  rel : Rel := .le
  /-- Value under the canonical dictionary assignment (nonbasic vars at their
  lower bounds, or zero for free vars). -/
  val : Rat := 0
  /-- Dictionary row if basic. -/
  row : Option Row := none
  deriving Inhabited

@[inline] def lower (r : Rel) : Rat := if r == .lt then 1 else 0

/-- Sparse vector operation, descending indices. Assumes `k ≠ 0` to preserve sparsity. -/
partial def axpy (a : Vec) (k : Rat) (b : Vec) : Vec :=
  match b with
  | [] => a
  | (j, y) :: b' =>
    match a with
    | [] => (j, k * y) :: axpy [] k b'
    | (i, x) :: a' =>
      if i == j then
        let s := x + k * y
        if s == 0 then axpy a' k b'
        else (i, s) :: axpy a' k b'
      else if i > j then (i, x) :: axpy a' k b
      else (j, k * y) :: axpy a k b'

partial def atIdx (i : Nat) (a : Vec) : Option Rat :=
  match a with
  | [] => none
  | (j, q) :: a => if i == j then some q else if i > j then none else atIdx i a

end Simplex

structure Simplex where
  /-- Number of original free variables. -/
  n : Nat
  cs : Array Simplex.Cell
  /-- non-basic live var ↦ (overapproximate) bitset of rows having this column -/
  deps : Array Nat
  /-- Trace DAG of suspended columns. -/
  traces : Array Simplex.Trace
  /-- Bitset of rows below lower bound (or above upper bound for fixed). -/
  violations : Nat := 0
  /-- Rough work accounting for the search scheduler. -/
  work : Nat := 0
  /-- Criss-cross repair count since last reaching feasibility. -/
  repairs : Nat := 0
  deriving Inhabited

namespace Simplex

def init (n : Nat) : Simplex :=
  { n, cs := .replicate n {}, deps := .replicate n 0, traces := #[.zero] }

@[inline] def val (s : Simplex) (i : Nat) := s.cs[i]!.val

@[inline] def sign (c : Cell) : Bool := c.rel == .eq && c.val > 0

@[inline] def violated (c : Cell) : Bool :=
  if c.rel == .eq then c.val != 0 else c.val < lower c.rel

@[inline] def setBit (a i : Nat) (b : Bool) : Nat :=
  if b then a ||| (1 <<< i)
  else if a.testBit i then a ^^^ (1 <<< i)
  else a

@[inline] def setCell (s : Simplex) (i : Nat) (c : Cell) : Simplex :=
  let violations := if i < s.n then s.violations
    else setBit s.violations i (violated c)
  { s with cs := s.cs.set! i c, violations }

@[inline] def rowAxpy (s : Simplex) (a : Row) (k : Rat) (b : Row) : Row × Simplex :=
  let live := axpy a.live k b.live
  let s := { s with work := s.work + b.live.length + 4 }
  if b.trace == 0 then (⟨live, a.trace⟩, s)
  else if a.trace == 0 && k == 1 then (⟨live, b.trace⟩, s)
  else (⟨live, s.traces.size⟩, { s with traces := s.traces.push (.axpy a.trace k b.trace) })

def markMore (s : Simplex) (more : Vec) (mask : Nat) : Simplex := Id.run do
  let ⟨n, cs, deps, traces, violations, work, repairs⟩ := s
  let mut deps := deps
  for (i, _) in more do
    deps := deps.set! i (deps[i]! ||| mask)
  return ⟨n, cs, deps, traces, violations, work, repairs⟩

/-- Pivot. Leaving i is always slack, entering j a live column, with coefficient k.
Make i nonbasic and vary j to enforce i at its lower bound. -/
def pivot (s : Simplex) (i j : Nat) (k : Rat) : Simplex := Id.run do
  let old := s.cs[i]!
  let inv := k⁻¹
  let delta := (lower old.rel - old.val) * inv
  -- Entering update polynomial (-i on RHS, multiply -1/k). Build *change*
  -- d = -j + newRhs, without cancelling -j yet.
  let (unit, s) :=
    if old.rel == .eq then
      ({ trace := s.traces.size : Row }, { s with traces := s.traces.push (.unit i) })
    else ({ live := [(i, 1)] : Row }, s)
  let (d, s) := s.rowAxpy {} (-inv) old.row.get!
  let (d, s) := s.rowAxpy d inv unit
  let newLive := d.live.filter (·.1 != j)
  let mut s := s.setCell i { rel := old.rel, val := lower old.rel }
  let mut mask := s.deps[j]!
  let mut moved := 1 <<< j
  while mask != 0 do
    let h := mask.log2
    mask := mask ^^^ (1 <<< h)
    let c := s.cs[h]!
    let some r := c.row | continue
    let some q := atIdx j r.live | continue
    let (r', s') := s.rowAxpy r q d
    s := s'.setCell h { c with val := c.val + q * delta, row := some r' }
    moved := moved ||| (1 <<< h)
  let c := s.cs[j]!
  s := s.setCell j { c with val := c.val + delta, row := some { d with live := newLive } }
  s := { s with deps := s.deps.set! j 0 }
  return s.markMore newLive moved

/-- Substitute an original-variable vector by dictionary RHS's.
Input can have repeats; zero coefficients skipped. -/
def subst (s : Simplex) (v : Vec) : Row × Rat × Simplex := Id.run do
  let mut st := s
  let mut val := 0
  let mut r : Row := {}
  for (i, k) in v do
    if k == 0 then continue
    let c := st.cs[i]!
    val := val + k * c.val
    if let some b := c.row then
      let (r', st') := st.rowAxpy r k b
      r := r'
      st := st'
    else
      r := { r with live := axpy r.live 1 [(i, k)] }
  return (r, val, st)

def add (s : Simplex) (v : Vec) (rel : Rel) : Simplex :=
  let (r, val, s) := s.subst v
  let i := s.cs.size
  let c : Cell := ⟨rel, val, some r⟩
  let violations := setBit s.violations i (violated c)
  let s := { s with cs := s.cs.push c, deps := s.deps.push 0, violations, work := s.work + 10 }
  -- Free-var columns first, last-index free var for acyclic definitions
  -- when rows input in topological order of terms.
  if let some (j, k) := r.live.find? (·.1 < s.n) then
    s.pivot i j k -- skipped marking i as immediately pivoting it out
  else
    s.markMore r.live (1 <<< i)

/-- Conflict certificate coefficients indexed by added row numbers. -/
def explain (s : Simplex) (i : Nat) : Vec := Id.run do
  let c := s.cs[i]!
  let r := c.row.get!
  let sign : Rat := if sign c then -1 else 1
  let mut out := [(i - s.n, sign)]
  for (j, k) in r.live do
    out := (j - s.n, -sign * k) :: out
  if r.trace == 0 then return out
  let mut weight : Array Rat := .replicate (r.trace + 1) 0
  weight := weight.set! r.trace (-sign)
  let mut todo := 1 <<< r.trace
  while todo > 1 do
    let h := todo.log2
    todo := todo ^^^ (1 <<< h)
    let k := weight[h]!
    if k == 0 then continue
    match s.traces[h]! with
    | .zero => continue
    | .unit j => out := (j - s.n, k) :: out
    | .axpy a q b =>
      if a != 0 then
        weight := weight.set! a (weight[a]! + k)
        todo := todo ||| (1 <<< a)
      weight := weight.set! b (weight[b]! + k * q)
      todo := todo ||| (1 <<< b)
  -- No duplicates: unit traced only once per eliminated fixed column.
  return out

inductive Check where
| sat (s : Simplex)
| unsat (s : Simplex) (cert : Vec)
| pause (s : Simplex)
  deriving Inhabited

/-- Prefer short rows for immediate conflict; otherwise Bland order. -/
def leaving (s : Simplex) : Nat := Id.run do
  let mut bits := s.violations
  let mut best := bits.log2
  if s.repairs > 50 then return best
  let mut lim := 8
  let mut len := s.cs[best]!.row.get!.live.length
  bits := bits ^^^ (1 <<< best)
  while bits != 0 && lim > 0 do
    let i := bits.log2
    let l := s.cs[i]!.row.get!.live.length
    if l < len then
      best := i
      len := l
    bits := bits ^^^ (1 <<< i)
    lim := lim - 1
  return best

/-- Check feasibility, using a criss-cross style repair with Bland's rule
(greatest-index variables both leaving and entering, with a variation
in leaving for the first few pivots). -/
partial def check (s : Simplex) (budget : Nat) : Check :=
  if s.violations == 0 then .sat { s with repairs := 0 }
  else if s.work >= budget then .pause s
  else
    let i := leaving s
    let c := s.cs[i]!
    let neg := sign c
    if let some (j, k) := c.row.get!.live.find? (fun (_, k) => neg == decide (k < 0)) then
      check { s.pivot i j k with repairs := s.repairs + 1 } budget
    else
      .unsat s (s.explain i)

end Simplex
end OAI.NumberTheory.HeckeWeil.Money
