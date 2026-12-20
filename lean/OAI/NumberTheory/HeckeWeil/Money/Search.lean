module
public import OAI.NumberTheory.HeckeWeil.Money.Lin

/-!
# Conflict-driven proof search

The search alternates:

1. Forward chain facts using known rules. (A fact is a linear constraint;
   a rule a Horn clause.) Enforce the facts in simplex.
2. Given a feasible simplex model, find a rule violated by it and assert all
   premises of that rule, as decisions if necessary. They agree with this model;
   asserting the conclusion then rules out the model.
3. Given a conflict, syntactic or from simplex, learn a rule and backjump.
   We use a variant of 1-UIP, allowing out-of-order levels.

The trail carries the implication graph. Each fact has a level given by the
decision-stack depth for decisions (positive), or the maximum level of its
dependencies for propagations (or zero for none). When backtracking, we
erase facts at higher levels only. So we need to handle late low-level
propagations; but level still completely describes retention through search.
-/

public section
namespace OAI.NumberTheory.HeckeWeil.Money

theorem relax (a b : ℝ) : a < b → a ≤ b := le_of_lt
theorem refuteLe (a b : ℝ) : (a ≤ b → False) → b < a := lt_of_not_ge
theorem refuteLt (a b : ℝ) : (a < b → False) → b ≤ a := le_of_not_gt
theorem badPair (x y : ℝ) : x < y → y ≤ x → False := fun h => not_le.mpr h
/-- Identity wrapper used on learned lemmas (to avoid β-reducing lemma application). -/
theorem protectCut (p : Prop) (h : p) : p := h

meta section
open Lean

/-- Rule for forward propagation. If used as splitter (violated at the LP model),
all hypotheses must be inequalities (strict or non-strict). -/
structure Rule where
  out : Fact
  deps : Array Fact
  /-- Receives proof terms, which may involve loose bound vars! -/
  pf : Array Expr → Expr
  /-- Don't add as LP row: should be linearly redundant (at least in homogeneous
  semantics, i.e. for the strict relation `> 0`, not necessarily `≥ 1`). -/
  skipLP : Bool := false
  /-- For learned clauses only, corresponding proof lambda. -/
  lemma? : Option (Thunk Expr) := none
  deriving Inhabited

def Rule.violated (v : Nat → Rat) (r : Rule) : Bool :=
  r.deps.all (Fact.eval v) && !r.out.eval v

def Rule.unit (out : Fact) (pf : Expr) : Rule :=
  { out, deps := #[], pf := fun _ => pf }

/-- Negate an inequality. -/
def Fact.opposite (f : Fact) : Fact :=
  if f.rel == .le then .lt f.r f.l else .le f.r f.l

namespace Search

abbrev Env := Nat → Expr

/-- Implication graph node. -/
structure Node where
  f : Fact
  level : Nat
  dec : Bool
  /-- For propagations, rule producing this fact. -/
  reason : Rule
  deriving Inhabited

/-- Partial model. -/
structure Model where
  trail : Array Node := #[]
  lookup : Std.HashMap Fact Nat := {}
  /-- Propagation events already processed up to this index (exclusive). -/
  queue : Nat := 0
  /-- Actual LP row numbers need not equal trail numbers. -/
  lp : Simplex
  lpTo : Array Fact := #[]
  synced : Nat := 0
  /-- Syntactic conflict (give strict inequality). -/
  bad? : Option Fact := none
  deriving Inhabited

inductive Event where
| conflict (cs : Array Fact)
| learn (toLevel : Nat) (out : Fact) (from_ : Array Fact)
| split (r : Rule)
| decide (f : Fact)
  deriving Inhabited

structure Session where
  v : Env
  m : Model
  /-- Saved models before each decision. -/
  stack : Array Model := #[]
  /-- Rule index. -/
  props : Std.HashMap Fact (List Rule) := {}
  /-- Number of successful oracle calls (splitters returned). -/
  steps : Nat := 0
  events : Option (Array Event) := none
  deriving Inhabited

@[inline] def Session.record (s : Session) (e : Unit → Event) : Session :=
  match s.events with
  | none => s
  | some es => { s with events := some (es.push (e ())) }

def Model.get (m : Model) (f : Fact) := m.trail[m.lookup[f]!]!

def Model.push (m : Model) (node : Node) : Model :=
  { m with
    lookup := m.lookup.insert node.f m.trail.size
    trail := m.trail.push node }

def Model.sync (m : Model) : Model := Id.run do
  let ⟨trail, lookup, queue, lp, lpTo, i, bad⟩ := m
  let mut lp := lp
  let mut map := lpTo
  -- Insert new rows, equations first
  for eqPass in [true, false] do
    for j in [i:trail.size] do
      let n := trail[j]!
      if (n.f.rel == .eq) == eqPass && (n.dec || !n.reason.skipLP) then
        lp := lp.tell n.f
        map := map.push n.f
  return ⟨trail, lookup, queue, lp, map, trail.size, bad⟩

def Model.fire (m : Model) (r : Rule) : Model := Id.run do
  if m.lookup.contains r.out then return m
  let mut level := 0
  for f in r.deps do
    let some i := m.lookup[f]? | return m
    level := max level m.trail[i]!.level
  return m.push ⟨r.out, level, false, r⟩

def Model.weaken (m : Model) (v : Env) (f : Fact) : Model :=
  let mk (out : Fact) (name : Name) : Rule :=
    ⟨out, #[f], fun hs => mkApp3 (mkConst name) (f.l.expr v) (f.r.expr v) hs[0]!, true, none⟩
  match f.rel with
  | .le => m
  | .lt => m.fire (mk (.le f.l f.r) ``relax)
  | .eq =>
    let m := m.fire (mk (.le f.l f.r) ``weakenEq)
    m.fire (mk (.le f.r f.l) ``flipEq)

def Session.setLP (s : Session) (lp : Simplex) : Session :=
  { s with m := { s.m with lp } }

def Session.work (s : Session) := s.m.lp.work

def Session.charge (s : Session) (extra : Nat) : Session :=
  s.setLP { s.m.lp with work := s.work + extra }

def Session.propagate (s : Session) : Session := Id.run do
  let ⟨v, m, stack, props, steps, events⟩ := s
  let mut m := m
  while m.queue < m.trail.size && m.bad?.isNone do
    let f := m.trail[m.queue]!.f
    if (f.rel == .lt && f.l == f.r) ||
        (f.rel != .eq && m.lookup.contains f.opposite) then
      m := { m with bad? := some (if f.rel == .lt then f else f.opposite) }
      break
    m := { m with queue := m.queue + 1 }
    m := m.weaken v f
    for r in props.getD f [] do m := m.fire r
  return ⟨v, m, stack, props, steps, events⟩

def index (props : Std.HashMap Fact (List Rule)) (r : Rule) :=
  r.deps.foldl (fun p f => p.insert f (r :: p.getD f [])) props

def start (v : Env) (n : Nat) (trace : Bool := false) : Session :=
  { v, m := { lp := Simplex.init n }, events := if trace then some #[] else none }

/-- Initially add rules. Propagation (re)starts from the beginning. -/
def add (s : Session) (rules : Array Rule) : Session :=
  let props := rules.foldr (fun r p => index p r) s.props
  let m := rules.foldl (fun m r => if r.deps.isEmpty then m.fire r else m) s.m
  { s with props, m := { m with queue := 0 } }

/-- Recovery to given lower depth, retaining also late low-level propagations. -/
def Session.back (s : Session) (level : Nat) : Session := Id.run do
  let snapshot := s.stack[level]!
  let mut m := { snapshot with lp := { snapshot.lp with work := s.work } }
  for i in [m.trail.size:s.m.trail.size] do
    let node := s.m.trail[i]!
    if node.level ≤ level then m := m.push node
  return { s with m, stack := s.stack.extract 0 level }

/-! Cutting implication graphs -/

structure Conflict where
  facts : Array Fact
  pf : Array Expr → Expr
  deriving Inhabited

def Conflict.farkas (v : Env) (map : Array Fact) (cert : Vec) : Conflict :=
  let facts := cert.toArray.map fun (i, _) => map[i]!
  ⟨facts, fun hs =>
    let coeffs := cert.toArray
    Farkas.prove v (facts.mapIdx fun i f => (f, coeffs[i]!.2, hs[i]!))⟩

def Conflict.bad (v : Env) (f : Fact) : Conflict :=
  if f.l == f.r then
    ⟨#[f], fun hs => mkApp2 (mkConst ``crash) (f.l.expr v) hs[0]!⟩
  else
    ⟨#[f, f.opposite], fun hs =>
      mkApp4 (mkConst ``badPair) (f.l.expr v) (f.r.expr v) hs[0]! hs[1]!⟩

def Conflict.prove (c : Conflict) (steps : List Rule)
    (ins : Std.HashMap Fact Expr) : Expr := Id.run do
  let mut ctx := ins
  for r in steps do
    let h := r.pf (r.deps.map (ctx[·]!))
    ctx := ctx.insert r.out h
  return c.pf (c.facts.map (ctx[·]!))

/-- Given a cut of the implication graph, produce a proof for the learned rule.
`steps` describes how to derive the conflict from `deps` and `uip`; derive the
negation of `uip` by abstraction and contradiction. -/
def Conflict.learnProof (c : Conflict) (v : Env) (steps : List Rule)
    (uip : Fact) (deps : Array Fact) : Expr := Id.run do
  let inputs := deps.push uip
  let tys := deps.map (Fact.expr v)
  let ins := (inputs.zipIdx).foldl (fun m (f, i) =>
    m.insert f (Expr.bvar (inputs.size - i - 1))) ({} : Std.HashMap Fact Expr)
  -- Hoist any previously learned lemmas used among the steps, so shared
  -- proofs in the DAG don't lie under (many) lambdas.
  let mut vals := #[]
  let mut extra := #[]
  let mut steps' := []
  for r in steps.reverse do
    if let some p := r.lemma? then
      let f := Expr.bvar (inputs.size + vals.size)
      steps' := { r with pf := mkAppN f } :: steps'
      extra := extra.push ((r.deps.map (Fact.expr v)).foldr (mkForall `p .default) (r.out.expr v))
      vals := vals.push p.get
    else steps' := r :: steps'
  let contra := c.prove steps' ins
  let tys := extra.reverse ++ tys
  let e := mkLambda `p .default (uip.expr v) contra
  let e := mkApp3 (mkConst (if uip.rel == .le then ``refuteLe else ``refuteLt))
    (uip.l.expr v) (uip.r.expr v) e
  if tys.isEmpty then return e
  let ty := tys.foldr (mkForall `p .default) (uip.opposite.expr v)
  return mkAppN (mkApp2 (mkConst ``protectCut) ty (tys.foldr (mkLambda `p .default) e)) vals.reverse

def Conflict.learn (c : Conflict) (v : Env) (steps : List Rule)
    (uip : Fact) (deps : Array Fact) : Rule :=
  let proof : Thunk Expr := Thunk.mk fun _ => c.learnProof v steps uip deps
  { out := uip.opposite, deps, lemma? := some proof, pf := fun hs => mkAppN proof.get hs }

/-- Resolve by walking the implication graph backward from a conflict.
The frontier starts at the conflicting facts; we always expand the last fact
of maximum level into its dependencies (so steps above this fact are recoverable).

* If level zero, continue until we have a full refutation.
* Otherwise learn: stop at an inequality that is the unique implication point
  on this frontier (unique fact here of maximum level). For progress, prefer
  one whose negation isn't already asserted at a lower level. In any case we
  will stop no later than the actual decision (always an inequality).

The learned rule deduces this negation from all remaining frontier facts,
which are earlier-level (though not necessarily earlier in time). -/
def Session.resolve (s : Session) (c : Conflict) : (Thunk Expr) ⊕ Session := Id.run do
  let top := c.facts.foldl (fun l f => max l (s.m.get f).level) 0
  let (initH, initL) := c.facts.foldl (fun (h, l) f =>
    let i := s.m.lookup[f]!
    if s.m.trail[i]!.level == top then (h ||| (1 <<< i), l)
    else (h, l ||| (1 <<< i))) ((0, 0) : Nat × Nat)
  let mut high := initH
  let mut low := initL
  let mut steps := []
  while high != 0 do
    let i := high.log2
    let n := s.m.trail[i]!
    high := high ^^^ (1 <<< i)
    if top != 0 && high == 0 && n.f.rel != .eq then
      let canStop := n.dec || (match s.m.lookup[n.f.opposite]? with
        | none => true
        | some j => decide (s.m.trail[j]!.level ≥ top))
      if canStop then
        let mut deps := #[]
        let mut lev := 0
        while low != 0 do
          let j := low.log2
          low := low ^^^ (1 <<< j)
          let d := s.m.trail[j]!
          deps := deps.push d.f
          lev := max lev d.level
        let r := c.learn s.v steps n.f deps
        let lev' := lev
        let s := s.record (fun _ => .learn lev' r.out r.deps)
        let s := s.back lev
        return .inr { s with m := s.m.fire r, props := index s.props r }
    steps := n.reason :: steps
    for f in n.reason.deps do
      let j := s.m.lookup[f]!
      if s.m.trail[j]!.level == top then high := high ||| (1 <<< j)
      else low := low ||| (1 <<< j)
  let all := steps
  return .inl (Thunk.mk fun _ => c.prove all {})

def Session.decide (s : Session) (f : Fact) : Session :=
  let s := s.record (fun _ => .decide f)
  { s with
    stack := s.stack.push s.m
    m := s.m.push ⟨f, s.stack.size + 1, true, default⟩ }

/-- Try to show a premise fixed at a feasible state. -/
def Session.probeOrDecide (s : Session) (f : Fact) : Session :=
  let probe := f.opposite
  let s := { s with m := s.m.sync }
  match (s.m.lp.tell probe).check (s.work + 4000) with
  | .unsat lp cert =>
    let c := Conflict.farkas s.v (s.m.lpTo.push probe) cert
    let r := c.learn s.v [] probe (c.facts.filter (· != probe))
    let s := s.setLP { s.m.lp with work := lp.work }
    { s with m := s.m.fire { r with skipLP := true } }
  | .sat lp | .pause lp => (s.setLP { s.m.lp with work := lp.work }).decide f

/-- Given a violated rule, assume all its premises (first try failed-literal
probes). Then propagate. -/
def Session.split (s : Session) (r : Rule) : Session := Id.run do
  let mut st := s.record (fun _ => .split r)
  for f in r.deps do
    if !st.m.lookup.contains f then
      st := st.probeOrDecide f
  return { st with m := st.m.fire r }

structure Splitter where
  rule : Rule
  /-- Dynamic family; index the rule and also add these associated rules. -/
  dynamic : Option (List Rule) := none
  deriving Inhabited

def Splitter.apply (sp : Splitter) (s : Session) : Session :=
  let s := s.split sp.rule
  if let some rs := sp.dynamic then
    let props := rs.foldl index (index s.props sp.rule)
    let m := rs.foldl Model.fire s.m
    { s with props, m }
  else s

inductive Stop where
| proof (e : Thunk Expr)
| limit
| stuck
  deriving Inhabited

inductive Status where
| pause
| feasible
| conflict (c : Conflict)

def Session.status (s : Session) (budget : Nat) : Status × Session :=
  let s := s.propagate
  if let some f := s.m.bad? then (.conflict (.bad s.v f), s)
  else
    let s := { s with m := s.m.sync }
    match s.m.lp.check budget with
    | .sat lp => (.feasible, s.setLP lp)
    | .pause lp => (.pause, s.setLP lp)
    | .unsat lp cert => (.conflict (.farkas s.v s.m.lpTo cert), s.setLP lp)

/-- Run through budget. The oracle also returns a work estimate. -/
partial def run (oracle : Session → Option Splitter × Nat)
    (s : Session) (budget : Nat) : Stop × Session :=
  match s.status budget with
  | (.pause, s) => (.limit, s)
  | (.feasible, s) =>
    if s.work >= budget then (.limit, s)
    else
      let (ans, cost) := oracle s
      let s := s.charge (40 + cost)
      if let some r := ans then run oracle (r.apply { s with steps := s.steps + 1 }) budget
      else (.stuck, s)
  | (.conflict c, s) =>
    let s := s.record (fun _ => .conflict c.facts)
    match s.resolve c with
    | .inl e => (.proof e, s)
    | .inr s =>
      let s := s.charge 30
      if s.work >= budget then (.limit, s) else run oracle s budget

end Search
end
end OAI.NumberTheory.HeckeWeil.Money
