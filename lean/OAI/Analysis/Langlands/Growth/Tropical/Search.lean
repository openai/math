module

public import OAI.Analysis.Langlands.Growth.Tropical.Compiler
public import OAI.Analysis.Langlands.Growth.Search

/-!
# Tropical tactic: search

Use forward chaining for signs, and Growth.Simplex on the price LP
(no LP relationship between signs and prices). Sign knowledge doesn't
depend on the LP. Apart from propagating signs, we can branch on a
"vote": which term of a sum is larger?

All price inequalities are guarded by sign facts (including votes).
For instance, an input x ≤ y yields a price comparison when we know x
is positive; a product's price identity is activated if its result is
known positive. Thus zero factors aren't a problem.

At each node we see if the known signs and obtained LP model fit
at least one value of every vote (guarded conclusions hold, so
asserting those votes wouldn't involve any further propagation).
If so we're stuck; else branch on an ill-fitting vote.
-/

namespace OAI.Analysis.Langlands.Growth.Tropical.Search

open Lean Simplex

public meta section

structure Stats where
  branches : Nat := 0
  pivots : Nat := 0
  deriving Repr

structure Model where
  tab : Tab
  signs : Array (Option Claim)

end

meta section

def slot (b : Bound) : Nat := 2 * b.var + b.lower.toNat

def Model.known? (m : Model) (b : Bound) : Option Claim :=
  m.signs[slot b]!.filter fun c => c.bound.s.rank ≥ b.s.rank

structure RuleInfo where
  assumptions : Array Bound
  result : Bound
  sign : Bool
  deriving Inhabited

structure Setup where
  n : Nat
  p : Problem
  info : Array RuleInfo
  initial : List Nat
  watch : Array (List Nat)
  votes : Array Bound

def setup (n : Nat) (p : Problem) : Setup := Id.run do
  let mut votes := #[]
  for i in [n:p.atoms.size] do
    if p.atoms[i]!.isAppOf ``World.vote then votes := votes.push ⟨i, true, .weak⟩
  let mut info := #[]
  let mut initial := []
  let mut watch := Array.replicate (2 * p.atoms.size) []
  for i in [:p.rules.size] do
    let g := p.rules[i]!.guards
    let ass := g.pop
    let b := g.back!.flip
    info := info.push ⟨ass, b, n ≤ b.var && b.var < p.atoms.size⟩
    if ass.isEmpty then initial := i :: initial
    for a in ass do
      watch := watch.modify (slot a) (i :: ·)
  return { n, p, info, initial, watch, votes }

variable (s : Setup)

structure Run where
  m : Model
  queue : List Nat
  nodes : Array ProofNode

abbrev Step := ExceptT Conflict (StateM Run)

def sign (c : Claim) : Step Unit := do
  if let some d := (← get).m.known? c.bound.flip then throw #[(1, c), (1, d)]
  let j := slot c.bound
  modify fun st => {
    st with
    m := { st.m with signs := st.m.signs.set! j (some c) }
    queue := s.watch[j]! ++ st.queue
  }

def propagate (seed? : Option Claim) : Step Unit := do
  if let some c := seed? then sign s c
  repeat
    let id? ← modifyGet fun st => (st.queue.head?, { st with queue := st.queue.tail })
    let some i := id? | break
    let r := s.info[i]!
    let model := (← get).m
    let prev := if r.sign then model.known? r.result else model.tab.known? r.result
    if prev.isSome then continue
    let some args := r.assumptions.mapM (← get).m.known? | continue
    let c ← modifyGet fun st =>
      let deps := args.foldl (fun d c => d ||| st.nodes[c.reason]!.deps) 0
      (⟨r.result, st.nodes.size⟩,
        { st with nodes := st.nodes.push ⟨r.result, .rule i r.assumptions.size args, deps⟩ })
    if r.sign then sign s c
    else
      let fail? ← modifyGet fun ⟨⟨tab, signs⟩, q, ns⟩ =>
        match tab.tighten s.p c with
        | .error e => (some e, ⟨⟨default, signs⟩, q, ns⟩)
        | .ok t => (none, ⟨⟨t, signs⟩, q, ns⟩)
      if let some e := fail? then throw e

/-- Whether asserting this vote would be consistent with the current
LP model and wouldn't require any further signs. Only checks rules
directly guarded by this vote. -/
def fits (m : Model) (b : Bound) : Bool :=
  s.watch[slot b]!.all fun i =>
    let r := s.info[i]!
    if r.assumptions.any (fun a => a != b && (m.known? a).isNone) then true
    else if r.sign then (m.known? r.result).isSome
    else holds (m.tab.rank s.p r.result.var) r.result

def branch? (m : Model) : Option Bound :=
  s.votes.find? fun b =>
    (m.known? b).isNone && (m.known? b.flip).isNone && !fits s m b && !fits s m b.flip

structure St where
  nodes : Array ProofNode := #[]
  stats : Stats := {}

abbrev M := ExceptT Model (StateT St CoreM)

def tick : M Unit := do
  Core.checkSystem "tropical.solve"
  let st ← get
  if st.stats.branches ≥ 150 || st.stats.pivots ≥ 4000 then
    throwError "tropical: search budget exhausted; {repr st.stats}"

def solve (m : Model) : M (Except Conflict Model) := do
  let mut t := m.tab
  for i in [:128] do
    tick
    let (r, k) := t.solve 32 (start := i * 32)
    modify fun st => { st with stats.pivots := st.stats.pivots + k }
    match r with
    | .error c => return .error c
    | .ok t' =>
      if t'.bad == 0 then return .ok { m with tab := t' }
      t := t'
  throwError "tropical: LP budget exhausted"

def suppose (b : Bound) : M Claim :=
  modifyGet fun st =>
    let id := st.nodes.size
    (⟨b, id⟩, {
      nodes := st.nodes.push ⟨b, .hyp, 1 <<< id⟩
      stats := { st.stats with branches := st.stats.branches + 1 }
    })

def discharge (c : Claim) (cf : Conflict) : M (Option Claim) :=
  modifyGet fun st =>
    let deps := conflictDeps st.nodes cf
    if deps.testBit c.reason then
      let node : ProofNode := ⟨c.bound.flip, .contra c.reason cf, deps ^^^ (1 <<< c.reason)⟩
      (some ⟨c.bound.flip, st.nodes.size⟩, { st with nodes := st.nodes.push node })
    else
      (none, st)

partial def loop (m : Model) (seed? : Option Claim) : M Conflict := do
  let r ← modifyGet fun st =>
    let q := if seed?.isSome then [] else s.initial
    let (e, a) := (propagate s seed?).run ⟨m, q, st.nodes⟩
    (e.map (fun _ => a.m), { st with nodes := a.nodes })
  let m ← match r with
    | .error cf => return cf
    | .ok m => pure m
  let m ← match ← solve m with
    | .error cf => return cf
    | .ok m => pure m

  let some b := branch? s m | throwThe Model m
  -- Prefer first refuting that the second operand dominates
  -- (heuristic: big sums often left associated).
  let c ← suppose b.flip
  let cf ← loop m (some c)
  let some c' ← discharge c cf | return cf
  loop m (some c')

public def search (n : Nat) (p : Problem) :
    CoreM (Except Model Conflict × Array ProofNode × Stats) := do
  let m := {
    tab := Tab.init { p with atoms := p.atoms.extract 0 n }
    signs := Array.replicate (2 * p.atoms.size) none
  }
  let (r, st) ← (loop (setup n p) m none).run {}
  return (r, st.nodes, st.stats)

public def status (m : Model) (i : Nat) : String :=
  if (m.known? ⟨i, true, .strict⟩).isSome then "+"
  else if (m.known? ⟨i, true, .weak⟩).isSome then "≥"
  else "?"

end
end OAI.Analysis.Langlands.Growth.Tropical.Search
