module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Auction.Rules
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Auction.Simplex
public meta import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Auction.Simplex

/-!
# `price`: rule engine and LP interaction

Positive forward rules and backtracking on disjunctions, as in `Grow.Linear`.
Also fires rules dynamically on certain atoms and does a simple kind of
conflict-directed learning on backtracking.

The LP is run in the context of a film frame. A contradiction may use local
assumptions on that frame that are known to hold eventually. We discharge
these immediately so the rest of the search needn't be in that context.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Auction

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public theorem otherCase (p q : Prop) (h : p ∨ q) (g : p → False) : q :=
  h.resolve_left g

public theorem note (p : Prop) (h : p) (k : p → False) : False := k h

meta section

open Lean Ultra Ultra.Grow Film

/-- Supply slot expressions (`Seq`s) below and above the two synthetic
film slots. Ordered low to high.

* Each entry of `finite` pairs the slot with a proof of `BigOver` the
  preceding slot (or `Two` for the first). `top` is a proof of
  `Film.FinSlot` for the last entry.
* In `infinite` the first proof should be of `Film.InfSlot`; the rest
  are `BigOver` proofs as above.

Normally slot expressions are already atoms the LP would see (`v a`,
an opaque sequence, etc.). Avoid assigning a composite expression the
LP may build itself (`plus`, `times`, `nat`, etc.) as a slot.
-/
public structure Slots where
  aliases : Aliases := {}
  finite : Array (Expr × Expr) := #[]
  top : Expr := mkConst ``fin_seed
  infinite : Array (Expr × Expr) := #[]
  deriving Inhabited

/-- Result type of a lemma application (known nondependent arrow suffix). -/
public def resultType (type : Expr) (args : Array Expr) : Expr :=
  (args.foldl (fun t _ => t.bindingBody!) type).instantiateRev args

/-! ## Discharging film assumptions -/

/-!
A guard for the case of *extremely* deep proof terms (before performing
other traversals). E.g., power expansion certificates could get very deep
if one feeds the solver many nested powers with very large exponents.
Like other tactics, not designed for hostile input.
-/

partial def checkDepth (e : Expr) : CoreM Unit := do
  discard <| (go e 2048).run' {}
where
  go (e : Expr) (limit : Nat) :
      StateRefT (_root_.Std.HashMap Expr Nat) CoreM Nat := do
    let a := e.approxDepth.toNat
    if a > limit then throwError "price: proof too deep"
    if a < 255 then return a
    if let some d := (← get)[e]? then
      if d > limit then throwError "price: proof too deep"
      return d
    checkSystem "price depth"
    let k := limit - 1
    let d ←
      match e with
      | .app f x | .lam _ f x _ | .forallE _ f x _ => do
        pure (max (← go f k) (← go x k))
      | .letE _ t v b _ => do pure (max (← go t k) (max (← go v k) (← go b k)))
      | .mdata _ x | .proj _ _ x => go x k
      | _ => pure 0
    modify (·.insert e (d+1))
    return d+1

structure Event where
  type : Expr  -- with frame fvar
  later : Expr -- proof of Later
  deriving Inhabited

structure Ambient where
  frame : Expr
  events : PersistentHashMap FVarId Event := {}
  deriving Inhabited

def Ambient.assume (e : Event) (a : Ambient) : CoreM (Expr × Ambient) := do
  let i ← mkFreshFVarId
  return (mkFVar i, { a with events := a.events.insert i e })

def family (a : Ambient) (e : Expr) : Expr :=
  mkLambda `f .default (mkConst ``Frame) (e.abstract #[a.frame])

partial def andTree (a : Ambient) (es : Array Event) (i j : Nat) : Event :=
  if i+1 >= j then es[i]!
  else
    let k := (i+j)/2
    let l := andTree a es i k
    let r := andTree a es k j
    ⟨mkAnd l.type r.type,
      call ``Film.combine #[family a l.type, family a r.type, l.later, r.later]⟩

partial def project (i j : Nat) (h : Expr) (acc : Array Expr) : Array Expr :=
  if i+1 >= j then acc.push h else
    let k := (i+j)/2
    project k j (.proj ``And 1 h) (project i k (.proj ``And 0 h) acc)

def Ambient.close (a : Ambient) (p : Expr) : CoreM Expr := do
  checkDepth p
  let deps := collectFVars {} p
  let mut vars := #[]
  let mut es := #[]
  for i in deps.fvarIds do
    if let some e := a.events.find? i then
      vars := vars.push (mkFVar i)
      es := es.push e
  if es.isEmpty && !deps.fvarIds.contains a.frame.fvarId! then return p
  let h := mkFVar (← mkFreshFVarId)
  let (e, body) :=
    if es.isEmpty then
      -- The frame itself can occur (e.g. in multipliers).
      let t := mkConst ``True
      (⟨t, call ``Film.all #[family a t, family a (mkConst ``True.intro)]⟩, p)
    else
      (andTree a es 0 es.size, p.replaceFVars vars (project 0 es.size h #[]))
  let proof := family a (mkLambda `h .default e.type (body.abstract #[h]))
  return call ``refute #[family a e.type,e.later,proof]

partial def gapChain (arr : Array (Expr × Expr)) (i j : Nat) : Expr :=
  if i+1 >= j then arr[j]!.2
  else
    let k := (i+j)/2
    call ``big_trans #[arr[j]!.1, arr[k]!.1, arr[i]!.1,
      gapChain arr k j, gapChain arr i k]

def start (s : Slots) : CoreM (Ambient × Engine × Hierarchy) := do
  let f := mkFVar (← mkFreshFVarId)
  let a : Ambient := { frame := f }
  let arr := #[(seed.e,default)] ++ s.finite
  let low := call ``loss #[mkConst ``Budget.base, f]
  let hi := call ``high #[f]
  let gap := fun x y => call ``BigOver #[x,y]
  let x := arr.back!.1
  let (p,a) ← a.assume ⟨gap low x, call ``gap_low #[x,s.top]⟩
  let (q,a) ← a.assume ⟨gap hi low, mkConst ``gap_frame⟩
  let arr := (arr.push (low,p)).push (hi,q)
  let (a,arr) ←
    if let some (y,t) := s.infinite[0]? then do
      let (r,a) ← a.assume ⟨gap y hi, call ``gap_high #[y,t]⟩
      pure (a,arr ++ s.infinite.set! 0 (y,r))
    else pure (a,arr)
  return (a, Engine.init ((arr.extract 1).map (·.1)) s.aliases,
    ⟨arr.size, fun x y => gapChain arr y.id x.id⟩)

/-! ## Rule saturation

Solver hypotheses (rules) use the following syntax:

* propositional atoms (see `effects`, e.g. `P`, `EE`, `Claim`, `¬Le`) and False;
* implications from such atoms (nondependent);
* conjunctions, disjunctions.

Use syntactic applications (not redexes); canonical Seq terms (see the
parser); syntactic tags in Claim. `Later` takes a lambda returning a Claim.
-/

structure State where
  known : PersistentHashMap Expr Expr := {}
  watch : PersistentHashMap Expr (List Rule) := {}
  pending : Array Rule := #[]
  index : Nat := 0
  splits : List Rule := []
  claims : Array Rule := #[]
  ambient : Ambient
  engine : Engine
  deriving Inhabited

def State.push (s : State) (r : Rule) : State := { s with pending := s.pending.push r }

def State.useLemma (s : State) (env : Environment) (n : Name) (args : Array Expr) (prio : Nat := 1) :
    State :=
  s.push ⟨resultType ((env.find? n).get!).type args, call n args, prio⟩

/-
We repurpose the rule priority on LP rows as a marker for rows discouraged
as factors in nonlinear lifting. Ordinarily priority 0-9 is the priority
of case splits (lower means split earlier, subject to conflict scores).
Two special values:

* costly: may multiply, but no product involving two costly factors.
* expensive: don't multiply. E.g., if we know x<y with a huge gap we
  allow y-x > 0 as a factor but not the version with the gap.

This is to reduce the number of products generated, and avoid growing
the degrees in certain special variables too much.
-/

def costly := 10
def expensive := 11

def factorCost (prio : Nat) : Nat :=
  if prio == costly then 4 else if prio == expensive then 8 else 0

/-- Consequences of a new atomic fact, including LP inputs. -/
def effects (env : Environment) (s : State) (r : Rule) : State :=
  let go (n : Name) (args : Array Expr) (prio : Nat) := s.useLemma env n (args.push r.proof) prio
  match_expr r.type with
  | P x => go ``p_row #[x] 1
  | N x => go ``n_row #[x] 1
  | EE x y =>
    let args := #[x,y,r.proof]
    let s := s.useLemma env ``claim_eq args
    let s := s.useLemma env ``eqRule args
    let s := s.useLemma env ``fixed_eq args
    s.useLemma env ``whole_eq args
  | EN x y => go ``neRule #[x,y] 1
  | EL x y => (go ``leRule #[x,y] 1).useLemma env ``le_row #[x,y,r.proof]
  | ET x y => (go ``ltRule #[x,y] 3).useLemma env ``lt_row #[x,y,r.proof]
  | Fixed x => go ``fits #[x] costly
  | Read.AtMost b x y =>
    let s := go ``ofBudget #[b,x,y] 1
    if b.isConstOf ``Budget.base then s.useLemma env ``cover_base #[x,y,r.proof] costly
    else s
  | Read.Below b x y =>
    (go ``ofNotBudget #[b,y,x] 1).useLemma env ``beat_all #[b,x,y,r.proof] costly
  | Le t x y =>
    if t.isConstOf ``Tolerance.exact then go ``claim_le #[x,y] 1
    else if t.isAppOfArity ``tol 1 then go ``charge #[t.appArg!,x,y] 1
    else s
  | Not a =>
    match_expr a with
    | Le t x y =>
      if t.isConstOf ``Tolerance.exact then
        let args := #[x,y,r.proof]
        let s := s.useLemma env ``claim_notLe args
        let s := s.useLemma env ``round args
        s.useLemma env ``tighten args costly
      else if t.isAppOfArity ``tol 1 then
        (go ``profit #[t.appArg!,x,y] expensive).useLemma env ``profit_raw #[t.appArg!,x,y,r.proof]
      else s
    | _ => s
  | Claim _ _ => { s with claims := s.claims.push r }
  | Later _ => { s with claims := s.claims.push r }
  | _ => s

def eqPair? (a b : Expr) : Option (Expr × Expr) := do
  guard (a.isAppOfArity ``Le 3 && (a.getArg! 0).isConstOf ``Tolerance.exact)
  let x := a.getArg! 1
  let y := a.getArg! 2
  guard (b == call ``Le #[mkConst ``Tolerance.exact,y,x])
  return (x,y)

partial def State.fire (env : Environment) (s : State) (r : Rule) : Except Expr State := do
  let e := r.type
  if s.known.contains e then return s
  let s := { s with known := s.known.insert e r.proof }
  if e.isForall then
    let a := e.bindingDomain!
    if let some p := s.known.find? a then s.fire env (r.mp p)
    else return { s with watch := s.watch.insert a (r :: s.watch.findD a []) }
  else if e.isAppOfArity ``And 2 then
    let a := e.appFn!.appArg!
    let b := e.appArg!
    if let some (x,y) := eqPair? a b then
      -- No rule antecedents refer to these, so instead of two inequalities
      -- keep the equality.
      return s.useLemma env ``claim_pair #[x,y,r.proof]
    let s ← s.fire env ⟨a,.proj ``And 0 r.proof,r.priority⟩
    s.fire env ⟨b,.proj ``And 1 r.proof,r.priority⟩
  else if e.isAppOfArity ``Or 2 then
    return { s with splits := r :: s.splits }
  else
    if e.isConstOf ``False then throw r.proof
    let pending := (s.watch.findD e []).foldl (fun ps k => ps.push (k.mp r.proof)) s.pending
    return effects env { s with pending } r

partial def State.saturate (env : Environment) (s : State) : Except Expr State := do
  if h : s.index < s.pending.size then
    let r := s.pending[s.index]
    State.saturate env (← State.fire env { s with index := s.index + 1 } r)
  else return { s with pending := #[], index := 0 }

def State.sendClaims (s : State) : CoreM State := do
  let mut a := s.ambient
  let mut engine := s.engine
  for r in s.claims do
    let (t, p, amb) ←
      if r.type.isAppOfArity ``Later 1 then do
        let t := (mkApp r.type.appArg! a.frame).headBeta
        let (p,amb) ← a.assume ⟨t,r.proof⟩
        pure (t,p,amb)
      else pure (r.type,r.proof,a)
    a := amb
    unless t.isAppOfArity ``Claim 2 do throwError "price: not LP claim"
    let mode := t.getArg! 0
    let tag := if mode.isConstOf ``Tag.weak then Tag.weak
      else if mode.isConstOf ``Tag.strict then Tag.strict else Tag.zero
    engine ← engine.add tag t.appArg! p (factorCost r.priority)
  return { s with engine, ambient := a, claims := #[] }

/-! ## Backtracking -/

initialize registerTraceClass `OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Auction.search

def step (s : State) (h : Hierarchy) (heavy : Bool) : CoreM (Except Expr State) := do
  match s.saturate (← getEnv) with
  | .error p => return .error p
  | .ok s =>
    let s ← s.sendClaims
    let act := if heavy then s.engine.fullSolve h else s.engine.lightSolve h
    trace[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Auction.search] "LP {s.engine.entries.size} rows"
    match ← act.run with
    | .error p => return .error (← s.ambient.close p)
    | .ok engine => return .ok { s with engine }

def State.met (s : State) (e : Expr) : Nat → Bool
  | 0 => s.known.contains e
  | n + 1 =>
    s.known.contains e ||
    if e.isAppOfArity ``Or 2 then
      s.met e.appFn!.appArg! n || s.met e.appArg! n
    else if e.isAppOfArity ``And 2 then
      s.met e.appFn!.appArg! n && s.met e.appArg! n
    else false

structure Decision where
  rule : Rule
  before : State
  var : FVarId

/-- Shared learned proof. We close learned facts over dependencies
(the open decisions contributing to them) and temporarily replace these
closures by free variables. This makes dependency tracking cheaper and
avoids DAG blowup under abstraction. No synthetic variables occur in
decision types or these lemma types.
-/
structure Learned where
  var : FVarId
  type : Expr
  value : Expr

def wrapProof (locals : List Learned) (p : Expr) : CoreM Expr := do
  if locals.isEmpty then return p
  let mut deps := collectFVars {} p
  let mut used := #[]
  for r in locals do
    if deps.fvarSet.contains r.var then
      checkDepth r.value
      deps := collectFVars deps r.value
      used := used.push r
  let mut vars := used.reverse.map fun r => mkFVar r.var
  let mut q := p.abstract vars
  for r in used do
    checkSystem "price closure"
    vars := vars.pop
    q := call ``note #[r.type, r.value.abstract vars, mkLambda `h .default r.type q]
  checkDepth q
  return q

structure Cursor where
  state : State
  stack : List Decision
  scores : PersistentHashMap Expr Nat := {}
  locals : List Learned := [] -- latest first

def Cursor.pick? (c : Cursor) : Option Rule := Id.run do
  let mut best := none
  let mut high := 0
  for r in c.state.splits do
    let k := c.scores.findD r.type 0
    if let some b := best then
      if k < high || (k == high && b.priority ≤ r.priority) then continue
    unless c.state.met r.type.appFn!.appArg! 4 || c.state.met r.type.appArg! 4 do
      best := some r
      high := k
  return best

def State.branch (s : State) (r : Rule) (second : Bool) (p : Expr) : State :=
  let t := if second then r.type.appArg! else r.type.appFn!.appArg!
  s.push ⟨t,p,r.priority⟩

def decideBranch (c : Cursor) (r : Rule) (i : FVarId) : Cursor :=
  { c with
    stack := ⟨r,c.state,i⟩ :: c.stack
    state := c.state.branch r false (mkFVar i) }

/-- A simple learning scheme. On conflict, find the latest decision contributing
to it. That decision took one side of a disjunction; now conclude the other side,
possibly at a much earlier level where all assumptions needed for this
deduction have already been made. -/
def learn (c : Cursor) (p : Expr) : CoreM (Option Cursor) := do
  checkDepth p
  let deps := collectFVars {} p
  let d :: stack := c.stack.dropWhile (fun d => !deps.fvarSet.contains d.var) | return none
  checkDepth d.rule.proof
  let a := d.rule.type.appFn!.appArg!
  let b := d.rule.type.appArg!
  let proof := call ``otherCase #[a,b,d.rule.proof,
    mkLambda `hp .default a (p.abstract #[mkFVar d.var])]
  let allDeps := collectFVars deps d.rule.proof
  let used := stack.filter fun t => allDeps.fvarSet.contains t.var
  let vars := used.toArray.map fun t => mkFVar t.var
  let mut value := proof.abstract vars
  let mut type := b
  for t in used.reverse do
    let premise := t.rule.type.appFn!.appArg!
    type := mkForall `h .default premise type
    value := mkLambda `h .default premise value
  let i ← mkFreshFVarId
  let branchProof := mkAppN (mkFVar i) vars
  let mut stack' := stack
  let mut state := d.before
  for t in stack do
    if allDeps.fvarSet.contains t.var then break
    state := t.before
    stack' := stack'.tail
  let scores := c.scores.insert d.rule.type (c.scores.findD d.rule.type 0 + 1)
  return some ⟨state.branch d.rule true branchProof, stack', scores,
    ⟨i,type,value⟩ :: c.locals⟩

def search (s : State) (h : Hierarchy) (heavy : Bool) : CoreM (Option Expr) := do
  let mut c : Cursor := { state := s, stack := [] }
  for _ in [:600] do
    checkSystem "price search"
    match ← step c.state h heavy with
    | .error p =>
      let some next ← learn c p | return some (← wrapProof c.locals p)
      c := next
      trace[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Auction.search] "jump to {c.stack.length}"
    | .ok state =>
      c := { c with state }
      let some r := c.pick? | return none
      trace[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Auction.search] "depth {c.stack.length}, split[{r.priority}] {r.type}"
      c := decideBranch c r (← mkFreshFVarId)
  return none

public def refutation (slots : Slots) (rules : Array Rule) : CoreM Expr := do
  let (ambient, engine, hierarchy) ← start slots
  let s := { pending := rules, ambient, engine }
  if let some p ← search s hierarchy false then return p
  trace[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Auction.search] "strengthening"
  if let some p ← search s hierarchy true then return p
  throwError "price did not find a contradiction"

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Auction
