module
public import OAI.NumberTheory.HeckeWeil.Money.Oracle
public import OAI.NumberTheory.HeckeWeil.Money.Boost
public import OAI.NumberTheory.HeckeWeil.Money.Scope

public meta section
namespace OAI.NumberTheory.HeckeWeil.Money
open Lean Meta Search

/-- Configuration for `money`. -/
structure Config extends ParseConfig where
  /-- Wrap proof as an auxiliary theorem. -/
  aux : Bool := true
  /-- Search budget (approximate work units; 0 to disable solver). -/
  budget : Nat := 160000
  /-- Use hypothesis pruning. -/
  prune : Bool := true
  /-- Use logarithmic rules. -/
  logs : Bool := true
  /-- Solver selection: 0 automatic; 1 base only; 2 with product expansion;
  3 more polynomial; 4 field (target denominators). -/
  mode : Nat := 0
  /-- Max bridge search level (0–3). -/
  strength : Nat := 3
  /-- Expansion budget. -/
  expansion : Nat := 80
  deriving Inhabited

initialize registerTraceClass `money
initialize registerTraceClass `money.model
initialize registerTraceClass `money.search

namespace Driver

def describe : Stop → String
| .proof _ => "solved"
| .limit => "slice"
| .stuck => "stuck"

/-- Short approximation. -/
def fmt (q : Rat) : String :=
  let s := fun (n : Nat) =>
    if n < 10000000 then toString n else "~2^" ++ toString n.log2
  (if q < 0 then "-" else "") ++ s q.num.natAbs ++
    if q.den == 1 then "" else "/" ++ s q.den

def showModel (o : Oracle) (s : Session) : MessageData := Id.run do
  let w := o.w
  let v := s.m.lp.val
  let mut msg := m!"Approximate LP assignment"
  for i in w.live do
    msg := msg ++ m!"\n{i}: {s.v i} : {fmt (v i / v 1)}"
    if let some l := w.l? i then msg := msg ++ m!" (log {fmt (v l / v 1)})"
  return msg

def showEvent (s : Session) (e : Event) : MessageData :=
  let f := Fact.expr s.v
  match e with
  | .conflict cs => m!"conflict {cs.map f}"
  | .learn l out deps => m!"learn {l}: {f out} using {deps.map f}"
  | .decide d => m!"decide {f d}"
  | .split r => m!"rule {f r.out} from {r.deps.map f}"

/-- One strategy in the portfolio. -/
structure Candidate where
  scope : Scopes.Scope
  logs : Bool
  boost : Boost.Level
  /-- Scheduling lag (in work units). -/
  lag : Nat
  /-- Charge work at this percent for scheduling. -/
  factor : Nat := 100

def Candidate.name (c : Candidate) : String :=
  let mode := if c.logs then "" else " lin"
  let boost := match c.boost with
    | .off => ""
    | .expand => " expand"
    | .field => " field"
    | .overlap => " overlap"
  c.scope.label ++ mode ++ boost

def plan (p : Problem) (cfg : Config) : Array Candidate := Id.run do
  let mut out := #[]
  for (scope, i) in (Scopes.portfolio p cfg.prune).zipIdx do
    let prof := scope.profile
    let logs := cfg.logs && prof.nonlinear > 0
    let lag := if i == 0 then 0 else
      (if i == 1 then 7000 else 16000) + (prof.size - 50) * 200
    if cfg.mode != 0 then
      let boost := match cfg.mode with
        | 2 => Boost.Level.expand
        | 3 => .overlap
        | 4 => .field
        | _ => .off
      out := out.push { scope, logs := cfg.logs, lag, boost }
      continue
    out := out.push { scope, logs, lag, boost := .off }
    if prof.nonlinear > 0 then
      let large := prof.size - 40
      let base := lag + large * 400
      if prof.variablePower && logs then
        out := out.push ⟨scope, true, .expand, base + 8500, 130⟩
      out := out.push ⟨scope, logs, .overlap, base + 15000, 125⟩
      if prof.inverse then
        if !prof.transcendental || !logs then
          out := out.push ⟨scope, false, .field, base + 12000, 130⟩
        if logs then out := out.push ⟨scope, true, .field, base + 30000, 140⟩
  return out

structure Runner where
  c : Candidate
  state : Option (Oracle × Session) := none
  nextStrength : Nat := 1

def Runner.work (r : Runner) := if let some (_, s) := r.state then s.work else 0

/-- Scheduling priority (lower better). -/
def Runner.score (r : Runner) :=
  let delay := if r.nextStrength < 2 then 0 else if r.nextStrength == 2 then 7000 else 26000
  r.c.lag + delay + r.work * r.c.factor / 100

def pop : List Runner → Option (Runner × List Runner)
| [] => none
| r :: rs =>
  if let some (s, rest) := pop rs then
    if s.score < r.score then some (s, r :: rest) else some (r, rs)
  else some (r, rs)

/-- Internal heuristic parameters. For the extra rules and splitter,
same requirements as on the default strategy: generate correct proofs
under the same assumptions on inputs, etc. -/
structure Heuristic where
  boostDelay : Nat := 0
  more : World → Array Rule := fun _ => #[]
  pick : Oracle → Nat → Session → Option Splitter × Nat := Oracle.pick

def start? (p : Problem) (cfg : Config) (h : Heuristic) (debug : Bool) (c : Candidate) :
    Option (Oracle × Session) := do
  let small := Closure.start { p with inputs := c.scope.facts } c.logs
  let w := Closure.finish ((Boost.run c.boost cfg.expansion).run small).2
  if c.boost != .off && w.extra.isEmpty && cfg.mode == 0 then none
  else
    let (w, db) := w.database
    let extra := h.more w
    let db := if extra.isEmpty then db else { db with rules := db.rules ++ extra }
    let o := Oracle.mkFor w db
    let s := Search.add (Search.start w.arena.v w.arena.terms.size debug) db.rules
    some (o, s.charge (2 * db.rules.size))

/-- Staggered start and weighted rotation of several solving strategies.
Solvers ramp up theory strength if reaching putative countermodels. Budget
approximate: we check it between slices so small increases don't perturb
prior solving. -/
partial def race (p : Problem) (cfg : Config) (h : Heuristic) (debug : Bool)
    (rs : List Runner) (budget : Nat) : MetaM Expr := do
  let some (r, rest) := pop rs
    | throwError "money failed (see trace.money; reached candidate models)"
  if budget == 0 then
    throwError "money failed (search budget; see trace.money)"
  Core.checkSystem "money"
  let hb ← IO.getNumHeartbeats
  let work := r.work
  let some (o, s) := (r.state.orElse fun _ => start? p cfg h debug r.c)
    | return ← race p cfg h debug rest budget
  let top := if r.c.logs then min cfg.strength 3 else 0
  let k := min r.nextStrength top
  let (stop, s) := Search.run (h.pick o k) s (s.work + 6000)
  let used := ((← IO.getNumHeartbeats) - hb) / 1000
  trace[money] "{r.c.name}/{k} [{o.w.inputs.size} in, {o.w.live.size} t]: {describe stop} \
    after {s.steps} steps, {s.work} work ({used} k-hb)"
  if let some es := s.events then
    for e in es do trace[money.search] "{showEvent s e}"
  let budget := budget - (s.work - work)
  let s := if debug then { s with events := some #[] } else s
  match stop with
  | .proof t => return t.get
  | .limit => race p cfg h debug (⟨r.c, some (o, s), k⟩ :: rest) budget
  | .stuck =>
    if k < top then
      race p cfg h debug (⟨r.c, some (o, s), k + 1⟩ :: rest) budget
    else
      trace[money.model] "{r.c.name}\n{showModel o s}"
      race p cfg h debug rest budget

def solve (p : Problem) (cfg : Config) (h : Heuristic) : MetaM Expr := do
  let rs : List Runner := (plan p cfg).toList.map fun c =>
    { c := if c.boost == .off then c else { c with lag := c.lag + h.boostDelay } }
  race p cfg h (← isTracingEnabledFor `money.search) rs cfg.budget

/-- Split conjunctions. Solve each distinct leaf goal separately. -/
partial def split (reader : Parser.Reader) (leaf : Expr → MetaM Expr)
    (type : Expr) : StateRefT (Std.HashMap Expr Expr) MetaM Expr := withIncRecDepth do
  if let some pf := (← get)[type]? then return pf
  let pair ← liftM (withNewMCtxDepth ((Parser.conjunction? type reader).run' {}) : MetaM _)
  let pf ← if let some (a, b) := pair then
    pure (mkApp4 (mkConst ``And.intro) a b (← split reader leaf a) (← split reader leaf b))
  else liftM (leaf type)
  modify (·.insert type pf)
  return pf

end Driver

/-- Optional customization for tactic wrappers. Entries in `unfolds`, `adds`
as in `money_unfold`, `money_add`, with the same caveats.
Proof terms as usual must be well-typed. See `OAI.NumberTheory.HeckeWeil.Money`. -/
structure Setup where
  unfolds : Array Name := #[]
  adds : Array (Name × Name) := #[]
  /-- Extra arguments computed before refuting the target.
  Put after explicit facts, even with `only`. -/
  extras : MetaM (Array Parser.Argument) := pure #[]
  hooks : Array Hook := #[]

def Setup.withExt (s : Setup) (ext : Ext) : Ext where
  unfold := s.unfolds.foldl NameSet.insert ext.unfold
  add := s.adds.foldl (fun m (head, lemmaName) =>
    m.insert head (lemmaName :: m.getD head [])) ext.add

/-- Internal: prepare search heuristic via an extra parsing step after
the initial arguments, before draining triggers and running hooks; then specialize to
the final parsed problem. -/
abbrev Preparation := Parser.P (Problem → Driver.Heuristic)

/-- Prove the target using explicit proofs and optionally the local context.
Wrappers can supply hooks. -/
def prove (type : Expr) (args : Array Expr := #[]) (only := false)
    (cfg : Config := {}) (s : Setup := {})
    (prepare : Preparation := pure fun _ => {}) : MetaM Expr := do
  let type ← instantiateMVars type
  unless ← isProp type do throwError "money expected a Prop goal"
  let mut locals := #[]
  if !only then
    locals := (← getPropHyps).reverse.map fun id =>
      { pf := mkFVar id, focus := false : Parser.Argument }
  let facts := args.map (fun pf => { pf := pf : Parser.Argument }) ++ (← s.extras) ++ locals
  let reader : Parser.Reader :=
    { toParseConfig := cfg.toParseConfig, ext := s.withExt (extension.getState (← getEnv)) }
  let leaf := fun type => withLocalDeclD `against (mkNot type) fun h => do
    let start ← IO.getNumHeartbeats
    let (p, heuristic) ← Parser.collect reader (#[{ pf := h }] ++ facts) s.hooks prepare
    let pf ← Driver.solve p cfg (heuristic p)
    let pf ← if cfg.aux then mkAuxTheorem (mkConst ``False) pf (zetaDelta := true) else pure pf
    trace[money] "total {((← IO.getNumHeartbeats) - start) / 1000} k-hb"
    return mkApp2 (mkConst ``Classical.byContradiction) type (← mkLambdaFVars #[h] pf)
  (Driver.split reader leaf type).run' {}

open Elab Tactic

declare_config_elab elabConfig Config

syntax moneyArgs := optConfig (&" only")? (" [" term,* "]")?

syntax (name := moneyTac) &"money" moneyArgs : tactic

/-- Entry for `money`-like tactics: `moneyArgs` syntax, optional hooks. -/
def evalMoney (stx : TSyntax ``moneyArgs) (s : Setup := {})
    (prepare : Preparation := pure fun _ => {}) : TacticM Unit := do
  let `(tactic| money $cfg:optConfig $[only%$only]? $[[$args,*]]?) ←
      `(tactic| money $stx:moneyArgs)
    | throwUnsupportedSyntax
  let goal ← getMainGoal
  goal.withContext do
    let cfg ← elabConfig cfg
    let args ← if let some args := args then
      args.getElems.mapM fun t => elabTerm t none
    else pure #[]
    goal.checkNotAssigned `money
    let pf ← prove (← goal.getType) args only.isSome cfg s prepare
    unless ← goal.checkedAssign pf do throwError "failed money assignment"
  replaceMainGoal []

@[tactic moneyTac] def moneyTacElab : Tactic :=
  fun stx => evalMoney ⟨stx[1]⟩

end OAI.NumberTheory.HeckeWeil.Money
