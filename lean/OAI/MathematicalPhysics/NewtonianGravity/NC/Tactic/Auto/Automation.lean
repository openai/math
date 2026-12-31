module

public import OAI.MathematicalPhysics.NewtonianGravity.NC.Tactic
public meta import Lean.Elab.Tactic.ElabTerm

/-!
# The `nc` tactic

Recursive tactic for families of compositional closure lemmas.
The main application here is proving predicates like `Runs` (discrete computation),
`RunsR` (numerical computation), and `NCAt` (analytic germs plus computation).
This module doesn't refer to those definitions; it's a generic metaprogram.

## Usage

* `nc` for goals like `RunsR m C (fun a => ...)`, with facts like
  `hx : RunsR m C x` in the context. Recursively applies lemmas. May leave
  subgoals, including side conditions.
* `nc [term1, term2]` can also use those proofs (like extra local hypotheses).
  Elaborated like the argument of `apply`, then required to be ground
  (no metavariables, even level metavariables).
* `nc only`, `nc only [term1, term2]` exclude pre-existing local hypotheses.

Typical shape:
```
example {x : α → ℝ} (hx : RunsR m C x) :
    RunsR m C (fun a => (x a + 1) * x a) := by nc
```
For this to work we need the imports with *marked lemmas* for `+`, `1`, `*`.
See `NC.Tactic` for how lemmas and predicates are registered and indexed.

Some predicates are marked `intro`, e.g. a predicate `Each` for access
at given indices. The tactic can introduce the variables in the definition.

Designed also to handle **context extension**. If you have e.g.
```
h : Runs m C x
e : Ext C D p
```
the tactic may derive `Runs m D (fun b => x (p b))` to use as an extra
fact. It expects explicit `Ext` hypotheses in order (root to leaf);
this includes new hypotheses under binders introduced as above.
This and mode promotion (NC ⇒ other modes) depend on registered bridges.

Limitations and debugging:

* Syntactic indexing. Unfold your definitions if needed; use explicit
  `fun b => x (p b)` rather than `x ∘ p`, `fun b => b` rather than `id`.
* Use on Prop goals in a ground context (goal must not contain metavariables;
  also assume no metavariables hidden in local definitions, instances etc.).
* No backtracking. Local lemmas (including universally quantified ones)
  can get in the way, or even make the tactic loop. Try `only`.
* Check the lemma unifies *at reducible transparency*. This also applies to
  matching facts. E.g., the encoding of a natural (`code n`) and `n` may
  not match. There are special cases, e.g., Lean bumps the transparency
  on instance arguments. Also `nc_alias` is opened at the head of a goal
  or pattern.
* Options: `trace.nc` for paths taken; `trace.nc.match` for some more details
  on the matcher. Can use `trace.Meta.isDefEq` for unification.
* Avoid reliance on `nc` *not* making progress when new rules are added in
  imports (e.g., a sequence `nc; ...` can break if a new rule starts
  applying). Can use explicit tactics to solve the side conditions first,
  and give `nc` those proofs.
* Can also do `attribute [local nc] SomeLemma` (if a global rule is
  appropriate, better mark `@[nc]` at source).

## Implementation

For each goal of a registered predicate try a rule matching by index (predicate
and head operation) and defeq (using Lean's unifier, then synthesizing remaining
instances). Require leftover parameters to be independent Prop goals; recurse to
solve them. No backtracking. Goals cached locally (including unsolved ones).
Order:

1. Local fact (rule without binders), directly or via a bridge.
2. Local rule with binders, directly or via a bridge.
3. Global `@[nc]` rule. By priority (larger first), then exact vs wildcard
   index, ties broken by name.
4. Open `intro` predicate and recurse.

If a goal looks like a forall ending with a registered predicate, introduce
the leading binders and continue; if this isn't a registered predicate, only
try matching facts in the binder-free case.

Local rules come from local hypotheses, extra arguments as above, and
forward-derived facts. A rule ending in an `intro` predicate is also added
with that predicate opened (one layer).

Bridges, additional attributes defined here:

* `@[nc_via]` on a lemma ending `A → B`, to solve goal `B` provided a
  local rule matches `A`. The head operation index should be the same.
  E.g. to use an NC hypothesis in another mode.
* `@[nc_forward]` on a lemma ending `A → E → B`, with `E` an “edge”
  like `Ext`. The tactic processes **input** edges in order. For each such
  edge, combines with previously known facts to derive new ones by the
  lemma (by matching the two premises). Keep the resulting closure small!

Indexing is explained in `NC.Tactic`. In particular, a pattern that is
constant (after head βζ reduction) requires a constant target. This restriction
also applies to local rules with binders. Another detail is the guard for
application patterns with wildcard head (like `fun a => x a (i a)`):
if the final argument is not a distinguished bound variable, target must
also have an application with final argument not such a variable. In this
case we additionally unify these arguments and corresponding function parts.

Priority convention for rule authors:

* `high` (10000) for base cases like constant-function rules where appropriate.
* Default (1000) for ordinary rules. Maybe 2000 for specialized patterns,
  500 or `low` (100) for generic ones.
* Smaller priorities for fallbacks like function evaluation and composition.
-/

public meta section

namespace OAI.MathematicalPhysics.NewtonianGravity.NC.Tactic.Auto

open Lean Meta

initialize registerTraceClass `nc
initialize registerTraceClass `nc.match

/-! ## Shapes of rules -/

/-- A goal or pattern conclusion (then may contain loose bvars).
Expanded any `nc_alias` already. -/
structure Keyed where
  type : Expr
  pred : Name
  info : Option PredInfo := none
  head : Head := .wild
  constant : Bool := false

structure Binder where
  domain : Expr
  inst : Bool

structure Pattern where
  binders : Array Binder
  conclusion : Keyed

structure Rule extends Pattern where
  proof : Expr

def pattern (db : Rules) (type : Expr) (init : Array Binder := #[]) : CoreM Pattern := do
  let mut binders := init
  let mut t := type
  repeat
    if !t.isForall then t ← db.expand t
    let .forallE _ d b bi := t | break
    binders := binders.push ⟨d, bi.isInstImplicit⟩
    t := b
  let pred := t.getAppFn.constName?.getD .anonymous
  let some i := db.preds.find? pred
    | return ⟨binders, { type := t, pred }⟩
  let some body := i.body? t
    | throwError "missing nc predicate argument for {pred}"
  return ⟨binders, {
    type := t, pred, info := some i, head := i.head body
    constant := !(List.range i.arity).any body.hasLooseBVar
  }⟩

def Keyed.canOpen (k : Keyed) : Bool :=
  k.info.any (·.introduce)

def Keyed.openType (k : Keyed) : CoreM Expr := do
  let ci ← getConstInfo k.pred
  unless ci.hasValue do throwError "expected {k.pred} to unfold"
  let e ← Core.instantiateValueLevelParams ci k.type.getAppFn.constLevels!
  return headReduce (mkAppRev e k.type.getAppRevArgs)

def mkRule? (db : Rules) (name : Name) : MetaM (Option Rule) := do
  -- Need only the type. Skip declarations not visible (e.g. if exporting).
  let some v := (← getEnv).findConstVal? name | return none
  let us ← mkFreshLevelMVars v.levelParams.length
  let ty ← instantiateTypeLevelParams v us
  return some ⟨← pattern db ty, mkConst name us⟩

/-! ## Bridge rules -/

inductive Bridge where
  | via (decl outPred inPred : Name)
  | forward (decl edge premise : Name)
  deriving Inhabited

structure Bridges where
  via : NameMap (List (Name × Name)) := {}
  forward : NameMap (NameMap (List Name)) := {}
  deriving Inhabited

initialize bridgeExt : SimpleScopedEnvExtension Bridge Bridges ←
  registerSimpleScopedEnvExtension {
    initial := {}
    addEntry := fun s e => match e with
      | .via d o i =>
        let ds := (s.via.find? o).getD []
        let ds := ((d, i) :: ds).mergeSort (fun a b => !(b.1.lt a.1))
        { s with via := s.via.insert o ds }
      | .forward d f g =>
        let ts := (s.forward.find? f).getD {}
        let ds := (d :: (ts.find? g).getD []).mergeSort (fun a b => !(b.lt a))
        { s with forward := s.forward.insert f (ts.insert g ds) }
  }

/-- To solve via a goal of the same index, using a local rule. -/
syntax (name := nc_via) &"nc_via" : attr
/-- Two-premise forward rule. -/
syntax (name := nc_forward) &"nc_forward" : attr

def Pattern.premise (p : Pattern) (db : Rules) (fromRight : Nat) : CoreM Name := do
  if let some b := p.binders.reverse[fromRight]? then
    if let some n := (← db.expand b.domain).getAppFn.constName? then return n
  throwError "expected premise with a constant head"

initialize
  registerBuiltinAttribute {
    name := `nc_via
    descr := "via bridge rule for nc"
    add := fun d _ k => do
      ensureAttrDeclIsPublic `nc_via d k
      let db ← getRules
      let p ← pattern db (← getConstVal d).type
      bridgeExt.add (.via d p.conclusion.pred (← p.premise db 0)) k
  }
  registerBuiltinAttribute {
    name := `nc_forward
    descr := "forward bridge rule for nc"
    add := fun d _ k => do
      ensureAttrDeclIsPublic `nc_forward d k
      let db ← getRules
      let p ← pattern db (← getConstVal d).type
      bridgeExt.add (.forward d (← p.premise db 0) (← p.premise db 1)) k
  }

/-! ## Matcher

Use Lean's unifier at increased metavariable depth; all input goal expressions
etc. expected ground. Output is an application of the lemma specialized with
(instantiated) arguments, except possibly independent Prop goals. -/

structure Step where
  goals : Array Expr
  build : Array Expr → Expr

def Rule.mkArgs (r : Rule) : MetaM (Array Expr) := do
  let mut args := #[]
  for b in r.binders do
    args := args.push (← mkFreshExprMVar (b.domain.instantiateRev args))
  return args

def Rule.finish? (r : Rule) (args : Array Expr) : MetaM (Option Step) := do
  -- Remaining instance arguments.
  for b in r.binders, e in args do
    if b.inst && !(← e.mvarId!.isAssigned) then
      let ty ← instantiateMVars (← e.mvarId!.getType)
      let .some v ← trySynthInstance ty | return none
      unless ← isDefEq e v do return none
  -- Require ground arguments or unassigned metavariables with ground type in Prop.
  let proof ← instantiateMVars r.proof
  if proof.hasMVar then
    trace[nc.match] "unresolved levels in {proof}"
    return none
  let mut goals := #[]
  let mut recipe : Array (Expr ⊕ Nat) := #[]
  for e in args do
    let v ← instantiateMVars e
    if !v.hasMVar then
      recipe := recipe.push (.inl v)
    else if v == e && !(← e.mvarId!.isAssignedOrDelayedAssigned) then
      let ty ← instantiateMVars (← e.mvarId!.getType)
      if ty.hasMVar || !(← isProp ty) then
        trace[nc.match] "unresolved argument of type {ty}"
        return none
      recipe := recipe.push (.inr goals.size)
      goals := goals.push ty
    else
      trace[nc.match] "unresolved argument: {v}"
      return none
  return some ⟨goals, fun gs =>
    mkAppN proof (recipe.map fun
      | .inl v => v
      | .inr i => gs[i]!)⟩

/-- For a wildcard-head application pattern like `fun a => f a (i a)`, require
a syntactic application with argument not a bare bound variable. Also unify at
this application boundary. This helps wildcard rules for composition and
function evaluation. -/
def checkApp (info : PredInfo) (pat tgt : Expr) : MetaM Bool := do
  let some (.app f x) := info.body? pat | return true
  if !f.getAppFn.isMVar || (headReduce x).isBVar then return true
  let some (.app g y) := info.body? tgt | return false
  if (headReduce y).isBVar then return false
  let some (lf, lx) ← wrap pat f x | return false
  let some (lg, ly) ← wrap tgt g y | return false
  isDefEq lx ly <&&> isDefEq lf lg
where
  -- Re-close as lambdas with the corresponding binders.
  wrap (ty f x : Expr) : MetaM (Option (Expr × Expr)) := do
    let type ← inferType ty.getAppRevArgs[info.skip]!
    forallBoundedTelescope type info.arity fun xs _ => do
      if xs.size != info.arity then return none
      return some (← mkLambdaFVars xs (f.instantiateRev xs),
                   ← mkLambdaFVars xs (x.instantiateRev xs))

def Rule.stepCore? (r : Rule) (t : Keyed) : MetaM (Option Step) := do
  if r.conclusion.constant && !t.constant then return none
  trace[nc.match] "trying {r.proof} for {t.type}"
  let args ← r.mkArgs
  let pat := r.conclusion.type.instantiateRev args
  if r.conclusion.head == .wild then
    if let some i := t.info then
      unless ← checkApp i pat t.type do return none
  unless ← isDefEq pat t.type do return none
  r.finish? args

/-- Try unifying the conclusion. The local ground case (no binders) doesn't
need specialization and we don't enforce syntactic constancy there. -/
def Rule.step? (r : Rule) (t : Keyed) : MetaM (Option Step) := withNewMCtxDepth do
  if r.binders.isEmpty then
    unless ← isDefEq r.conclusion.type t.type do return none
    return some ⟨#[], fun _ => r.proof⟩
  r.stepCore? t

def stepConst? (db : Rules) (name : Name) (t : Keyed) : MetaM (Option Step) :=
  withNewMCtxDepth do
    let some r ← mkRule? db name | return none
    r.stepCore? t

/-- Unify with two given premises to derive a new fact. -/
def forward? (db : Rules) (name : Name) (edge premise : Rule) : MetaM (Option Rule) :=
  withNewMCtxDepth do
    let some r ← mkRule? db name | return none
    let args ← r.mkArgs
    if args.size < 2 then return none
    unless ← fill args.back! edge do return none
    unless ← fill args[args.size - 2]! premise do return none
    let some step ← r.finish? args | return none
    unless step.goals.isEmpty do return none
    let type ← instantiateMVars (r.conclusion.type.instantiateRev args)
    if type.hasMVar then return none
    trace[nc] "{name} derived {type}"
    return some ⟨← pattern db type, step.build #[]⟩
where
  fill (arg : Expr) (premise : Rule) : MetaM Bool := do
    let m := arg.mvarId!
    unless ← isDefEq (← db.expand (← m.getType)) premise.conclusion.type do return false
    if ← m.isAssignedOrDelayedAssigned then return false
    -- The premise is a fact, so its (ground) proof has the conclusion type
    -- we just matched (up to alias expansion etc.).
    m.assign premise.proof
    return true

/-! ## Local rules -/

structure Context where
  db : Rules
  bridges : Bridges
  tag : Name

/-- Persistent state across introductions; array also kept for iteration in order.
A "fact" is a local rule with no premises or parameters. -/
structure Hints where
  index : PersistentHashMap (Name × Head × Bool) (List Rule) := {}
  facts : Array Rule := #[]
  edges : Array Rule := #[]

def Hints.find (hs : Hints) (pred : Name) (head : Head) (fact : Bool) : List Rule :=
  let go h := (hs.index.find? (pred, h, fact)).getD []
  go head ++ (if head == .wild then [] else go .wild)

def Hints.insert (hs : Hints) (r : Rule) : Hints := Id.run do
  let k := r.conclusion
  let fact := r.binders.isEmpty
  if !fact && k.info.isNone then return hs
  let key := (k.pred, k.head, fact)
  let hs := { hs with index := hs.index.insert key (r :: (hs.index.find? key).getD []) }
  if fact then
    return { hs with facts := hs.facts.push r }
  else return hs

/-- Also insert a rule with predicate opened (one layer). -/
def Hints.add (hs : Hints) (db : Rules) (r : Rule) : CoreM Hints := do
  let hs := hs.insert r
  if !r.conclusion.canOpen then return hs
  return hs.insert ⟨← pattern db (← r.conclusion.openType) r.binders, r.proof⟩

/-- Add hints in a batch (initial context, or newly introduced variables).
Propagate facts along edges, traversing edges in order. Re-use work previous
batches did: at a pre-existing edge we process only *new* facts. -/
def Context.extend (ctx : Context) (old : Hints) (hypotheses : Array Expr) : MetaM Hints := do
  let mut hs := old
  for e in hypotheses do
    let ty ← instantiateMVars (← inferType e)
    if ty.hasMVar || !(← isProp ty) then continue
    let r : Rule := ⟨← pattern ctx.db ty, e⟩
    hs ← hs.add ctx.db r
    if r.binders.isEmpty && ctx.bridges.forward.contains r.conclusion.pred then
      hs := { hs with edges := hs.edges.push r }
  -- Only input hypotheses are used as edges (not derived facts).
  let mut derived : Std.HashSet Expr := {}
  for edge in hs.edges, i in [:hs.edges.size] do
    let some rules := ctx.bridges.forward.find? edge.conclusion.pred | continue
    let start := if i < old.edges.size then old.facts.size else 0
    for premise in hs.facts[start:] do
      if let some rs := rules.find? premise.conclusion.pred then
        for n in rs do
          if let some r ← forward? ctx.db n edge premise then
            unless r.binders.isEmpty && derived.contains r.conclusion.type do
              hs ← hs.add ctx.db r
              if r.binders.isEmpty then derived := derived.insert r.conclusion.type
  return hs

/-! ## Search -/

def fromLocal? (candidates : List Rule) (t : Keyed) : MetaM (Option Step) := do
  for r in candidates do
    if let some s ← r.step? t then
      trace[nc] "using {r.proof}"
      return some s
  return none

def globalCandidates (db : Rules) (t : Keyed) : List RuleInfo :=
  let get h :=
    (db.candidates t.pred h).filterMap fun r =>
      if r.constant && !t.constant then none else some (r, h == .wild)
  let rs := get t.head ++ (if t.head == .wild then [] else get .wild)
  let sorted := rs.mergeSort fun (a, x) (b, y) =>
    if a.priority != b.priority then a.priority > b.priority
    else if x != y then y
    else !(b.declName.lt a.declName)
  sorted.map (·.1)

def Context.step? (ctx : Context) (hs : Hints) (t : Keyed) : MetaM (Option Step) := do
  for fact in [true, false] do
    if let some s ← fromLocal? (hs.find t.pred t.head fact) t then return some s
    if t.info.isNone then return none
    for (name, pred) in (ctx.bridges.via.find? t.pred).getD [] do
      let candidates := hs.find pred t.head fact
      if candidates.isEmpty then continue
      let some via ← stepConst? ctx.db name t | continue
      let #[goal] := via.goals | continue
      let p ← pattern ctx.db goal
      unless p.binders.isEmpty && p.conclusion.type != t.type do continue
      unless p.conclusion.pred == pred do continue
      if let some s ← fromLocal? candidates p.conclusion then
        trace[nc] "via {name}"
        return some ⟨s.goals, fun gs => via.build #[s.build gs]⟩

  for r in globalCandidates ctx.db t do
    if let some s ← stepConst? ctx.db r.declName t then
      trace[nc] "rule {r.declName}"
      return some s
  return none

structure SearchState where
  memo : PersistentHashMap Expr (Option Expr) := {}
  goals : Array MVarId := #[]
  progress : Bool := false

abbrev SearchM := StateRefT SearchState MetaM

/-- Return a proof expression, making a new goal for an unsolved subproblem.
Scope the memo table across introductions, since cached proofs and goals
there may use introduced variables. -/
partial def solve (ctx : Context) (hs : Hints) (type : Expr) : SearchM Expr :=
  withIncRecDepth do
    if let some result := (← get).memo.find? type then
      let some e := result | throwError "nc: loop detected at {type}"
      return e
    modify fun s => { s with memo := s.memo.insert type none }
    let pf ← withTraceNode `nc (fun _ => return m!"goal: {type}") do
      let p ← pattern ctx.db type
      if p.binders.isEmpty then
        if let some step ← ctx.step? hs p.conclusion then
          modify fun s => { s with progress := true }
          return step.build (← step.goals.mapM (solve ctx hs))
        if p.conclusion.canOpen then return ← solve ctx hs (← p.conclusion.openType)
      else if p.conclusion.info.isSome then
        modify fun s => { s with progress := true }
        let memo := (← get).memo
        let v ← mkFreshExprSyntheticOpaqueMVar type ctx.tag
        let (xs, g) ← withTransparency .default <| v.mvarId!.introN p.binders.size
        g.withContext do
          let hs' ← ctx.extend hs (xs.map mkFVar)
          g.assign (← solve ctx hs' (← g.getType))
        modify fun s => { s with memo }
        return v
      trace[nc] "leaving goal"
      let v ← mkFreshExprSyntheticOpaqueMVar type ctx.tag
      modify fun s => { s with goals := s.goals.push v.mvarId! }
      return v
    modify fun s => { s with memo := s.memo.insert type (some pf) }
    return pf

open Elab Tactic

def run (includeLocal : Bool) (hints : Array Expr) (g : MVarId) : MetaM (List MVarId) :=
  g.withContext <| withConfig (fun _ => { transparency := .reducible, foApprox := true }) do
    g.checkNotAssigned `nc
    let type ← instantiateMVars (← g.getType)
    if type.hasMVar || !(← isProp type) then
      throwTacticEx `nc g "expected a Prop goal without metavariables"
    let mut hyps := #[]
    if includeLocal then
      for d in ← getLCtx do
        unless d.isImplementationDetail do hyps := hyps.push d.toExpr
    for h in hints do
      let ty ← instantiateMVars (← inferType h)
      if h.hasMVar || ty.hasMVar || !(← isProp ty) then
        throwError "nc: expected hints to be proofs without metavariables: {h}"
      hyps := hyps.push h
    let ctx : Context := ⟨← getRules, bridgeExt.getState (← getEnv), ← g.getTag⟩
    let hs ← ctx.extend {} hyps
    let (pf, s) ← (solve ctx hs type).run {}
    unless s.progress do throwTacticEx `nc g "no progress"
    g.assign pf
    return s.goals.toList

syntax (name := tac) &"nc" (&" only")? (" [" term,* "]")? : tactic

elab_rules : tactic
  | `(tactic| nc $[only%$only]? $[[$hs,*]]?) => withMainContext do
    let mut hints := #[]
    if let some hs := hs then
      for h in hs.getElems do
        -- As for `apply`, so a single identifier needn't supply implicit arguments.
        hints := hints.push (← instantiateMVars (← elabTermForApply h false))
    liftMetaTactic (run only.isNone hints)

end OAI.MathematicalPhysics.NewtonianGravity.NC.Tactic.Auto
