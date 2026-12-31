module

public import OAI.MathematicalPhysics.NewtonianGravity.Four.Basic

/-!
# The `effective` tactic

Backwards proof search for computability, combining registered rules and the
cartesian closed structure to handle arbitrary lambda abstraction.

## Usage

After importing the API with its `[effective]` rules (e.g. `Four.Comp`),
write `by effective` to prove goals of the form `Comp o t` (or `CompOn ..`).
Local hypotheses of the same form are used even through lambda abstraction.
Application, currying, nested functions, `Prop` (positive information),
`ans` (decision), and higher-order arguments all work the same way.

For example, with `o : Oracle`, `f : ℕ → ℕ` and `hf : Comp o f`,
it can prove

    Comp o (fun x y => ∃ z : ℕ, f (x + z) = o y)

It works **syntactically**, looking for `Comp` rules registered
for each operation as it occurs in the goal. More precisely it indexes
syntactically (by head and arity, sometimes also the last
argument's head and arity), then attempts unification. The
tactic does not generally rearrange or simplify expressions
(other than β-reduction and inlining `let` terms). It uses a
generic application rule; thus also tries rules on prefixes
of applications, provided the intermediate types are
representable and the arrows nondependent.

If a rule has side conditions that aren't computability goals,
they'll be left as goals. Always prove them, e.g.

    effective
    intro x
    ...

Both rules and hypotheses proved with oracle `0` also work with
any oracle. Other changes of oracle aren't automated (try
`Comp.mono` manually).

### Registering rules

See docstring below for `@[effective]`. The tactic recurses
on all computability hypotheses (directly of form `Comp ..` or
`CompOn ..`); other proof arguments are side conditions. Typeclass
arguments should be implicit instances as usual.

#### Closed rules

If you have a computable constant `k : α → β → γ`, prefer

    @[effective] theorem foo : Comp o (@k ...) := ...

over pointwise versions. Don't use syntax that elaborates to
a lambda here; write out the unapplied constant or application
(e.g. `HAdd.hAdd` rather than `(· + ·)`). The rule can have
parameters and premises. This rule will allow the tactic to
prove computability of e.g.

    fun n => g (k a (b n))

from computability of `g`, `a`, `b`.

#### Contextual rules

Sometimes there's a side condition or proof argument. Or you
need a rule for a particular composite operation, e.g. a lower
cut (`lower ..`) of an operator when its operands are given
by lower cuts. Then use rules of the form

    @[effective] theorem foo {α : Type} [Rep α] ... :
        Comp o (fun x : α => <pattern>) := ...

where the single variable `x` corresponds to arbitrary input in
an arbitrary represented space. The tactic automatically uncurries
multiple arguments and matches the pattern against the body. It also
tries the rule on closed values by using a dummy input.

As with closed rules, the rule applies also as a prefix. For example,
suppose you register the following to reason about `myOp`:

    {α : Type} [Rep α] {f : α → ℝ}
    (hf : Comp o (fun x => lower (f x))) :
    Comp o (fun x => lower (myOp (f x)))

Then you can prove by `effective`:

    {g : ℕ → ℝ} (hg : Comp o (fun i => lower (g i))) :
    Comp o (fun i q => lower (myOp (g (i+1))) q)

This also uses a hypothesis `hg` as a pattern.

### Common pitfalls

* No automatic eta-expansion to use a pointwise rule, e.g. a contextual
  rule for `myOp (f x)` won't match bare `myOp`; supply explicit lambdas
  if needed. (Local hypotheses themselves *are* eta-reduced to support
  using `Comp o (fun x => g x)` also as `Comp o g`.)
* Definitions are generally **not** unfolded for matching.
  Use `change`, `unfold` or add a `have` of the right shape.
  This also applies to `let`-bound variables in the context. For
  expensive expressions in `let` terms in a goal, you may conversely
  want to `extract_lets` and prove computability of the pieces first.
* Pay attention to the syntactic form of local hypotheses used as patterns.
  For example, a `CompOn` hypothesis matches an application with literal
  projection from a subtype, not a term definitionally equal to such a
  projection: it won't invent a membership proof for you.
  Each bound variable of a local hypothesis should occur as a subpattern,
  so it can be inferred from the match. Variables in local patterns should
  range over nondependent represented types. Hypotheses where
  the head (after lambdas) is not a constant, forall or local constant
  aren't used.
* When a subexpression doesn't depend on any input variables, it is treated
  in isolation (e.g. you may see an impossible side goal for a subexpression
  in dead code).
* Not intended to work in the presence of metavariables, e.g. the
  goal shouldn't contain placeholders even in proof arguments.
* Use `set_option trace.effective true` to investigate failure; also
  `trace.effective.match` to debug matching failures when defining rules.
* The tactic performs depth-first search, not optimization over residual side
  conditions: if you'd like it to try a specific path, add a `have` to guide
  it. It prioritizes local rules, then normal rules, then application, then
  low-priority rules, and finally tries to compute predicates via `ans`.

## Implementation

`search` memoizes backwards search from computation goal to proof term.
It's a heuristic: e.g. it caches failures (including loop hits), doesn't
try to close side goals or backtrack on diamond mismatch, assumes coherent
`Rep` instances, etc.

* `step`: strip nested lambdas by pairing the inputs as necessary.
* `searchBody`: either the value (closed) or the body under a single
  binder (contextual). Try rules, cache the first success. Side goals are
  fresh metavariables. Recursive computability problems are again independent:
  we don't roll back state between candidates or need to pass the binder into
  recursive `search`, which asks for proofs in the same Lean local context
  as the original goal. The proofs can be shared, including side goals.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Four.Effective

public theorem fromConst {o : Oracle} {α : Type} [Rep α] {x : α}
    (h : Comp o (fun _ : Oracle => x)) : Comp o x := h.app Comp.orcl

public meta section

open Lean Meta

/-! ### Rule set -/

/-- Head β/ζ reduction (also on expressions with bound variables). -/
partial def hn (e : Expr) : Expr :=
  let f := e.getAppFn
  match f with
  | .mdata _ f' => hn (mkAppN f' e.getAppArgs)
  | .letE _ _ v b _ => hn (mkAppN (b.instantiate1 v) e.getAppArgs)
  | .lam .. => if e.isApp then hn (e.headBeta) else e
  | _ => e

/-- Get oracle and value of a computability proposition (syntactic, hot path:
avoids spending time reducing non-computability hypotheses). -/
def comp? (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let mut e := hn e
  if e.isAppOf ``CompOn then
    if let some b ← unfoldDefinition? e then e := hn b
  if e.isAppOfArity ``Comp 4 then
    return some (e.appFn!.appArg!, hn e.appArg!)
  return none

abbrev Head := Name × Nat

def rigidHead? (e : Expr) : Option Head :=
  match e.getAppFn with
  | .const n _ => some (n, e.getAppNumArgs)
  | .forallE .. => some (`_forall, 0)
  | _ => none

/-- Outer key; second key looks at last arg to distinguish e.g. different `ans` rules. -/
abbrev Key := Option Head × Option Head

structure Rule where
  decl : Name
  priority : Nat
  ctx : Bool
deriving Inhabited

abbrev Rules := PHashMap Key (List Rule)

def insert (m : Rules) (p : Key × Rule) : Rules :=
  m.insert p.1 (p.2 :: m.findD p.1 [])

initialize ext : SimpleScopedEnvExtension (Key × Rule) Rules ←
  registerSimpleScopedEnvExtension { initial := {}, addEntry := insert }

/--
Register a rule for `effective`.

The conclusion should be `Comp o k` (no lambda), applicable also to
`k a ...` via application; or `Comp o (fun x => pattern)` (one lambda,
generic representable domain), where the pattern has a rigid head,
e.g. `ans (f x = g x)`. Arguments (except instances, proofs) should
be inferable by pattern unification against the conclusion.

Give an optional priority to break ties (below default = try only after
generic application rule fails). Try to avoid overlapping rules with
incompatible side conditions. Avoid cycles (the tactic can hit recursion
limits). No universe parameters.
-/
syntax (name := effectiveAttr) &"effective" (ppSpace prio)? : attr

initialize registerBuiltinAttribute {
  name := `effectiveAttr
  descr := "rule for the effective tactic"
  add := fun decl stx kind => MetaM.run' do
    if isPrivateName decl && kind != .local then
      throwError "for private declarations use 'local effective'"
    let priority ← getAttrParamOptPrio stx[1]
    let ci ← getConstInfo decl
    unless ci.levelParams.isEmpty do throwError "unexpected universe parameters"
    forallTelescope ci.type fun _ type => do
      let some (_, v) ← comp? type | throwError "expected conclusion `Comp ..`"
      let mut k : Key := (rigidHead? v, none)
      if let .lam _ _ b _ := v then
        let b := hn b
        let some h := rigidHead? b | throwError "expected a constant application or forall"
        let sub := b.getAppArgs.back?.bind fun a =>
          if a.hasLooseBVars then rigidHead? (hn a) else none
        k := (some h, sub)
      ext.add (k, ⟨decl, priority, v.isLambda⟩) kind
}

initialize registerTraceClass `effective
initialize registerTraceClass `effective.match

/-! ### Pattern matching -/

/--
Higher-order pattern unification. Recurse syntactically into rigid wrappers
(in particular before any projection reduction). Use Lean unification to
actually match variables; in the basic use case they are applied to distinct
bound variables.
-/
partial def pattern (p v : Expr) : MetaM Bool := do
  if !p.hasExprMVar then return ← isDefEq p v
  let p := hn p
  let v := hn v
  if p.isApp && p.getAppNumArgs == v.getAppNumArgs && p.getAppFn == v.getAppFn then
    return ← (p.getAppArgs.zip v.getAppArgs).allM fun (a, b) => pattern a b
  match p, v with
  | .lam n d b bi, .lam _ d' b' _
  | .forallE n d b bi, .forallE _ d' b' _ =>
    unless ← isDefEq d d' do return false
    withLocalDecl n bi d' fun x => pattern (b.instantiate1 x) (b'.instantiate1 x)
  | _, _ => isDefEq p v

/-- Rule matched value; data arguments filled in, proof parameter types as holes. -/
structure Hit where
  decl : Name
  args : Array (Sum Expr Expr)
  lift : Bool

def zeroOracle : MetaM Expr := mkAppOptM ``Zero.zero #[mkConst ``Oracle, none]

/-- Match oracle exactly, or use an oracle-free rule. Return whether lifting. -/
def lifts? (rule goal : Expr) : MetaM (Option Bool) := do
  if ← isDefEq rule goal then return some false
  if ← isDefEq rule (← zeroOracle) then return some true
  return none

/-- Match a global rule. -/
def match? (decl : Name) (o v : Expr) : MetaM (Option Hit) :=
  withNewMCtxDepth <| withTransparency .instances do
    let some ci := (← getEnv).find? decl | return none
    let (args, bis, type) ← forallMetaTelescope ci.type
    let some (oracle, pat) ← comp? type | return none
    unless ← pattern pat v do
      trace[effective.match] "{decl}: pattern mismatch"
      return none
    let some lift ← lifts? oracle o | return none
    -- Fill in remaining instances
    for (a, bi) in args.zip bis do
      if bi.isInstImplicit && !(← a.mvarId!.isAssigned) then
        let ty ← instantiateMVars (← inferType a)
        if ty.hasMVar then
          trace[effective.match] "{decl}: unresolved instance type {ty}"
          return none
        let some inst ← synthInstance? ty | do
          trace[effective.match] "{decl}: no instance {ty}"
          return none
        unless ← isDefEq a inst do return none
    -- Unresolved metavariables must be independent propositions.
    let mut out := #[]
    for a in args do
      if ← a.mvarId!.isAssigned then
        let e ← instantiateMVars a
        if e.hasMVar then
          trace[effective.match] "{decl}: mvar in {e}"
          return none
        out := out.push (.inl e)
      else
        let ty ← instantiateMVars (← inferType a)
        if ty.hasMVar || !(← isProp ty) then
          trace[effective.match] "{decl}: unresolved data {ty}"
          return none
        out := out.push (.inr ty)
    return some ⟨decl, out, lift⟩

/-! ### Local hypotheses -/

/-- Term under optional variable type `ctx`. -/
def lam (ctx : Option Expr) (b : Expr) : Expr :=
  ctx.elim b fun α => mkLambda `x .default α b

/-- Local rule from `h : Comp o (fun x y ... => ...)`.
Match by instantiating leading lambdas by arbitrary terms. -/
structure Local where
  o : Expr
  hy : Expr
  fn : Expr

partial def body (e : Expr) : Expr :=
  match hn e with
  | .lam _ _ b _ => body b
  | e => e

abbrev Locals := Std.HashMap (Option Head) (List Local)

/-- Discriminate also on fvar heads. -/
def localKey (b : Expr) : Option Head :=
  match b.getAppFn with
  | .fvar id => some (id.name, b.getAppNumArgs)
  | _ => rigidHead? b

/-- Read local rules; store in eta-reduced form
(e.g. `fun x => f x` gives computability of `f`). -/
def collect : MetaM Locals := do
  let mut ls : Locals := {}
  for d in ← getLCtx do
    unless d.isImplementationDetail do
      if let some (o, v) ← comp? (← instantiateMVars d.type) then
        let v := hn v.eta
        if !v.hasMVar && !o.hasMVar then
          let k := localKey (body v)
          if k.isSome then
            ls := ls.insert k (⟨o, d.toExpr, v⟩ :: ls.getD k [])
  return ls

/-- Match a local rule. If successful, return the arguments
(as functions of `ctx` when applicable) and whether to lift. -/
def Local.match? (r : Local) (o : Expr) (ctx : Option Expr)
    (b : Expr) : MetaM (Option (Array Expr × Bool)) :=
  withNewMCtxDepth <| withTransparency .instances do
    let some lift ← lifts? r.o o | return none
    let mut args := #[]
    let mut pat := r.fn
    while pat.isLambda do
      let d := pat.bindingDomain!
      if d.hasLooseBVars then return none
      unless ← isDefEq (← inferType d) (mkSort .one) do return none
      let arg ← mkFreshExprMVar (← ctx.elim (pure d) (fun α => mkArrow α d))
      args := args.push arg
      let x := if ctx.isSome then mkApp arg (mkBVar 0) else arg
      pat := hn (pat.bindingBody!.instantiate1 x)
    unless ← pattern (lam ctx pat) (lam ctx b) do return none
    args ← args.mapM instantiateMVars
    if args.any (·.hasMVar) then return none
    return some (args, lift)

/-! ### Search -/

abbrev Cache := Std.HashMap (Expr × Expr) (Option (Except Exception Expr))
abbrev M := StateRefT Cache MetaM
/-- Given oracle and value, prove computability. -/
abbrev Search := Expr → Expr → M Expr

def liftIf (p o : Expr) (lift : Bool) : MetaM Expr :=
  if !lift then return p
  else mkAppOptM ``Comp.lift #[none, none, o, none, p]

def useHit (go : Search) (o : Expr) (dummy : Bool) (h : Hit) : M Expr := do
  let args ← h.args.mapM fun
    | .inl a => pure a
    | .inr ty => do
      match ← comp? ty with
      | some (oracle, value) => go oracle value
      | none => mkFreshExprMVar ty .syntheticOpaque
  -- check arguments, in particular that the recursive proofs have the
  -- desired types (representations align).
  let p ← mkAppOptM h.decl (args.map some)
  let p ← liftIf p o h.lift
  if dummy then mkAppM ``fromConst #[p] else return p

def useLocal (go : Search) (o : Expr) (ctx : Bool) (hy : Expr)
    (args : Array Expr) (lift : Bool) : M Expr := do
  if ctx && args.isEmpty then throwError "no local arguments"
  let mut p ← liftIf hy o lift
  for i in [:args.size] do
    let q ← go o args[i]!
    let thm := if !ctx then ``Comp.app else if i == 0 then ``Comp.comp else ``Comp.apply
    p ← mkAppM thm #[p, q]
  return p

/-- Check function and argument types would make sense independently. -/
def canSplit (ctx : Option Expr) (f : Expr) : MetaM Bool := withNewMCtxDepth do
  let mut ty ← inferType (lam ctx f)
  if ctx.isSome then
    ty := (← whnf ty).bindingBody!
    if ty.hasLooseBVars then ty ← Core.betaReduce ty
    if ty.hasLooseBVars then return false
  let .forallE _ α b _ ← whnf ty | return false
  if b.hasLooseBVars && (← Core.betaReduce b).hasLooseBVars then return false
  unless ← isDefEq (← inferType α) (mkSort .one) do return false
  return (← synthInstance? (mkApp (mkConst ``Rep) α)).isSome

def splitApp (go : Search) (o : Expr) (ctx : Option Expr) (f a : Expr) : M Expr := do
  let p ← go o (if f.hasLooseBVars then lam ctx f else f)
  let q ← go o (lam ctx a)
  let thm := if ctx.isNone then ``Comp.app
             else if f.hasLooseBVars then ``Comp.apply else ``Comp.comp
  mkAppM thm #[p, q]

def isPredicate (v : Expr) : MetaM Bool := do
  let .forallE _ _ b _ ← whnf (← inferType v) | return false
  if b.hasLooseBVars then return false
  return (← whnf b).isProp

/-- List candidate rules. -/
def candidates (rules : Rules) (closed : Bool) (b : Expr) : List Rule :=
  let hd := rigidHead? b
  let base := if hd.isSome then rules.findD (hd, none) [] else []
  let extra :=
    if let some h := b.getAppArgs.back?.bind fun a => rigidHead? (hn a) then
      rules.findD (hd, some h) []
    else []
  let wildcard := if closed then rules.findD (none, none) [] else []
  ((extra ++ base ++ wildcard).filter (fun r => closed || r.ctx)).mergeSort fun a b =>
    if a.priority == b.priority then !(Name.lt b.decl a.decl)
    else a.priority > b.priority

def attempt (label : Name) (k : M Expr) : M (Except Exception Expr) := do
  trace[effective] "trying {label}"
  try
    return .ok (← k)
  catch e =>
    trace[effective] "failed {label}: {e.toMessageData}"
    return .error e

/-- Try local, normal-priority, application, low-priority, `ans`. -/
def searchBody (ls : Locals) (go : Search) (o : Expr)
    (ctx : Option Expr) (b : Expr) : M Expr := do
  let mut err : Option (Name × Exception) := none
  for l in ls.getD (localKey b) [] do
    if let some (args, lift) ← l.match? o ctx b then
      match ← attempt `localHyp (useLocal go o ctx.isSome l.hy args lift) with
      | .ok p => return p
      | .error e => err := err.or (some (`localHyp, e))

  let rules := candidates (ext.getState (← getEnv)) ctx.isNone b
  for high in [true, false] do
    for r in rules do
      if high == decide (r.priority ≥ 1000) then
        let dummy := r.ctx && ctx.isNone
        let v := lam (if dummy then some (mkConst ``Oracle) else ctx) b
        if let some hit ← match? r.decl o v then
          match ← attempt r.decl (useHit go o dummy hit) with
          | .ok p => return p
          | .error e => err := err.or (some (r.decl, e))

    if high then
      if let .app f a := b then
        if !f.isConstOf ``ans && (← canSplit ctx f) then
          match ← attempt `application (splitApp go o ctx f a) with
          | .ok p => return p
          | .error e => err := err.or (some (`application, e))

  if ctx.isSome && (← isPredicate (lam ctx b)) then
    let k := do
      let h ← go o (lam ctx (mkApp (mkConst ``ans) b))
      mkAppOptM ``Comp.of_ans #[none, none, o, lam ctx b, h]
    if let .ok p ← attempt `viaAns k then return p

  if let some (label, e) := err then
    throwError "  via {label}\n{e.toMessageData}"
  throwError "no rule found for computability (oracle {o}) of\n{lam ctx b}"

def step (ls : Locals) (go : Search) (o v : Expr) : M Expr := do
  if v == o then
    return mkApp (mkConst ``Comp.orcl) o
  if let .lam _ α b _ := v then
    let b := hn b
    if b.isBVar then
      mkAppOptM ``Comp.id #[α, none, o]
    else if !b.hasLooseBVars then
      mkAppOptM ``Comp.const #[α, none, none, none, o, none, ← go o b]
    else if let .lam _ β _ _ := b then
      -- curry
      if β.hasLooseBVars then throwError "dependent lambda"
      let pair ← mkAppM' (mkConst ``Prod [.zero, .zero]) #[α, β]
      let fst := mkApp3 (mkConst ``Prod.fst [.zero, .zero]) α β (mkBVar 0)
      let snd := mkApp3 (mkConst ``Prod.snd [.zero, .zero]) α β (mkBVar 0)
      let h ← go o (lam (some pair) (mkApp (b.instantiate1 fst) snd))
      mkAppOptM ``Comp.curry #[none, none, none, none, none, none, o, v, h]
    else
      searchBody ls go o (some α) b
  else
    searchBody ls go o none v

partial def search (ls : Locals) (o v : Expr) : M Expr := withIncRecDepth do
  let v := hn v
  let key := (o, v)
  if let some cached := (← get)[key]? then
    match cached with
    | none => throwError "loop"
    | some (.error e) => throw e
    | some (.ok p) => return p
  modify (·.insert key none)
  try
    let p ← withTraceNode `effective (fun _ => return m!"goal: {v}") <|
      step ls (search ls) o v
    modify (·.insert key (some (.ok p)))
    return p
  catch e =>
    modify (·.insert key (some (.error e)))
    throw e

/--
Prove `Comp o v` by lambda calculus and registered rules. Leaves non-computability
side conditions as goals. See `Tactic.lean`. Use `set_option trace.effective true`
for proof-search diagnostics.
-/
elab &"effective" : tactic =>
  Elab.Tactic.liftMetaTactic fun g => g.withContext do
    let t ← instantiateMVars (← g.getType)
    if t.hasMVar then throwError "effective requires goal free of metavariables"
    let some (o, v) ← comp? t | throwError "expected computability goal"
    let p ← (search (← collect) (← Core.betaReduce o) (← Core.betaReduce v)).run' {}
    unless ← isDefEq (← inferType p) t do
      throwError "type mismatch after effective"
    g.assign p
    return (← getMVars p).toList

end
end OAI.MathematicalPhysics.NewtonianGravity.Four.Effective
