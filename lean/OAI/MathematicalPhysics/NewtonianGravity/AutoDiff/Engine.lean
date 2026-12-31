module

public meta import Lean.Elab.Tactic.ElabTerm
public meta import Lean.Meta.Tactic.Simp.Types
public meta import Lean.Meta.Tactic.Replace

/-!
# Fast autodiff by theorem application

Implementation of `cd` (prove a local regularity property) and `fd`
(rewrite directional derivatives). No mathlib dependency: the engine
is generic over the properties and their rules, registered downstream.
See `OAI.MathematicalPhysics.NewtonianGravity.AutoDiff`.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.AutoDiff.Engine
open Lean Meta

public meta section

initialize registerTraceClass `AutoDiff

/-! ### Normalization and indexing -/

/-
Small definitional normalizer. Used for indexing, matching, cache sharing,
and for readable outputs. Only reduces saturated occurrences of a few
common combinators, beta, let, and product eta/projections. No zeta-delta:
don't unfold local lets in the user's context.

Purely syntactic (under binders too); the memo table can be shared across all
these use sites. Does not look at mvar assignments.
-/

abbrev NCache := Std.HashMap ExprStructEq Expr
abbrev NM := StateRefT NCache MetaM

def combArity? (n : Name) : Option Nat :=
  if n == ``Function.comp then some 6
  else if n == ``Function.uncurry then some 5
  else if n == ``Function.curry then some 6
  else if n == ``id then some 2
  else none

def prodReduce? (f : Expr) (xs : Array Expr) : Option Expr := do
  if f.isConstOf ``Prod.fst || f.isConstOf ``Prod.snd then
    let p ← xs[2]?
    guard (p.isAppOfArity ``Prod.mk 4)
    let a := if f.isConstOf ``Prod.fst then p.appFn!.appArg! else p.appArg!
    return mkAppRange a 3 xs.size xs
  else if f.isConstOf ``Prod.mk && xs.size == 4 then
    let a := xs[2]!
    let b := xs[3]!
    guard (a.isAppOfArity ``Prod.fst 3 && b.isAppOfArity ``Prod.snd 3 &&
      a.appArg! == b.appArg!)
    return a.appArg!
  else none

partial def norm (e : Expr) : NM Expr := do
  if let some r := (← get)[(⟨e⟩ : ExprStructEq)]? then return r
  checkSystem "AutoDiff"
  let r ← withIncRecDepth <| visit e
  modify (·.insert ⟨e⟩ r)
  return r
where
  visit (e : Expr) : NM Expr :=
    match e with
    | .app .. => e.withApp fun f xs => do
      let f ← norm f
      let xs ← xs.mapM norm
      if f.isLambda then return ← norm (f.beta xs)
      if let .const n us := f then
        if let some r := prodReduce? f xs then
          return ← norm r
        if let some a := combArity? n then
          if a ≤ xs.size then
            let c ← getConstInfo n
            return ← norm ((← instantiateValueLevelParams c us).beta xs)
      let r := mkAppN f xs
      if f.isApp then norm r else return r
    | .lam _ d b _ => return e.updateLambdaE! (← norm d) (← norm b)
    | .forallE _ d b _ => return e.updateForallE! (← norm d) (← norm b)
    | .letE _ _ v b _ => do norm (b.instantiate1 (← norm v))
    | .mdata _ b => norm b
    | .proj _ _ s => return e.updateProj! (← norm s)
    | _ => pure e

/-- Index a function by head symbol and number of arguments after
applying it. Refine `DFunLike.coe` by type head when available. -/
inductive Key where
  | fn (name : Name) (args : Nat) (coe : Name)
  | bvar (index args : Nat)
  | lam
  | other
  deriving BEq, Hashable

def key (body : Expr) : MetaM Key := do
  let n := body.getAppNumArgs
  match body.getAppFn with
  | .const name _ =>
    let coe ← do
      if name != `DFunLike.coe || n == 0 then pure .anonymous
      else
        let ty := body.getAppArgs[0]!
        if ty.hasLooseBVars then pure .anonymous
        else pure <| ((← withReducible (whnf ty)).getAppFn.constName?).getD .anonymous
    return .fn name n coe
  | .fvar id => return .fn id.name n .anonymous
  | .bvar i => return .bvar i n
  | .lam .. => return .lam
  | _ => return .other

/-! ### Rule registry -/

/-- `P ...` by syntax (no unfolding). The input (cache key) is the whole
application except the final argument when `out = true`; in that case it
is an *output*, to be synthesized. -/
structure Property where
  name   : Name
  offset : Nat   -- function argument position, 1-based from end of *input*
  arity  : Nat   -- apply to this many arguments to get indexing head
  out    : Bool
  deriving Inhabited

def Property.input (p : Property) (e : Expr) : MetaM Expr := do
  if p.out then
    let .app e _ := e | throwError "expected output argument in {e}"
    return e
  else return e

def Property.focus {α : Type} {m : Type → Type} [Monad m] [MonadError m] (p : Property)
    (input : Expr) (f : Expr → (Expr → Expr) → m α) : m α :=
  input.withApp fun head args => do
    if args.size < p.offset || p.offset == 0 then
      throwError "missing function argument in {input}"
    let i := args.size - p.offset
    f args[i]! (fun x => mkAppN head (args.set! i x))

def Property.body (p : Property) (input : Expr) : NM Expr :=
  p.focus input fun x _ =>
    norm (mkAppN x (((List.range p.arity).reverse.map Expr.bvar).toArray))

inductive Bucket where
  | normal (key : Key)
  | const
  | app
  | fallback
  | lift (property : Name)
  deriving BEq, Hashable

def constMask (body : Expr) : Array Bool :=
  body.getAppArgs.map (fun a => !a.hasLooseBVars)

def maskOk (pat tgt : Array Bool) : Bool := Id.run do
  for p in pat, t in tgt do
    if p && !t then return false
  return true

structure Rule where
  name : Name
  priority : Nat
  hint : Option Nat -- binder to preinstantiate: `app` or `lift` (optional)
  source : Option Nat -- binder for the primitive hypothesis (`lift`)
  recurse : Bool := true
  mask : Array Bool := #[]
  proofs : Array Bool -- which binders are proofs

structure Rules where
  props : Std.HashMap Name Property := {}
  rules : Std.HashMap (Name × Bucket) (List Rule) := {}
  deriving Inhabited

inductive Entry where
  | prop (p : Property)
  | rule (prop : Name) (bucket : Bucket) (r : Rule)
  deriving Inhabited

def Rules.property? (rs : Rules) (e : Expr) : Option Property := do
  rs.props[(← e.getAppFn.constName?)]?

def Rules.property (rs : Rules) (e : Expr) : MetaM Property :=
  if let some p := rs.property? e then return p
  else throwError "not a registered differentiation property: {e}"

initialize registry : SimpleScopedEnvExtension Entry Rules ←
  registerSimpleScopedEnvExtension {
    initial := {}
    addEntry := fun rs e => match e with
      | .prop p => { rs with props := rs.props.insert p.name p }
      | .rule p b r =>
        let xs := rs.rules.getD (p, b) []
        let xs := (r :: xs).mergeSort (fun r s => r.priority ≥ s.priority)
        { rs with rules := rs.rules.insert (p, b) xs }
    exportEntry? := fun _ e =>
      let n := match e with
        | .prop p => p.name
        | .rule _ _ r => r.name
      if isPrivateName n then ⟨none, none, some e⟩ else .uniform (some e)
  }

syntax (name := ad_prop) &"ad_prop" num num (&"out")? : attr

initialize registerBuiltinAttribute {
  name := `ad_prop
  descr := "differentiation property"
  add := fun n stx kind => do
    let `(attr| ad_prop $i $a $[out%$o]?) := stx | throwError "invalid syntax"
    registry.add (.prop ⟨n, i.getNat, a.getNat, o.isSome⟩) kind
}

syntax adConst := &"const"
syntax adFallback := &"fallback"
syntax adLeaf := &"leaf"
syntax adApp := &"app" ident
syntax adLift := &"lift" ident (ident)?
syntax adKind := adConst <|> adFallback <|> adLeaf <|> adApp <|> adLift

syntax (name := ad_rule) &"ad_rule" (adKind)? (num)? : attr

def mkEntry (name : Name) (kind : Option (TSyntax ``adKind)) (priority : Nat) :
    MetaM Entry := do
  let rs := registry.getState (← getEnv)
  forallTelescope (← getConstInfo name).type fun xs conclusion => do
    let p ← rs.property conclusion
    let pos : Ident → MetaM Nat := fun (id : Ident) => do
      let some i ← xs.findIdxM? fun (x : Expr) => do
        return (← x.fvarId!.getDecl).userName.eraseMacroScopes == id.getId.eraseMacroScopes
      | throwError "unknown binder {id}"
      return i
    let proofs ← xs.mapM (fun x => do isProp (← inferType x))
    let r : Rule := { name, priority, proofs, hint := none, source := none }
    let emit := Entry.rule p.name
    let some kind := kind | do
      let body ← (p.body (← p.input conclusion)).run' {}
      if body.getAppFn.isFVar then
        throwError "head of rule is a pattern variable; expected rigid symbol"
      return emit (.normal (← key body)) { r with mask := constMask body }
    match kind with
    | `(adKind| const) => return emit .const r
    | `(adKind| fallback) => return emit .fallback r
    | `(adKind| leaf) => return emit .fallback { r with recurse := false }
    | `(adKind| app $id) =>
      return emit .app { r with hint := some (← pos id) }
    | `(adKind| lift $id $[$h]?) =>
      let i ← pos id
      let src ← rs.property (← inferType xs[i]!)
      return emit (.lift src.name) { r with hint := ← h.mapM pos, source := some i }
    | _ => throwError "unsupported rule syntax"

initialize registerBuiltinAttribute {
  name := `ad_rule
  descr := "differentiation rule"
  add := fun n stx kind => do
    let `(attr| ad_rule $[$k]? $[$prio]?) := stx | throwError "invalid syntax"
    let e ← withExporting (isExporting := kind != .local && !isPrivateName n) <|
      (mkEntry n k ((prio.map (·.getNat)).getD 1000)).run'
    registry.add e kind
}

/-! ### Primitives (explicit user hypotheses as composition rules) -/

/--
When treating `h : P (fun z : E × F => f z.1 z.2)` as a primitive, the
lift rule presents an inner function `?g : X → E × F`. We want to infer
it by matching `fun x => f (?g x).1 (?g x).2` against the goal.

Eta-expand `?g x` as `(?g₁ x, ?g₂ x)`, turning this into pattern matching.
Use just the necessary expansions (to avoid expanding a whole type).
-/
inductive Plan where
  | atom
  | pair (l r : Plan)
  deriving Inhabited

def Plan.insert (p : Plan) (path : List Bool) : Plan :=
  match path with
  | [] => p
  | b :: path =>
    let (l, r) := match p with
      | .atom => (Plan.atom, Plan.atom)
      | .pair l r => (l, r)
    if b then .pair l (r.insert path) else .pair (l.insert path) r

def mkPlan (body : Expr) : MetaM Plan := do
  -- use a fresh marker for the last argument to the primitive
  let marker := mkFVar (← mkFreshFVarId)
  Prod.snd <$> StateRefT'.run (ω := IO.RealWorld) (
    (body.instantiate1 marker).forEach' fun e => do
      if !e.hasFVar then return false
      if let some p := path? marker e [] then modify (Plan.insert · p)
      return true
  ) (.atom : Plan)
where
  path? (marker : Expr) (e : Expr) (acc : List Bool) : Option (List Bool) :=
    if e == marker then some acc
    else match e with
    | .app f a =>
      if f.isAppOfArity ``Prod.fst 2 then path? marker a (false :: acc)
      else if f.isAppOfArity ``Prod.snd 2 then path? marker a (true :: acc)
      else none
    | _ => none

structure Telescope where
  domains : Array Expr
  result  : Expr

def telescope? (type : Expr) (n : Nat) : MetaM (Option Telescope) := do
  let mut ds := #[]
  let mut t := type
  for _ in [:n] do
    if !t.isForall then t ← whnf t
    unless t.isForall do return none
    ds := ds.push t.bindingDomain!
    t := t.bindingBody!.headBeta
    if t.hasLooseBVars then return none
  return some ⟨ds, t⟩

def lambda (domains : Array Expr) (body : Expr) : Expr :=
  domains.foldr (mkLambda `x .default) body

def Plan.pattern? (domains : Array Expr) (p : Plan) (type : Expr) :
    OptionT MetaM Expr :=
  match p with
  | .atom => do
    let g ← mkFreshExprMVar (← mkArrowN domains type)
    return mkAppN g (((List.range domains.size).reverse.map Expr.bvar).toArray)
  | .pair l r => do
    let t ← whnf type
    guard <| t.isAppOfArity ``Prod 2
    let a := t.appFn!.appArg!
    let b := t.appArg!
    return mkApp4 (mkConst ``Prod.mk t.getAppFn.constLevels!) a b
      (← l.pattern? domains a) (← r.pattern? domains b)

structure Primitive where
  proof : Expr
  prop : Property
  plan : Plan
  usesArg : Bool
  proofs : Array Bool

abbrev Primitives := Std.HashMap Key (Array Primitive)

def mkPrimitives (rs : Rules) (hs : Array Expr) : NM Primitives := do
  let mut map := {}
  for h in hs do
    let (k, s) ← forallTelescope (← instantiateMVars (← inferType h)) fun xs c => do
      let p ← rs.property c
      let body ← p.body (← p.input c)
      let proofs ← xs.mapM (fun x => do isProp (← inferType x))
      return (← key body,
        (⟨h, p, ← mkPlan body, body.hasLooseBVar 0 && body != .bvar 0, proofs⟩ : Primitive))
    map := map.insert k ((map.getD k #[]).push s)
  return map

/-! ### Matching and application -/

structure Ctx where
  rules : Rules
  hs : Primitives

structure Answer where
  proof : Expr
  output? : Option Expr
  deriving Inhabited

structure State where
  cache : PersistentHashMap Expr (Option Answer) := {}
  side : PersistentHashMap Expr Expr := {}
  goals : Array MVarId := #[]

abbrev M := ReaderT Ctx (StateRefT State NM)

/-- Open theorem or primitive with metavariables. -/
structure App where
  fn : Expr
  xs : Array Expr
  bis : Array BinderInfo
  proofs : Array Bool
  result : Expr

def openApp (fn : Expr) (proofs : Array Bool) : MetaM App := do
  let (xs, bis, result) ← forallMetaTelescope (← instantiateMVars (← inferType fn))
  unless xs.size == proofs.size do
    throwError "unexpected arity change at {fn}"
  return { fn, xs, bis, proofs, result }

/-- After matching, fill in remaining instances. -/
def App.synth (a : App) : MetaM Bool := do
  for x in a.xs, bi in a.bis do
    if !bi.isInstImplicit then continue
    if (← instantiateMVars x).hasExprMVar then
      let ty ← instantiateMVars (← inferType x)
      let .some i ← trySynthInstance ty
        | trace[AutoDiff] "failed to synthesize {ty}"; return false
      unless ← withReducibleAndInstances (isDefEq x i) do return false
  return true

structure Input where
  p       : Property
  matchOn : Expr -- input with function argument applied and normalized
  tel     : Telescope
  body    : Expr

def mkInput (p : Property) (input : Expr) : NM Input :=
  p.focus input fun x put => do
    let some tel ← telescope? (← inferType x) p.arity
      | throwError "expected non-dependent function as focus in {input}"
    let body ← p.body input
    return ⟨p, put (lambda tel.domains body), tel, body⟩

structure Candidate where
  rule : Rule
  primitive : Option Primitive := none
  appHint   : Option Expr := none

def candidates (i : Input) : M (Array Candidate) := do
  let c ← read
  let getRules := fun b => c.rules.rules.getD (i.p.name, b) []
  let mut cs := #[]
  if !i.body.hasLooseBVars then
    for rule in getRules .const do cs := cs.push { rule }
  let k ← key i.body
  for s in c.hs.getD k #[] do
    for rule in getRules (.lift s.prop.name) do
      if rule.hint.isSome && !s.usesArg then continue
      cs := cs.push { rule, primitive := some s }
  let mask := constMask i.body
  for rule in getRules (.normal k) do
    if maskOk rule.mask mask then cs := cs.push { rule }
  if let .app f a := i.body then
    if f.hasLooseBVars && !a.hasLooseBVars then
      for rule in getRules .app do
        cs := cs.push { rule, appHint := some (lambda i.tel.domains f) }
  for rule in getRules .fallback do cs := cs.push { rule }
  return cs

structure Step where
  rule : Rule
  app  : App
  src  : Option App

def unpack (x : Expr) (plan : Plan) (arity : Nat) : OptionT MetaM Unit := do
  if let .atom := plan then return
  let t ← OptionT.mk (telescope? (← instantiateMVars (← inferType x)) arity)
  let g := lambda t.domains (← plan.pattern? t.domains t.result)
  guard (← isDefEq x g)

def Candidate.tryMatch (i : Input) (c : Candidate) : OptionT NM Step := do
  let rule := c.rule
  trace[AutoDiff] "trying {rule.name}"
  let app ← openApp (← mkConstWithFreshMVarLevels rule.name) rule.proofs
  let mut src := none
  if let some s := c.primitive then
    let a ← openApp s.proof s.proofs
    guard (← isDefEq (← inferType app.xs[rule.source.get!]!) a.result)
    if let some h := rule.hint then
      let some _ ← (unpack app.xs[h]! s.plan i.p.arity).run | failure
    src := some a
  if let some hint := c.appHint then
    guard (← isDefEq app.xs[rule.hint.get!]! hint)
  let mut pat ← i.p.input app.result
  -- In the lift case beta-reduce explicitly: we want to match
  -- the composition of the primitive with the packed argument.
  if c.primitive.isSome then
    pat := (← mkInput i.p (← instantiateMVars pat)).matchOn
  guard (← isDefEq pat i.matchOn)
  guard (← app.synth)
  if let some a := src then
    guard (← a.synth)
    -- Require the inner argument of a composition rule to be fully inferred.
    if let some h := rule.hint then
      guard !(← instantiateMVars app.xs[h]!).hasExprMVar
  return { rule, app, src }

def firstStep? (i : Input) : M (Option Step) := do
  for c in ← candidates i do
    let saved ← Meta.saveState
    if let some step ← (c.tryMatch i).run then return some step
    saved.restore
  return none

/-! ### Engine

First rule whose conclusion matches wins, even if premises are unsolved.
There is no backtracking once we recurse. A property premise (optionally
under foralls) uses this same engine; we generate side goals for the rest.
-/

def tryEq? (type : Expr) : MetaM (Option Expr) := do
  let some (_, l, r) := type.eq? | return none
  unless ← isDefEq l r do return none
  return some (← mkEqRefl l)

def tryBelowBase? (l r : Expr) : MetaM (Option Expr) := do
  if ← isDefEq l r then
    return some (mkApp (mkConst `OAI.MathematicalPhysics.NewtonianGravity.AutoDiff.Below.same) l)
  if l.hasMVar || r.hasMVar then return none
  if ← isDefEq r (mkConst `OAI.MathematicalPhysics.NewtonianGravity.AutoDiff.Below.top) then
    return some (mkApp (mkConst `OAI.MathematicalPhysics.NewtonianGravity.AutoDiff.Below.top_right) l)
  if l.hasFVar || r.hasFVar then return none
  let t := mkApp2 (mkConst `OAI.MathematicalPhysics.NewtonianGravity.AutoDiff.Below.test) l r
  if ← withTransparency .all (isDefEq t (mkConst ``true)) then
    return some (mkApp3 (mkConst `OAI.MathematicalPhysics.NewtonianGravity.AutoDiff.Below.byTest) l r
      (← mkEqRefl (mkConst ``true)))
  return none

/-- Simple solver for order comparisons. -/
def tryBelow? (l r : Expr) : MetaM (Option Expr) := do
  if let some h ← tryBelowBase? l r then return some h
  if l.hasMVar || r.hasMVar then return none
  let some (a,b) ← asSum? r | return none
  if let some (x,y) ← asSum? l then
    if let some h ← tryBelowBase? x a then
      if let some h' ← tryBelowBase? y b then
        return some (mkApp6 (mkConst `OAI.MathematicalPhysics.NewtonianGravity.AutoDiff.Below.add) x y
          a b h h')
  if let some h ← tryBelowBase? l a then
    return some (mkApp4 (mkConst `OAI.MathematicalPhysics.NewtonianGravity.AutoDiff.Below.left) l a b h)
  if let some h ← tryBelowBase? l b then
    return some (mkApp4 (mkConst `OAI.MathematicalPhysics.NewtonianGravity.AutoDiff.Below.right) l a b h)
  return none
where
  asSum? (e : Expr) : MetaM (Option (Expr × Expr)) := do
    unless e.isAppOf ``HAdd.hAdd do return none
    let .app (.app f a) b := e | return none
    unless ← isDefEq f (mkConst `OAI.MathematicalPhysics.NewtonianGravity.AutoDiff.Below.plus)
      do return none
    return some (a,b)

def sideGoalCore (type : Expr) : M Expr := do
  if let some proof ← tryEq? type then return proof
  let mut goal := type
  if type.isAppOfArity `OAI.MathematicalPhysics.NewtonianGravity.AutoDiff.Below 2 then
    if let some proof ← tryBelow? type.appFn!.appArg! type.appArg! then return proof
    goal ← unfoldDefinition type
  if goal.hasExprMVar then
    throwError "autodiff: metavariables in side goal:{indentExpr goal}"
  let m ← mkFreshExprSyntheticOpaqueMVar goal
  modify fun s => { s with goals := s.goals.push m.mvarId! }
  return m

def sideGoal (type : Expr) : M Expr := do
  if let some proof := (← get).side.find? type then return proof
  let proof ← sideGoalCore type
  modify fun s => { s with side := s.side.insert type proof }
  return proof

-- After unification the term has the expected type. Also check for cycles.
def assign (m : MVarId) (v : Expr) : MetaM Unit := do
  if (← m.isAssignedOrDelayedAssigned) || !(← m.checkedAssign (← instantiateMVars v)) then
    throwError "autodiff: assignment failed for {m}"

def App.solveProofs (a : App) (prove : Expr → M Expr)
    (skip : Option Nat := none) : M Unit := do
  for x in a.xs, yes in a.proofs, i in [:a.xs.size] do
    if yes && some i != skip then
      let m := x.mvarId!
      unless ← m.isAssignedOrDelayedAssigned do
        let goal ← norm (← instantiateMVars (← m.getType))
        assign m (← prove goal)

def withoutCacheEffect (k : M Expr) : M Expr := do
  let s ← get
  let v ← k
  set { s with goals := (← get).goals }
  return v

partial def synth (p : Property) (input : Expr) : M Answer := do
  checkSystem "AutoDiff"
  if input.hasExprMVar then
    throwError "autodiff: expression metavariables in input:{indentExpr input}"
  match (← get).cache.find? input with
  | some (some a) => return a
  | some none => throwError "autodiff cycle at{indentExpr input}"
  | none =>
    modify fun s => { s with cache := s.cache.insert input none }
    let a ← withTraceNode `AutoDiff (fun _ => return m!"synth: {input}") do
      withIncRecDepth (run p input)
    modify fun s => { s with cache := s.cache.insert input (some a) }
    return a
where
  run (p : Property) (input : Expr) : M Answer := do
    let some ⟨rule, app, src⟩ ← firstStep? (← mkInput p input)
      | if p.out then
          throwError "autodiff: no rule matched{indentExpr input}"
        else
          trace[AutoDiff] "no match"
          return ⟨← sideGoal input, none⟩
    trace[AutoDiff] "using {rule.name}"
    app.solveProofs (if rule.recurse then premise else sideGoal) rule.source
    if let some a := src then
      a.solveProofs sideGoal
      assign app.xs[rule.source.get!]!.mvarId! (mkAppN a.fn a.xs)
    let mut output := none
    if p.out then
      let w ← norm (← instantiateMVars app.result.appArg!)
      if w.hasExprMVar then
        throwError "autodiff: incomplete output{indentExpr w}"
      output := some w
    return ⟨mkAppN app.fn app.xs, output⟩

  premise (type : Expr) : M Expr := do
    let some p := (← read).rules.property? type.getForallBody
      | sideGoal type
    if type.isForall then
      return ← withoutCacheEffect <| forallTelescope type fun xs t => do
        mkLambdaFVars xs (← sub p t)
    sub p type

  sub (p : Property) (type : Expr) : M Expr := do
    let a ← synth p (← p.input type)
    if let some w := a.output? then
      unless ← isDefEqD type.appArg! w do
        throwError "autodiff: failed to assign output {w} in {type}"
    return a.proof

/-! ### Tactic interface -/

def start (target : Expr) : M Expr := do
  let e ← norm target
  let p ← (← read).rules.property e
  let input ← p.input e
  let a ← synth p input
  if let some w := a.output? then
    let r := e.appArg!
    unless ← isDefEq w r do
      -- final output is already specified; transport by equality
      let h ← sideGoal (← mkEq w r)
      return ← mkEqMP (← mkCongrArg input h) (← instantiateMVars a.proof)
  return a.proof

def derivative (e : Expr) : Bool :=
  e.isAppOfArity `deriv 8 ||
  (e.isAppOfArity `DFunLike.coe 6 && e.appFn!.appArg!.isAppOfArity `fderiv 12)

/--
Apply congruence, checking the nondependency condition (after beta reduction).
-/
def combine (f x : Expr) (s t : Simp.Result) : MetaM Simp.Result := do
  let e := mkApp s.expr t.expr
  if s.proof?.isNone && t.proof?.isNone then return { expr := e }
  let .forallE _ α β _ ← whnfD (← inferType f) | throwError "not a function: {f}"
  let β := β.headBeta
  let some hx := t.proof? | do
    let us := [← getLevel α, ← getLevel (β.instantiate1 x)]
    let B := mkLambda `x .default α β
    let pf := mkApp6 (mkConst ``congrFun us) α B f s.expr s.proof?.get! x
    return { expr := e, proof? := some pf }
  if β.hasLooseBVars then
    throwError "fd: won't rewrite argument in dependent application {(mkApp f x)}"
  let us := [← getLevel α, ← getLevel β]
  let pf := match s.proof? with
  | none => mkApp6 (mkConst ``congrArg us) α β x t.expr f hx
  | some hf => mkApp8 (mkConst ``congr us) α β f s.expr x t.expr hf hx
  return { expr := e, proof? := some pf }

/-- Rewrite all outermost occurrences; app traversal only (no binders). -/
partial def fdVisit (e : Expr) :
    StateRefT (Std.HashMap Expr Simp.Result) M Simp.Result := do
  let .app f x := e | return { expr := e }
  if let some r := (← get)[e]? then return r
  checkSystem "AutoDiff"
  let r ← withIncRecDepth do
    if derivative e then
      let n := `OAI.MathematicalPhysics.NewtonianGravity.AutoDiff.OutEq
      let α ← inferType e
      let input := mkApp2 (mkConst n [← getLevel α]) α e
      let p ← (← readThe Ctx).rules.property input
      let a ← synth p input
      return { expr := a.output?.get!, proof? := some a.proof : Simp.Result }
    else
      combine f x (← fdVisit f) (← fdVisit x)
  modify (·.insert e r)
  return r

inductive Focus where
  | all | lhs | rhs
  deriving BEq

def fdStart (goal : MVarId) (focus : Focus) (hyp : Option FVarId) :
    M (Option MVarId) := do
  let t ← if let some h := hyp then h.getType else goal.getType
  let t ← norm (← instantiateMVars t)
  let visit := fun e => (fdVisit e).run' {}
  let s ←
    if focus == .all then visit t
    else do
      let .app (.app f x) y := t | throwError "expected binary relation"
      if focus == .lhs then
        let r ← combine f x { expr := f } (← visit x)
        combine t.appFn! y r { expr := y }
      else
        combine t.appFn! y { expr := t.appFn! } (← visit y)
  let some pf := s.proof? | throwError "no directional derivative found"
  let pf ← instantiateMVars pf
  if let some h := hyp then
    return some (← goal.replaceLocalDecl h s.expr pf).mvarId
  else
    let g ← goal.replaceTargetEq s.expr pf
    if let some proof ← tryEq? s.expr then
      assign g proof
      return none
    return some g

open Elab Tactic

def runEngine (tms : Array Term) (k : MVarId → M (Option MVarId)) : TacticM Unit :=
  withMainContext do
    let hs ← tms.mapM fun tm => do
      let h ← instantiateMVars (← elabTerm tm none)
      if h.hasExprMVar then
        throwErrorAt tm "expected a term without holes; got{indentExpr h}"
      pure h
    let goal ← getMainGoal
    let run : NM _ := do
      let rules := registry.getState (← getEnv)
      let ps ← mkPrimitives rules hs
      (k goal { rules, hs := ps }).run {}
    let (g, s) ← withReducible (run.run' {})
    replaceMainGoal (g.toList ++ s.goals.toList)

syntax &"cd" (colGt " [" term,* "]")? : tactic

elab_rules : tactic
| `(tactic| cd $[[$hs,*]]?) => do
  runEngine ((hs.map (·.getElems)).getD #[]) fun g => do
    assign g (← start (← instantiateMVars (← g.getType)))
    return none

syntax &"fd" (colGt &" lhs")? (colGt &" rhs")?
  (colGt " [" term,* "]")? (" at " ident)? : tactic

elab_rules : tactic
| `(tactic| fd $[lhs%$l]? $[rhs%$r]? $[[$hs,*]]? $[at $h]?) => do
  if l.isSome && r.isSome then throwError "choose at most one side"
  let focus := if l.isSome then Focus.lhs else if r.isSome then .rhs else .all
  let hyp ← h.mapM (fun h => getFVarId h)
  runEngine ((hs.map (·.getElems)).getD #[]) fun g => fdStart g focus hyp

end

end OAI.MathematicalPhysics.NewtonianGravity.AutoDiff.Engine
