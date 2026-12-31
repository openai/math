module
public meta import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Est.CalcEstAttr
public meta import Lean.Meta.Tactic.Apply
public meta import Lean.Meta.Tactic.Intro
public meta import Lean.Elab.Tactic.ElabTerm
public import OAI.MathematicalPhysics.VacuumCollapse.Attributes

/-! # Estimate synthesis tactic

Syntax-directed recursion over estimates.

Each step of `solve` chooses a rule and commits. It solves estimate premises
recursively, *then* concludes by assigning the rule application (if we
obtained exactly the desired estimate) or inserting a weakening step. Thus
both synthesizing and checking estimates: derivative sizes etc. output bottom
up; inputs like derivative costs propagate top down. Premises not synthesized,
including the side conditions of weakening, are left over for the user
(or `est_side` etc.). -/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Est

set_option autoImplicit false

meta section

open Lean Meta

initialize registerTraceClass `OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Est

initialize unfolds : SimpleScopedEnvExtension Name NameSet ←
  registerSimpleScopedEnvExtension { initial := {}, addEntry := fun s n => s.insert n }

scoped syntax (name := est_unfold) &"est_unfold" (ppSpace (prio <|> ident))? : attr
attribute [macro est_unfold] Attributes.qualified

initialize registerBuiltinAttribute {
  name := ``est_unfold
  descr := "head-unfold predicate in local hypotheses for est"
  add := fun n _ k => unfolds.add n k
}

/-- Reduce outer head of local rule conclusion. Works on loose expressions. -/
partial def unfoldConclusion (e : Expr) : MetaM Expr := do
  let head := e.getForallBody.consumeMData.getAppFn
  let .const name lvls := head | return e
  let env ← getEnv
  if !(unfolds.getState env).contains name then return e
  let info ← getConstInfo name
  let some val := info.value? | return e
  let body := val.instantiateLevelParams info.levelParams lvls
  withIncRecDepth <| unfoldConclusion (go body e)
where
  go body : Expr → Expr
    | .forallE n d b i => .forallE n d (go body b) i
    | t => (mkAppN body t.consumeMData.getAppArgs).headBeta

def Index.rulesFor {α : Type} (i : Index α) (k : Key) : List (Rule α) :=
  i.findD k [] ++ (if k.hd.isAnonymous then [] else i.findD { k with hd := .anonymous } [])

structure Ctx where
  db : State
  localRules : Index Expr := {}
  lcSize : Nat := 0
  stack : List (Name × Expr) := []

/-- Index universally quantified assumptions as local rules. Local context
only grows down a branch (via intro); incremental, so will not re-index an
existing rule if its type changed because of metavariable assignments. -/
def Ctx.extend (ctx : Ctx) : MetaM Ctx := do
  let lc ← getLCtx
  let n := lc.numIndices
  if n == ctx.lcSize then return ctx
  let rules ← lc.foldlM add ctx.localRules ctx.lcSize
  return { ctx with localRules := rules, lcSize := n }
where
  add (i : Index Expr) (d : LocalDecl) : MetaM (Index Expr) := do
    if d.isImplementationDetail then return i
    let ty ← unfoldConclusion (← instantiateMVars d.type)
    if let some k := key? ctx.db ty then
      return i.insertRule k ⟨10000, d.toExpr⟩
    return i

/-- Rule application: `f` a constant or fvar, `args` fresh metavariables. -/
structure App where
  f : Expr
  args : Array Expr
  bis : Array BinderInfo
  conclusion : Expr

def App.proof (a : App) : Expr := mkAppN a.f a.args

def mkFresh (f : Expr) : MetaM App := do
  let ty ← inferType f
  let ty ← if f.isFVar then unfoldConclusion (← instantiateMVars ty) else pure ty
  let (args, bis, c) ← forallMetaTelescope ty
  return ⟨f, args, bis, c.consumeMData⟩

def App.synth (a : App) (g : MVarId) : MetaM Unit :=
  synthAppInstances `est g a.args a.bis false false

partial def headBetaLam (e : Expr) : Expr :=
  let e := e.headBeta.consumeMData
  if let .lam n d b i := e then .lam n d (headBetaLam b) i else e

/-- For composition/evaluation patterns like
`fun i x => ?f i (?g i x)` or `fun i x => ?f i x (?a i)`, help the matcher:
unify the two sides of the last application separately. Guard against
composing with identity or decomposing a constant function. -/
def decompose (p t : Expr) : MetaM Unit := do
  if !p.isLambda || !p.getLambdaBody.getAppFn.isMVar then return
  let .app _ arg := p.getLambdaBody | return
  if let .bvar i := arg then
    -- Pi constructor pattern (e.g. `fun x i => ?f i x`):
    -- only decompose functions that are visibly lambdas.
    if i != 0 && p.getLambdaBody.hasLooseBVar 0 &&
        (headBetaLam t).eta.getNumHeadLambdas < p.getNumHeadLambdas then failure
    return
  if !(← isDefEq (← inferType p) (← inferType t)) then failure
  lambdaTelescope p fun xs body => do
    let .app pf pa := body | failure
    let .app tf ta := (mkAppN t xs).headBeta.consumeMData | failure
    let some x := xs.back? | failure
    if ta == x then failure
    if !(tf.containsFVar x.fvarId!) && !(ta.containsFVar x.fvarId!) then failure
    unless ← isDefEq pf tf do failure
    unless ← isDefEq pa ta do failure

/-- Goal and the data for rule selection and input/output propagation. -/
structure Request where
  g : MVarId
  goal : Expr
  key : Key
  spec : Spec
  subject : Expr -- for the cycle guard

def align (a : App) (req : Request) : MetaM Unit := do
  let pats := a.conclusion.getAppArgs
  let args := req.goal.getAppArgs
  unless pats.size == args.size && args.size == req.spec.modes.size do failure
  for mode in req.spec.modes, p in pats, t in args, j in [:args.size] do
    if j == req.spec.subject then decompose p t
    match mode with
    | .strict => unless ← isDefEq p t do failure
    | .input => discard <| isDefEq p t
    | .output => pure ()
  a.synth req.g

def ruleName : Expr → Name
  | .const n _ => n
  | .fvar i => i.name
  | _ => .anonymous

def choose (ctx : Ctx) (req : Request) : MetaM (Option App) := do
  let locals := (ctx.localRules.rulesFor req.key).map fun r => (r.prio, Sum.inl r.val)
  let globals := (ctx.db.rules.rulesFor req.key).map fun r => (r.prio, Sum.inr r.val)
  for (_, candidate) in (locals ++ globals).mergeSort (fun x y => x.1 >= y.1) do
    let result ← observing? do
      let f ← match candidate with
        | .inl e => pure e
        | .inr n => mkConstWithFreshMVarLevels n
      if ctx.stack.contains (ruleName f, req.subject) then failure
      let a ← mkFresh f
      align a req
      pure a
    if result.isSome then return result
  return none

def assign (g : MVarId) (pf : Expr) : MetaM Unit := do
  if ← g.isAssignedOrDelayedAssigned then throwError "est: metavariable already assigned"
  unless ← g.checkedAssign pf do throwError "est: assignment failed"

def conclude (ctx : Ctx) (req : Request) (a : App) : MetaM Unit := do
  let ⟨g, goal, k, s, _⟩ := req
  if ← isDefEq a.conclusion goal then
    assign g a.proof
    return
  let some w := ctx.db.weakens.find? k.pred
    | throwError "No weakening lemma to reconcile{indentExpr a.conclusion}\nwith{indentExpr goal}"
  -- Even when weakening is needed (e.g. order too high), propagate
  -- output arguments such as sizes, avoiding stuck metavariables.
  for mode in s.modes, p in a.conclusion.getAppArgs, t in goal.getAppArgs do
    if mode == .output then discard <| isDefEq p t
  trace[OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Est] "weakening from {a.conclusion}"
  let b ← mkFresh (← mkConstWithFreshMVarLevels w)
  unless ← isDefEq b.conclusion goal do throwError "est: weakening failed (conclusion)"
  for p in b.args do
    let ty ← inferType p
    if ty.getAppFn.isConstOf k.pred then
      unless ← isDefEq ty a.conclusion do throwError "est: weakening failed (premise)"
      assign p.mvarId! a.proof
      b.synth g
      assign g b.proof
      return
  throwError "est: weakening premise not found"

partial def solve (ctx : Ctx) (g : MVarId) : MetaM Unit := withIncRecDepth <| g.withContext do
  if ← g.isAssignedOrDelayedAssigned then return
  let goal := (← instantiateMVars (← g.getType)).consumeMData
  let some k := key? ctx.db goal | return
  let n := goal.getNumHeadForalls
  if n != 0 then
    let (_, child) ← g.introN n
    solve ctx child
    return
  let some s := ctx.db.specs.find? k.pred | return
  let subject := (goal.getAppArgs[s.subject]!).eta -- present since `key?` succeeded
  if subject.hasExprMVar then return
  withTraceNode `OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Est (fun _ => return m!"estimate {goal}") do
    if ctx.stack.length > 64 then throwError "est: probable loop"
    let ctx ← ctx.extend
    let req : Request := ⟨g, goal, k, s, subject⟩
    let some a ← choose ctx req | trace[OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Est] "stuck"
    trace[OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Est] "rule {a.f}"
    let next := { ctx with stack := (ruleName a.f, subject) :: ctx.stack }
    for arg in a.args do solve next arg.mvarId!
    conclude ctx req a

open Elab Tactic

public section

/-- Assign the estimate goal by syntax-directed proof synthesis. May return
unsolved premises and side conditions. Run in the context of `g`, which
should be an unassigned goal of the current depth. -/
def run (g : MVarId) : MetaM (List MVarId) :=
  withImplicit do
    let (_, gs) ← collectFreshMVars do
      solve { db := ext.getState (← getEnv) } g
      unless ← g.isAssigned do throwTacticEx `est g "no rule applies"
      pure (mkMVar g)
    gs.forM fun x => x.setKind .syntheticOpaque
    return gs.toList

/-- Synthesize estimate using `@[est]` rules.
Bracketed terms are extra hypotheses for synthesis and side conditions. -/
scoped syntax (name := estimateTac) &"est" (" [" term,* "]")? : tactic

/-- Like `est`, leave side conditions. -/
scoped syntax (name := estCore) &"est_core" (" [" term,* "]")? : tactic

elab_rules : tactic
  | `(tactic| est_core) => liftMetaTactic fun g => withAssignableSyntheticOpaque (run g)

macro_rules
  | `(tactic| est_core [$hs,*]) =>
      if hs.getElems.isEmpty then `(tactic| est_core)
      else `(tactic| ($[have := $hs:term]*; est_core))

/-- Side-condition hook for `est`. Extend by macro_rules that solve
or fail without touching metavariables (for goals which need manual intervention). -/
scoped syntax &"est_side" : tactic

/-- Quick assumption (matching head symbol) for side conditions. -/
def basic (g : MVarId) : MetaM Unit := g.withContext <| withImplicit do
  let t ← instantiateMVars (← g.getType)
  if t.hasExprMVar then failure
  unless ← isProp t do failure
  let hd := t.consumeMData.getAppFn.constName?
  let some h ← withNewMCtxDepth <| (← getLCtx).findDeclRevM? fun d => do
    if d.isImplementationDetail || d.type.consumeMData.getAppFn.constName? != hd then
      return none
    return if ← isDefEq t d.type then some d.toExpr else none
  | failure
  assign g h

scoped elab &"est_basic" : tactic => liftMetaTactic fun g => do basic g; return []

macro_rules
  | `(tactic| est $[[$hs,*]]?) =>
      `(tactic| est_core $[[$hs,*]]? <;> try first | est_basic | est_side)

end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Est
