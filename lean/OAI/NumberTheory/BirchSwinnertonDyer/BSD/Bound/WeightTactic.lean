module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic

/-!
# A tactic for reindexing and combining weight estimates

This file provides `weight_bound`. It works for goals of the form
`Good ... f`, where `f` is a family of arrows. To register rules for `Good`,
declare `def Good.weightRules : OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.WeightRules`.
For an example registration, see `OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.ScaledWeight.Tactic`.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

open Lean Meta Elab Tactic

/-- Declare a public exposed def `Good.weightRules` of this type,
using name literals (resolved names with two backticks). Register one set
of rules per weight predicate. Abbreviations of
`Good` are handled automatically; don't give separate rules for them.

The last argument to `Good` is the family of arrows. All other
arguments are opaque to the tactic. There are two modes:
* Check: all (expr) metavariables in the goal are solved.
* Infer: otherwise. Typically we are inferring the weight and/or rate.

Names in `check`, `infer` are rules to `apply` in the respective
modes. They are indexed by head symbol of the function body detected
syntactically at the conclusion (use lambda form). `relax` should
be a rule that reduces a check goal to an inference goal, like
`Good.of_le`.

`pull` is a rule whose first explicit argument is an estimate
`hf : Good ... f`; second explicit argument a reindexing function
`r : ...`; and the conclusion (after further params, obligations,
etc.) has form `Good ... (fun i => f (r i))`. Importantly
**all** implicit arguments up to `r` must be inferred from `hf` and
`r` (beware universe or section variables too). -/
structure WeightRules where
  pull : Name
  relax : Name
  check : List Name
  infer : List Name

namespace WeightTactic
meta section

/-- Read config literals (intentionally restrictive). -/
def readConfig? (e : Expr) : Option WeightRules := do
  guard <| e.isAppOfArity ``WeightRules.mk 4
  let #[pull, relax, check, infer] := e.getAppArgs | none
  return {
    pull := ← pull.name?
    relax := ← relax.name?
    check := ← (← check.listLit?).2.mapM (·.name?)
    infer := ← (← infer.listLit?).2.mapM (·.name?)
  }

/-- Recognize head symbol with registered rules, returning also
the last argument. Caller uses reducible transparency. -/
def recognize (e : Expr) : MetaM (Option (Name × Expr)) := do
  let mut e := e
  for _ in [:8] do
    e := e.headBeta.consumeMData
    let some n := e.getAppFn.constName? | return none
    let rk := n.str "weightRules"
    if (← getEnv).contains rk then
      let .app _ f := e | return none
      return some (rk,f)
    let some e' ← unfoldDefinition? e | return none
    e := e'
  return none

def config (rk : Name) : MetaM WeightRules := do
  let some e := (← getConstInfo rk).value? | throwError "{rk} should be an exposed def"
  let some c := readConfig? e | throwError "expected WeightRules literal in {rk}"
  return c

def head (e : Expr) : Expr :=
  let e := e.consumeMData
  let b := if let .lam _ _ b _ := e then b else e
  b.headBeta.consumeMData.getAppFn.consumeMData

def ruleHead (n : Name) : MetaM (Option Name) := do
  let c := (← getConstInfo n).type.getForallBody.consumeMData
  let .app _ f := c | return none
  return (head f).constName?

/-- Allocate a fresh index, optionally expanding tuple types to help
unification. The only special cases are genuine products, sigma,
ULift etc.; not subtype (to avoid unresolved proof holes). -/
def freshIndex (fuel : Nat) (dom : Expr) : MetaM Expr := do
  let k+1 := fuel | mkFreshExprMVar dom
  Core.checkSystem "weight_bound"
  let dw ← whnf dom
  let .const n us := dw.getAppFn | mkFreshExprMVar dom
  unless [``Prod, ``Sigma, ``PProd, ``PSigma, ``ULift, ``PLift, ``PUnit].contains n do
    return ← mkFreshExprMVar dom
  let [ctor] := (← getConstInfoInduct n).ctors | failure
  let ctor ← getConstInfoCtor ctor
  unless dw.getAppNumArgs == ctor.numParams do failure
  let mut e := mkAppN (mkConst ctor.name us) dw.getAppArgs
  for _ in [:ctor.numFields] do
    let .forallE _ d _ _ ← whnfForall (← inferType e) | failure
    e := mkApp e (← freshIndex k d)
  return e

def clean (e : Expr) : MetaM Expr := do
  let ctx ← Simp.mkContext (config := { zeta := false, eta := false })
  return (← dsimp e ctx).1

/-- Given target function and hypothesis function, find a
reindexing yielding definitional equality. -/
def reindex (f g : Expr) : MetaM Expr := do
  let .forallE _ dom _ _ ← whnfForall (← inferType f) | failure
  let .forallE _ src _ _ ← whnfForall (← inferType g) | failure
  if (← isDefEq dom src) && (← isDefEq f g) then
    return mkLambda `i .default dom (.bvar 0)
  withLocalDeclD `i dom fun i => do
    let solve (expand : Bool) : MetaM Expr := do
      let j ← freshIndex (if expand then 6 else 0) src
      let mut b := (mkApp g j).headBeta
      if expand then b ← clean b
      let a := (mkApp f i).headBeta
      unless ← isDefEq b a do failure
      let j ← instantiateMVars j
      if j.hasMVar then failure
      mkLambdaFVars #[i] j
    solve false <|> solve true

structure Hint where
  rk : Name
  f : Expr
  pf : Expr
  explicit : Bool

def hint? (h : Expr) (explicit : Bool) : MetaM (Option Hint) := do
  let t ← instantiateMVars (← inferType h)
  if t.hasExprMVar || h.hasExprMVar then return none
  let some (rk,f) ← recognize t | return none
  return some { rk, f, pf := h, explicit }

def getHints (only : Bool) (extra : Array Expr) : MetaM (Array Hint) := do
  let mut hints ← extra.mapM fun h => do
    let some v ← hint? h true |
      throwError "hint not a weight estimate (or contains metavariables): {h}"
    return v
  unless only do
    for fv in (← getLCtx).getFVarIds.reverse do
      unless (← fv.getDecl).isImplementationDetail do
        if let some v ← hint? (.fvar fv) false then hints := hints.push v
  return hints

/-- One application step, deterministic. -/
def step? (hints : Array Hint) (g : MVarId) : MetaM (Option (List MVarId)) := do
  let t ← instantiateMVars (← g.getType)
  let some (rk, f) ← withReducible (recognize t) | return none
  if f.hasExprMVar then return none
  let check := !t.hasExprMVar
  let c ← config rk
  let hd := head f
  let applyLemma (n : Name) : MetaM (List MVarId) := do
    if n.isAnonymous then failure
    g.apply (← mkConstWithFreshMVarLevels n) (cfg := {approx := false})
  for h in hints do
    if h.rk == rk && (h.explicit || sameHead hd (head h.f)) then
      let some r ← observing? (withNewMCtxDepth do
        let r ← instantiateMVars (← reindex f h.f)
        if r.hasMVar then failure
        return r) | continue
      if let some gs ← observing? (g.apply h.pf (cfg := {approx := false})) then
        return some gs
      unless c.pull.isAnonymous do
        if let some gs ← observing? (do
              let e ← mkAppM c.pull #[h.pf,r]
              if e.hasExprMVar then failure
              g.apply e (cfg := {approx := false})) then
          return some gs
      if check then
        if let some gs ← observing? (applyLemma c.relax) then return some gs
  for n in (if check then c.check else c.infer) do
    if let some h ← ruleHead n then
      if hd.isConstOf h then
        if let some gs ← observing? (applyLemma n) then return some gs
  if check then observing? (applyLemma c.relax) else return none
where
  sameHead (x y : Expr) : Bool :=
    match x.constName?, y.constName? with
    | some a, some b => a == b
    | _, _ => x == y

def solveCore (hints : Array Hint) (fuel : Nat) (g : MVarId)
    (top : Bool) : MetaM (List MVarId) := g.withContext do
  Core.checkSystem "weight_bound"
  if ← g.isDelayedAssigned then throwError "weight_bound: unexpected delayed assignment"
  if ← g.isAssigned then return []
  let k+1 := fuel | throwError "weight_bound exceeded recursion depth"
  let some gs ← step? hints g |
    if top then throwError "weight_bound could not make progress" else return [g]
  gs.flatMapM (fun g => solveCore hints k g false)

syntax "weight_bound_core" (&" only")? (" [" term,* "]")? : tactic

elab_rules : tactic
| `(tactic| weight_bound_core $[only%$opt]? $[[$args,*]]?) => do
  let hints ← withMainContext do
    let mut hints := #[]
    if let some args := args then
      for term in args.getElems do
        hints := hints.push (← instantiateMVars (← elabTermEnsuringType term none))
    withReducible <| getHints opt.isSome hints
  liftMetaTactic fun g => do
    let gs ← withReducibleAndInstances <|
      withAssignableSyntheticOpaque (solveCore hints 48 g true)
    let gs ← gs.eraseDups.filterM (fun g => return !(← g.isAssigned))
    gs.mapM fun g => g.withContext do
      if ← g.isDelayedAssigned then throwError "weight_bound: unexpected delayed assignment"
      let t ← instantiateMVars (← g.getType)
      let t' ← clean t
      if t == t' then return g
      unless ← isDefEq t t' do return g
      g.replaceTargetDefEq t'

elab "weight_bound_closed" : tactic => liftMetaTactic fun g => g.withContext do
  if (← instantiateMVars (← g.getType)).hasExprMVar then failure
  return [g]

/-- Decompose a weight estimate into simpler estimates, using
hypotheses with automatic reindexing and parameter adjustment.

`weight_bound [hf, hg]` prioritizes the indicated estimates.
`weight_bound only [hf, hg]` restricts to these and does not use
other local estimates (except when proving growth bounds).

* Requires base predicate visible up to reducible transparency,
  like `Weight` or `ScaledWeight`.
* Hypotheses must be finished estimates (no universal quantifiers).
  Apart from explicit hints, a hypothesis is tried only when its
  family's head symbol under lambda matches syntactically.
* Reindexing generally works when the arrow itself shows the whole
  index, possibly split into fields of a tuple or sigma. If not,
  give a manually reindexed hint.
* Matching and rule application use instances transparency. Some
  higher-order inference is needed, especially for sums, scalars
  and powers; type inference is not as strong as for manual proofs.
* The tactic greedily decomposes the estimate, relaxing a closed
  weight to metavariables as needed (it also accepts goals with open
  weight to start with, e.g. after manually using a slack rule). It
  may leave sub-estimates or side goals.
* The tactic runs `growth_bound` on growth goals; use
  `weight_bound_core` to disable side-goal tactics. -/
syntax "weight_bound" (&" only")? (" [" term,* "]")? : tactic

macro_rules
| `(tactic| weight_bound $[only%$opt]? $[[$args,*]]?) =>
  `(tactic| weight_bound_core $[only%$opt]? $[[$args,*]]? <;>
    try
      weight_bound_closed
      first
      | growth_bound
      | solve
        | simp only [add_zero, zero_add, sub_zero, max_self, min_self, zero_mul, mul_zero,
            le_refl, implies_true])

end
end WeightTactic
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
