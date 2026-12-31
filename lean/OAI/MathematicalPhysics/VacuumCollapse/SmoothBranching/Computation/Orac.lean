module

public meta import Lean.Elab.Tactic.ElabTerm
public meta import Lean.Meta.Transform
public meta import Lean.Meta.Tactic.Apply
public import OAI.MathematicalPhysics.VacuumCollapse.Attributes

/-!
# A tactic for computability

`orac [h₁, ...]` proves goals like `Primrec (fun x => ...)`, `PrimrecPred ...`,
and relative computability `Comp`,
semidecidability `CE`, decidability `Dec`. Uses rules registered by attribute; matches
expressions by head syntax after β/ζ and unfolding standard combinators (`Function.comp`
etc.). Does not backtrack once a rule matches. Terms `h₁,...` should be proof terms, e.g.
`hf : Primrec f` in a context of a goal `Primrec (fun x => f x + ...)`. `primrec` is an alias.

Extension mechanism (for properties whose final argument is a unary function):

* `@[orac_rule]` for lemmas to apply as-is (conclusion should be a higher order pattern,
  e.g. `Comp o (fun x => f x + g x)`). This includes identity and constant-function
  rules.
* `@[orac_atom]` for lemmas to try under precomposition (using an `orac_bridge`). For multi-argument functions, give
  an uncurried form, e.g. `Primrec (fun x : ℕ × ℕ => x.1 + x.2)`. The same format
  applies to local hints `h₁, ...`. In atomic rules, the (lambda) expression is used
  for matching, not for proving e.g. a partially applied function also has the property.
  It should use its input (unless its domain is Unit).
* `@[orac_bridge]` for lemmas such as `Primrec f → Comp o g → Comp o (fun x => f (g x))`.
  For a given goal property (`Comp`) and atom property (`Primrec`), there should be at
  most one. These two hypotheses must be the final binders in that order.
* `@[orac_fallback]` for a rule to use (like `orac_rule`) if no other rules match.
  Matched on the property name rather than the function head; intended for weakening.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Computation.Orac

set_option autoImplicit false

public meta section

open Lean Meta Elab Tactic

/-- Syntactic normalization. -/
private def norm (e : Expr) : MetaM Expr :=
  Core.transform e (post := fun e => do
    if e.isHeadBetaTarget then return .visit e.headBeta
    if e.isLet then return .visit (e.letBody!.instantiate1 e.letValue!)
    if e.isMData then return .done e.consumeMData
    -- Unfold these constants (post sees an app spine *after* visiting the head).
    if let .const n ls := e then
      if [``id, ``Function.comp, `Function.curry, `Function.uncurry, `Primrec₂,
          `PrimrecRel, ``GT.gt, ``GE.ge].contains n then
        let ci ← getConstInfo n
        if let some v := ci.value? then
          return .visit (v.instantiateLevelParams ci.levelParams ls)
    -- Product projections.
    let nm := e.getAppFn.constName
    if (nm == ``Prod.fst || nm == ``Prod.snd) then
      let a := e.getAppArgs
      if let some v := a[2]? then
        if v.isAppOfArity ``Prod.mk 4 then
          return .visit (mkAppN (if nm == ``Prod.fst then v.appFn!.appArg! else v.appArg!)
            (a.extract 3 a.size))
    return .done e)

inductive Head where
  | const
  | id
  | named (n : Name)
  | imp
  | unknown
  deriving Inhabited, BEq, Hashable

private structure Pattern where
  prop : Name
  body : Expr -- loose bvar 0
  type : Expr
  deriving Inhabited

private def Pattern.ofType (type : Expr) : MetaM Pattern := do
  let type ← norm type
  let some prop := type.getAppFn.constName? | throwError "expected a property; got {type}"
  let .app _ f := type | throwError "expected a property application; got {type}"
  return ⟨prop, (mkApp f (.bvar 0)).headBeta, type⟩

private def Pattern.head (p : Pattern) : Head :=
  if p.body.isBVar then .id else if p.body.isForall then .imp else
  match p.body.getAppFn with
  | .const c _ => .named c
  | .fvar x => .named x.name
  | _ => .unknown

/- Rule registry. Lists newest first. -/

inductive Slot where
  | rule (goal : Name) (head : Head)
  | atom (head : Head)
  | bridge (goal atom : Name)
  | fallback (goal : Name)
  deriving Inhabited, BEq, Hashable

structure Entry where
  prop : Name
  thm : Name
  deriving Inhabited

abbrev Index := Std.HashMap Slot (List Entry)

private def Index.lookup (i : Index) (s : Slot) : List Entry := i.getD s []

initialize registry : SimpleScopedEnvExtension (Slot × Entry) Index ←
  registerSimpleScopedEnvExtension {
    initial := {}
    addEntry i e := i.insert e.1 (e.2 :: Index.lookup i e.1) }

private def oracAttr (name : Name) (descr : String)
    (slot : Array Expr → Pattern → MetaM Slot) : IO Unit :=
  registerBuiltinAttribute {
    name, descr
    add decl _ k := MetaM.run' do
      ensureAttrDeclIsPublic name decl k
      forallTelescope (← getConstInfo decl).type fun xs type => do
        let p ← Pattern.ofType type
        registry.add (← slot xs p, ⟨p.prop, decl⟩) k }

scoped syntax (name := orac_rule) &"orac_rule" (ppSpace (prio <|> ident))? : attr
attribute [macro orac_rule] Attributes.qualified

initialize oracAttr ``orac_rule "orac: direct rule" fun _ p =>
  return .rule p.prop (if p.body.hasLooseBVars then p.head else .const)

scoped syntax (name := orac_fallback) &"orac_fallback" (ppSpace (prio <|> ident))? : attr
attribute [macro orac_fallback] Attributes.qualified

initialize oracAttr ``orac_fallback "orac: fallback rule" fun _ p => return .fallback p.prop

scoped syntax (name := orac_atom) &"orac_atom" (ppSpace (prio <|> ident))? : attr
attribute [macro orac_atom] Attributes.qualified

initialize oracAttr ``orac_atom "orac: atomic rule (to use with composition)" fun _ p =>
  return .atom p.head

scoped syntax (name := orac_bridge) &"orac_bridge" (ppSpace (prio <|> ident))? : attr
attribute [macro orac_bridge] Attributes.qualified

initialize oracAttr ``orac_bridge "orac: composition principle" fun xs p => do
  unless xs.size ≥ 2 do throwError "need two hypotheses"
  let outer ← Pattern.ofType (← inferType xs[xs.size-2]!)
  return .bridge p.prop outer.prop

initialize registerTraceClass `OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Computation.Orac

/-- Shape the unknown function `dom → input` for atom matching. Separate metavariable
functions for components read by projections on both sides. Then normalizing projections
presents simple higher-order patterns to defEq. -/
private partial def matcher (body dom input : Expr) : MetaM Expr := do
  unless body.hasLooseBVars do
    -- Closed atom: special support only when input is Unit.
    return mkLambda `x .default dom (mkConst ``Unit.unit)
  let x := mkFVar (← mkFreshFVarId)
  return mkLambda `x .default dom (← go (body.instantiate1 x) x input)
where
  go (term node input : Expr) : MetaM Expr := withIncRecDepth do
    Core.checkSystem "orac"
    let proj? (n : Name) := term.find? fun e => e.isAppOfArity n 3 && e.appArg! == node
    if let some a := proj? ``Prod.fst then
      if let some b := proj? ``Prod.snd then
        let wh ← whnf input
        unless wh.isAppOfArity ``Prod 2 do throwError "expected product"
        let l ← go term a wh.appFn!.appArg!
        let r ← go term b wh.appArg!
        return mkApp4 (mkConst ``Prod.mk wh.getAppFn.constLevels!)
          wh.appFn!.appArg! wh.appArg! l r
    return mkApp (← mkFreshExprMVar (← mkArrow dom input)) (.bvar 0)

private def Pattern.domain (p : Pattern) : MetaM Expr := do
  let t ← whnf (← inferType p.type.appArg!)
  unless t.isForall do throwError "expected function"
  return t.bindingDomain!

private structure Hint where
  head : Head
  prop : Name
  proof : Expr

private structure Ctx where
  hints : Array Hint
  env : Environment
  idx : Index

private def pick (c : Ctx) (p : Pattern) : Array (Expr × Option Name) := Id.run do
  let find (s : Slot) := (Index.lookup c.idx s).filter (c.env.contains ·.thm)
  let rules (s : Slot) := ((find s).map fun e => (mkConst e.thm, none)).toArray
  let bridge? (src : Name) := ((find (.bridge p.prop src)).head?).map (·.thm)
  let mut xs : Array (Expr × Option Name) := #[]
  unless p.body.hasLooseBVars do
    xs := rules (.rule p.prop .const)
  for h in c.hints do
    if h.head == p.head then
      if let some br := bridge? h.prop then
        xs := xs.push (h.proof, some br)
  xs := xs ++ rules (.rule p.prop p.head)
  for e in find (.atom p.head) do
    if let some br := bridge? e.prop then
      xs := xs.push (mkConst e.thm, some br)
  return xs ++ rules (.fallback p.prop)

private def fresh (e : Expr) : MetaM Expr :=
  if let .const n [] := e then mkConstWithFreshMVarLevels n else return e

private def ensureEq (a b : Expr) : MetaM Unit := do
  unless ← isDefEq a b do throwError "{a} does not match {b}"

private def tryRule (goal : Pattern) (rule : Expr) (bridge? : Option Name)
    (g : MVarId) : MetaM (Array MVarId) := do
  let rule ← fresh rule
  let (xs, bis, t) ← forallMetaTelescope (← inferType rule)
  let pr := mkAppN rule xs
  let (proof, vars, infos, concl) ← match bridge? with
    | none => pure (pr, xs, bis, t)
    | some name => do
      -- Apply composition lemma. Its outer premise should be the atom.
      let atom ← Pattern.ofType t
      let b ← mkConstWithFreshMVarLevels name
      let (ys, cis, t') ← forallMetaTelescope (← inferType b)
      unless ys.size ≥ 2 do throwError "invalid bridge"
      let outer := ys[ys.size-2]!.mvarId!
      ensureEq (← norm (← outer.getType)) atom.type
      if ← outer.isAssignedOrDelayedAssigned then throwError "unexpected assignment"
      unless ← outer.checkedAssign pr do throwError "outer premise not assignable"
      -- Shape the unknown inside function.
      let inside ← Pattern.ofType (← instantiateMVars (← inferType ys.back!))
      ensureEq inside.type.appArg! (← matcher atom.body (← goal.domain) (← atom.domain))
      pure (mkAppN b ys, xs ++ ys, bis ++ cis, ← instantiateMVars t')
  ensureEq (← norm concl) goal.type
  synthAppInstances `orac g vars infos false false
  let proof ← instantiateMVars proof
  let gs ← getMVars proof
  for h in gs do
    let target ← instantiateMVars (← h.getType)
    if target.hasExprMVar || !(← isProp target) then
      throwError "match did not fully determine lemma parameters (subgoal {target})"
  if ← g.isAssignedOrDelayedAssigned then throwError "unexpected assignment"
  unless ← g.checkedAssign proof do throwError "not assignable"
  return gs

private def ruleMsg (r : Expr) : MessageData :=
  if let .const n _ := r then .ofConstName n else .ofExpr r

private abbrev Memo := Std.HashMap Expr (Option MVarId)

private partial def solve (ctx : Ctx) (g : MVarId) : StateRefT Memo MetaM Unit :=
  g.withContext <| withIncRecDepth do
    if ← g.isAssignedOrDelayedAssigned then return
    let p ← Pattern.ofType (← instantiateMVars (← g.getType))
    if let some hit := (← get)[p.type]? then
      let some h := hit | throwError "orac rule cycle at{indentExpr p.type}"
      unless ← g.checkedAssign (mkMVar h) do throwError "cannot use memoized proof"
      return
    modify fun m => m.insert p.type none
    for (rule, br) in pick ctx p do
      let gs? ← liftM (m := MetaM) do
        let s ← saveState
        try
          return some (← tryRule p rule br g)
        catch e =>
          -- Misses usually expected, shown only under tracing.
          let msg ← addMessageContext e.toMessageData
          s.restore
          trace[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Computation.Orac] "miss {ruleMsg rule}: {msg}"
          return none
      if let some gs := gs? then
        trace[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Computation.Orac] "{ruleMsg rule} for {p.type}"
        for h in gs do solve ctx h
        modify fun m => m.insert p.type (some g)
        return
    throwError "orac: no matching rule for{indentExpr p.type}"

/-- Prove computability using syntax-directed rules; hints for atomic functions
as proof terms. See the Orac tactic module docstring. -/
scoped syntax &"orac" (" [" term,* "]")? : tactic

elab_rules : tactic | `(tactic| orac $[[$hs,*]]?) => withMainContext do
  let hints ← ((hs.map (·.getElems)).getD #[]).mapM fun term => withRef term do
    let proof ← elabTerm term none
    let proof ← instantiateMVars proof
    if proof.hasExprMVar then throwError "hint must be fully elaborated"
    forallTelescope (← inferType proof) fun _ type => do
      let p ← Pattern.ofType type
      return { head := p.head, prop := p.prop, proof : Hint }
  let env ← getEnv
  let ctx := { hints, env, idx := registry.getState env }
  liftMetaTactic fun g => g.withContext <| withImplicit do
    let type ← instantiateMVars (← g.getType)
    if type.hasExprMVar then throwError "goal must be fully specified"
    (solve ctx g).run' {}
    return []

scoped syntax &"primrec" (" [" term,* "]")? : tactic
macro_rules | `(tactic| primrec $[[$hs,*]]?) => `(tactic| orac $[[$hs,*]]?)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Computation.Orac
