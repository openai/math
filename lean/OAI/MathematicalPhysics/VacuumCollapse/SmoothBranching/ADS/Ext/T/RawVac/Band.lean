module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBasePrice
public meta import OAI.MathematicalPhysics.VacuumCollapse.Attributes

/-!
# Rule-based automation for expression trees

Primarily used to compute conservative bounds in valuation arithmetic,
as well as regularity, parity etc. of polynomials in local fields, all
compositionally, often under binders.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.RawVac.Band

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

open ZoomCalc
open Lean Meta

/-- Marker on a premise: discontinue the optional `contrast` rule group. -/
public abbrev Plain (p : Prop) : Prop := p

meta section

initialize registerTraceClass `OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.RawVac.Band
initialize registerTraceClass `OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.RawVac.Band.fail

/-! ## Rules and indexing

Keys ignore lambdas and arity in the last argument so that we reliably
find the intended rules even through eta reductions in recursive goals.
-/

/-- Contract at the head only; don't unfold definitions. -/
def reduceHead (t : Expr) : Expr := Id.run do
  let mut t := t
  for _ in [:128] do
    match t.getAppFn with
    | .lam .. => if t.isApp then t := t.headBeta else break
    | .mdata _ f => t := mkAppN f t.getAppArgs
    | .letE _ _ v b _ => t := mkAppN (b.instantiate1 v) t.getAppArgs
    | _ => break
  return t

/-- Predicate symbol; subject's head (anonymous = wildcard). -/
abbrev Key := Name × Name

def key? (t : Expr) : Option Key := do
  let t := reduceHead t
  let p ← t.getAppFn.constName?
  let .app _ s := t | none
  let mut s := reduceHead s
  for _ in [:64] do
    unless s.isLambda do break
    s := reduceHead s.bindingBody!
  let f := match s.getAppFn with
    | .const n _ => n
    | .fvar i => i.name
    | _ => .anonymous
  return (p,f)

structure Rule (α : Type) where
  val : α
  strict : Bool := false
  deriving Inhabited

structure Entry where
  key : Key
  rule : Rule Name
  priority : Nat
  group : Name
  deriving Inhabited

def before (x y : Entry) : Bool :=
  x.priority > y.priority ||
  (x.priority == y.priority && Name.lt x.rule.val y.rule.val)

abbrev Table := Std.HashMap Key (List Entry)

initialize ext : SimpleScopedEnvExtension Entry Table ←
  registerSimpleScopedEnvExtension {
    initial := {}
    addEntry := fun t e => t.alter e.key fun es =>
      some (List.merge [e] (es.getD []) before)
  }

/-- Rule for `tune_play`. Optional numeric priority (default 1000;
larger wins); optional group (activated by +name); `strict` if lambdas
in the pattern should match only lambdas (don't eta-expand there).
-/
scoped syntax (name := tuneRule) &"tune_rule"
  (ppSpace num)? (ppSpace "+" ident)? (ppSpace &"strict")? : attr
attribute [macro tuneRule] Attributes.qualified

initialize Attributes.register {
  name := ``tuneRule
  descr := "register a tune_play rule"
  add := fun decl stx kind => do
    let `(attr| tune_rule $[$p]? $[+ $g]? $[strict%$s]?) := stx | throwError "invalid attribute"
    let some key := key? (← getConstInfo decl).type.getForallBody
      | throwError "expected rule concluding predicate application"
    let prio := (p.map TSyntax.getNat).getD 1000
    let group := (g.map (·.getId.eraseMacroScopes)).getD .anonymous
    ext.add ⟨key, ⟨decl, s.isSome⟩, prio, group⟩ kind
}

/-! ## Matching

Many rules need to infer higher-order patterns (including peel off a final
argument). Put the last predicate argument through a syntax-directed match
before resorting to Lean defeq.
-/

partial def matchesPat (strict : Bool) (p q : Expr) (xs : Array Expr := #[]) :
    MetaM Bool := withIncRecDepth do
  let p := reduceHead p
  let q := reduceHead q
  if p == q then return true
  if let .lam n d b bi := p then
    if let .lam _ e c _ := q then
      unless ← isDefEqGuarded d e do return false
      return ← withLocalDecl n bi e fun x =>
        matchesPat strict (b.instantiate1 x) (c.instantiate1 x) (xs.push x)
    if strict then return false
    let .forallE _ e _ _ ← whnf (← inferType q) | return false
    unless ← isDefEqGuarded d e do return false
    return ← withLocalDecl n bi e fun x =>
      matchesPat strict (b.instantiate1 x) (mkApp q x) (xs.push x)

  let f := p.getAppFn
  if let .mvar m := f then
    if p.getAppArgs.all (xs.contains ·) then
      if ← m.isAssigned then
        return ← matchesPat false (← instantiateMVars p) q xs
      for x in xs do
        if !(p.getAppArgs.contains x) && q.containsFVar x.fvarId! then return false
      -- Compare types here: assignment alone can silently cross
      -- semireducible boundaries, e.g. Matrix vs Pi.
      unless ← isDefEqGuarded (← inferType p) (← inferType q) do return false
      return ← isDefEqGuarded p q
    if !q.isApp then return false
    unless ← matchesPat strict p.appArg! q.appArg! xs do return false
    return ← matchesPat strict p.appFn! q.appFn! xs

  if q.isLambda then
    if let some q' := q.etaExpandedStrict? then
      return ← matchesPat strict p q' xs
    return false
  let g := q.getAppFn
  unless f == g || (f.isConst && f.constName? == g.constName?) do return false
  unless p.getAppNumArgs == q.getAppNumArgs do return false
  let mut t ← inferType f
  for a in p.getAppArgs, b in q.getAppArgs do
    if !t.isForall || t.binderInfo == .default then
      unless ← matchesPat strict a b xs do return false
    if t.isForall then t := t.bindingBody!
  return true

def matchRule (r : Expr) (strict : Bool) (q : Expr) :
    MetaM (Option (Expr × Array Expr)) := do
  let t ← instantiateMVars (← inferType r)
  let (args,bis,p) ← forallMetaTelescope t
  let p := reduceHead p
  unless p.getAppNumArgs == q.getAppNumArgs do return none

  unless ← matchesPat strict p.appArg! q.appArg! do
    trace[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.RawVac.Band.fail] "{q}, {r} subject"
    return none

  -- Also pick up predicate parameters directly, in particular to
  -- recover type parameters not yet inferred (e.g. with numerals).
  let mut ty ← inferType p.getAppFn
  for a in p.appFn!.getAppArgs, b in q.appFn!.getAppArgs do
    if ty.isForall then
      unless ty.binderInfo.isInstImplicit do
        unless ← isDefEqGuarded a b do
          trace[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.RawVac.Band.fail] "{q}, {r} parameter: {a} {b}"
          return none
      ty := ty.bindingBody!

  for x in args, bi in bis do
    if bi.isInstImplicit && !(← x.mvarId!.isAssigned) then
      let t ← instantiateMVars (← inferType x)
      let .some i ← trySynthInstance t | do
        trace[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.RawVac.Band.fail] "{q}, {r} instance: {t}"
        return none
      unless ← isDefEqGuarded x i do return none

  unless ← isDefEqGuarded p q do
    trace[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.RawVac.Band.fail] "{q}, {r} defeq: {p}"
    return none
  trace[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.RawVac.Band] "{q}, using {r}"
  return some (mkAppN r args, args)

/-! ## Grades

Some predicates are graded: `P params grade subject`. For such
questions, infer the grade *from scratch* at each node. After the
recursive step, reconcile the grade obtained from the children with
the requested one, using a small normalization simpset if needed.
Doing this as we go allows e.g. cancellation of signs inside a sum
binder to make the grade uniform across summands.
-/

scoped syntax (name := tune_grade) &"tune_grade" (ppSpace (prio <|> ident))? : attr
attribute [macro tune_grade] Attributes.qualified

initialize gradeAttr : TagAttribute ←
  registerTagAttribute ``tune_grade "Mark graded predicate for tune_play"

scoped syntax (name := tune_norm_attr) &"tune_norm" (ppSpace (prio <|> ident))? : attr
macro_rules (kind := tune_norm_attr)
  | stx => pure (Attributes.withKey stx
      `OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.RawVac.Band.tune_norm)

initialize normExt : SimpExtension ←
  registerSimpAttr `OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.RawVac.Band.tune_norm "Simp lemmas to normalize grades for tune_play"

/-- Modify target grade, returning optional new grade. -/
def fresh (q : Expr) : MetaM (Expr × Option Expr) := do
  if let some p := q.getAppFn.constName? then
    if gradeAttr.hasTag (← getEnv) p && q.getAppNumArgs ≥ 2 then
      let n := q.getAppNumArgs - 2
      let a ← mkFreshExprMVar (← inferType (q.getArg! n))
      return (q.setArg n a, some a)
  return (q,none)

/-- Unify grades, returning an optional equality proof (none if defeq). -/
def reconcile (q a b : Expr) : MetaM (Option Expr) := do
  let m ← saveState
  if ← isDefEqGuarded a b then return none
  restoreState m

  let ctx ← Simp.mkContext (simpTheorems := #[← normExt.getTheorems])
  let (x,_) ← simp a ctx
  let (y,_) ← simp b ctx
  unless ← isDefEq x.expr y.expr do
    throwError "tune_play: for {q}, found grade {a}; could not unify {x.expr} and {y.expr}"
  return some (← mkEqTrans (← x.getProof) (← mkEqSymm (← y.getProof)))

def adjust (q proof a : Expr) : MetaM Expr := do
  let a ← instantiateMVars a
  let b ← instantiateMVars q.appFn!.appArg!
  let some h ← reconcile q a b | return proof
  let e ← mkCongrArg q.appFn!.appFn! h
  mkEqMP (← mkCongrFun e q.appArg!) proof

/-! ## Recursive solver -/

structure Rules where
  table : Table
  hints : Array (Key × Expr)
  active : Array Name

def step? (rules : Rules) (q : Expr) : MetaM (Option (Expr × Array Expr)) := do
  let some (pred, key) := key? q | return none
  unless q.isApp do return none
  if q.appArg!.hasExprMVar then return none  -- the subject should always be concrete

  let m ← saveState
  for (k, h) in rules.hints do
    if k.1 == pred && (k.2.isAnonymous || k.2 == key) then
      if let some s ← matchRule h false q then return some s
      restoreState m
  let hits := if key.isAnonymous then [] else rules.table.getD (pred,key) []
  for e in hits.merge (rules.table.getD (pred,.anonymous) []) before do
    if e.group.isAnonymous || rules.active.contains e.group then
      let r ← mkConstWithFreshMVarLevels e.rule.val
      if let some s ← matchRule r e.rule.strict q then return some s
      restoreState m
  return none

/-- Recursive descent on proof goals. Other holes are left open, to be
solved during matching of further proof goals (e.g. prices). -/
partial def solve (rules : Rules) (g : MVarId) (top := false) :
    MetaM Unit := withIncRecDepth <| g.withContext do
  let q := reduceHead (← instantiateMVars (← g.getType))
  if q.isAppOfArity ``Plain 1 then
    let g ← g.change q.appArg!
    solve { rules with active := rules.active.erase `contrast } g top
  else if q.isForall then
    solve rules (← g.intro1).2 top
  else
    let (target, grade?) ← fresh q
    let some (proof,args) ← step? rules target | do
      if top then throwError "no tune_play rule for {q}"
      trace[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.RawVac.Band] "{q} unsolved"
      return
    let commit := fun p => do
      unless ← g.checkedAssign (← instantiateMVars p) do
        throwError "tune_play: assignment failed for {q}"
    if grade?.isNone then commit proof
    for x in args do
      let m := x.mvarId!
      if !(← m.isAssignedOrDelayedAssigned) && (← isProp (← m.getType)) then
        m.setKind .syntheticOpaque
        solve rules m false
    if let some a := grade? then
      commit (← adjust q proof a)

def price (rules : Rules) (g : MVarId) (cap : Option Expr) : MetaM Unit := do
  let q := reduceHead (← instantiateMVars (← g.getType))
  unless q.isAppOfArity ``Price 4 do throwError "expected goal Price _ _"
  let p ← mkFreshExprMVar (mkConst ``Real)
  let q' := q.setArg 2 p
  let h ← mkFreshExprSyntheticOpaqueMVar q'
  let base := mkAppN (mkConst ``Price.mono) #[q.getArg! 0, q.getArg! 1, q.getArg! 3, p, q.getArg! 2, h]
  let le ← mkFreshExprSyntheticOpaqueMVar (← inferType base).bindingDomain!
  unless ← g.checkedAssign (mkApp base le) do throwError "tune_price: assignment failed"

  solve rules h.mvarId! true
  if let some a := cap then
    for m in ← getMVarsNoDelayed p do
      if (← instantiateMVars (← m.getType)).isConstOf ``Real then
        discard <| m.withContext <| isDefEqGuarded (mkMVar m) a

def run (rules : Rules) (asPrice : Bool) (cap : Option Expr) (g : MVarId) :
    MetaM (List MVarId) := withImplicit <| g.withContext do
  let t ← instantiateMVars (← g.getType)
  unless ← isProp t do throwError "expected proposition"
  if t.hasExprMVar then throwError "tune_play: goal has metavariables"
  let m ← getMCtx
  withConfig (fun c => { c with ctxApprox := true }) do
    if asPrice then price rules g cap else solve rules g true
  let mut rest := #[]
  for h in ← getMVarsNoDelayed (mkMVar g) do
    if (m.findDecl? h).isNone then
      h.setKind .syntheticOpaque
      rest := rest.push h
  return rest.toList

/-! ## Tactic -/

open Lean.Elab Tactic

public syntax tuneArgs := ("+" ident)* "[" term,* "]"

def eval (args : TSyntax ``tuneArgs) (asPrice : Bool) (cap : Option Term := none) :
    TacticM Unit := withMainContext do
  let `(tuneArgs| $[+ $gs]* [$hs,*]) := args | throwUnsupportedSyntax
  let active := gs.map (·.getId.eraseMacroScopes)
  let cap ← cap.mapM (fun a => elabTermEnsuringType a (some (mkConst ``Real)))
  let hints ← hs.getElems.mapM fun h => do
    let e ← instantiateMVars (← elabTerm h none)
    let t ← instantiateMVars (← inferType e)
    if e.hasExprMVar || t.hasExprMVar then throwErrorAt h "hint has metavariables"
    let some key := key? t.getForallBody | throwErrorAt h "expected rule"
    return (key,e)
  let rules := { table := ext.getState (← getEnv), active, hints }
  liftMetaTactic (run rules asPrice cap)

/--
Syntax-directed rule application in goals like `Arc f` or `Price p x`.

* Rules: explicit hints as proof terms, then lemmas with the `tune_rule`
  attribute. Activate optional groups with e.g.
  `tune_play +contrast [hx,hy]`.
* Match against the last argument ("subject") of the predicate.
  The match is quite syntactic, modulo beta reduction at the head.
  Lambdas in the pattern can cause eta expansion (unless `strict`).
  A higher-order pattern can also peel arguments (e.g. in a lambda
  binding `t`, `?f t ?i` will take apart the application, while
  `?f t` matches an arbitrary expression).
* First match; no backtracking. Instance parameters should be
  inferable by typeclass synthesis after matching explicit arguments
  in the subject and parameters in the rule conclusion.
* Recurse on premises (intros for forall). Can infer metavariables
  en route (e.g. valuation bounds), but doesn't recurse when there
  are holes in the subject. The tactic returns remaining goals;
  fails if no progress. As input, use goal and hints without holes.
* `@[tune_grade]`: mark a graded predicate, grade in penultimate
  argument (last argument type must be independent of grade). For
  predicates thus marked, infer grade bottom-up. Grade mismatches
  are errors; add normalization simp rules via `tune_norm` if needed.
-/
scoped elab &"tune_play" a:tuneArgs : tactic => eval a false

/-- In a goal `Price p x`, use `tune_play` for `Price ?q x` and
return the goal `p ≤ q` (and any side goals).
Optional prefix `(cap := r)` to fill any remaining holes in q
(like prices of zero leaves) with `r`. -/
scoped syntax &"tune_price" (" (" &"cap" " := " term ")")? tuneArgs : tactic

elab_rules : tactic
  | `(tactic| tune_price $[(cap := $c)]? $a:tuneArgs) => eval a true c

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.RawVac.Band
