module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget
public import OAI.MathematicalPhysics.VacuumCollapse.Attributes

/-!
# `charge`: structural estimate propagation

Apply structural lemmas to estimate goals. There may be **adjustable** parameters:
e.g., an operator need not be constructed with the given order, as long as its
order is at most the given one. We infer costs (losses, size parameters, orders)
when possible, leaving any nontrivial inequalities for other tactics like `price`.

## Miniature example (using operators)

Suppose we have lemmas

```
attribute [charge_adjust] Good.adjust
/- Good b A m T → A ≲[b] B → m ≤ n → Good b B n T -/
attribute [charge_rule] Good.add Good.mul
/- Good b A m T → Good b A m S → Good b A m (T + S) -/
/- Good b A m T → Good b B n S → Good b (A * B) (m + n) (T ⊚ S) -/
```

Then

```
example (t : Good b A m T) (s : Good b B n S) :
    Good b (max |A| |B| * B) (max m n + n) ((T + S) ⊚ S) := by
  charge [t, s]
```

With any other desired costs in the goal, it will leave the inequalities.
Note the rule for add with the *same* costs throughout.

## Usage

* `charge` or `charge [h, k, ...]`. Explicit hints (local hypotheses, declarations,
  or terms) are used as rules of highest priority. Simple identifiers behave
  like in `apply` (don't need `@`), terms should elaborate stand-alone (including
  synthesizing instances), `_` holes possible (abstracted like `simp`).
  Other local hypotheses **not** used automatically!
* Outputs any remaining subgoals (in particular, any cost inequalities not
  discharged reflexively or during cost inference), like nested `apply`.
  Try e.g. `charge [h] <;> price`.
* Config options before hints: `-rules` disables registered rules (not adjustments);
  `-relax` matches exactly; `-inferCosts`, `-introHyps`, `(maxDepth := ...)`.
* May solve for metavariables along the way; use *assignable* holes like after
  `apply Exists.intro` (not synthetic opaque like `?_`).
* Meta API here under namespace `ADS.RM.Charge`: `solve` uses a
  `Context`, e.g. from `mkContext`.

## Rules and matching

* User goal directed; depth first with no backtracking. First matching rule
  wins. Recurse on its premises (proof goals); for instance premises, try to
  synthesize. Introduces leading binders as needed (new hypotheses are used as
  additional hints). Retries unsolved leaves if their types change.
* `@[charge_rule]` (optional priority like `[charge_rule low]`).
  Tries hints in order, then registered lemmas in priority order
  (ties: newer first). **Design for unambiguous matches which always
  decrease complexity**; don't tag arbitrary lemmas. Use hints for conversions
  between predicates where necessary (e.g., `charge [h.toFoo]`).
* Rule conclusion and goal must have identical predicate (head constant,
  e.g. `Good`). Further, one predicate argument is used as **key**, with
  stricter matching: if head constant or local in the rule, must have
  identical head in the goal. Default key: last nonadjustable argument.
  Set with e.g. `attribute [charge_key 1] Foo` (second-to-last, all arguments
  count). Key comparison skips lambdas, beta and metadata; not even
  unfolding local let's.
* Tag predicate synonyms with `@[charge_unfold]`; unfolded at the predicate
  head only. No other predicate unfolding (besides beta). Prefer direct use
  of the predicate. Have syntactically visible leading forall binders.
* All nonadjustable arguments (including key) unified in order
  (approximate, instances transparency).
* Adjustable slots: designate a single `@[charge_adjust]` lemma for the predicate,
  shape like `Good.adjust` above. First non-instance proof argument must be
  the stronger estimate, weaker estimate as conclusion. Estimates differ in
  the adjustable positions only (use fresh variables). No type dependencies on
  those positions in the predicate. May require contracts as usual.
* Matching adjustable slots: after unification of nonadjustable ones, parameters
  that are standalone fresh variables in the conclusion unify with the goal's.
  Any actual mismatch of the rest causes the adjustment lemma to be inserted
  around the rule.
* Be consistent with adjustments/key/unfold throughout; prefer setting these
  globally, in particular any synonym before rules use it. Use public names
  with global/scoped attributes.

## Cost inference and limitations

* Design costs as upper bounds, not exact values. Reserved goals
  `x ≤ y`, `x ≲ y`, `x ≲[b] y`: hints and registered rules **not** used there.
  Instead tries reflexivity and infers RHS metavariables. Supported:
  literal `≤` on naturals, integers, reals; hyperreal bounds above.
* Heuristic: for each bare metavariable on right, take join (max;
  max of absolute values for hyperreal bounds) of all left sides if they
  are determined and don't need variables out of scope of this metavariable.
  Repeats. For instance, a rule for a finite sum should use uniform cost;
  to infer this cost, the bounds should not depend on the index.
* Meant for modest trees of structural rules. Not proof search or DAG sharing!
  Like with `apply`, prefer to avoid tricky dependent / higher order unification
  and scoping of metavariables. Unsolved goals can be due to missing contracts.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Charge

set_option autoImplicit false

public section

open Ultra

/-! ## Upper bound certificates for the cost inferrer -/

structure Kit {α : Type} (R : α → α → Prop) (join : α → α → α) : Prop where
  refl (x : α) : R x x
  left (x a b : α) : R x a → R x (join a b)
  right (x a b : α) : R x b → R x (join a b)

private theorem ordKit (α : Type) [LinearOrder α] : Kit (α := α) (· ≤ ·) (max · ·) :=
  ⟨le_refl,
    fun _ a b h => h.trans (le_max_left a b), fun _ a b h => h.trans (le_max_right a b)⟩

theorem natKit : Kit (α := ℕ) (· ≤ ·) (max · ·) := ordKit _
theorem intKit : Kit (α := ℤ) (· ≤ ·) (max · ·) := ordKit _
theorem realKit : Kit (α := ℝ) (· ≤ ·) (max · ·) := ordKit _

theorem boundKit : Kit Bound (fun a b => max |a| |b|) :=
  ⟨Bound.refl,
    fun _ _ _ h => h.trans (.of_abs_le (.of_forall ((le_max_left ..).trans (le_abs_self _)))),
    fun _ _ _ h => h.trans (.of_abs_le (.of_forall ((le_max_right ..).trans (le_abs_self _))))⟩

theorem budgetKit (b : Budget) : Kit b.Bound (fun a c => max |a| |c|) :=
  ⟨Budget.Bound.refl, fun _ _ _ h => h.trans (b.of_bound (boundKit.left _ _ _ .rfl)),
    fun _ _ _ h => h.trans (b.of_bound (boundKit.right _ _ _ .rfl))⟩

meta section

open Lean Meta

initialize registerTraceClass `OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Charge
initialize registerTraceClass `OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Charge.unify

/-! ## Rule database -/

/-- Key for shallow head discrimination. Under lambdas, reducing beta/metadata,
not unfolding definitions or local let's. A missing key in a rule is a wildcard. -/
inductive Head where
  | const (name : Name)
  | fvar (id : FVarId)
  deriving BEq, Inhabited

structure Shape where
  pred : Name
  keys : Array (Option Head)
  deriving Inhabited

/-- Adjustment lemma for a predicate. `positions` are the adjustable slots in predicate
applications (counting all arguments, even instances). `source` is the position of the
strict estimate in the lemma telescope. -/
structure Adjust where
  decl : Name
  positions : Array Nat
  source : Nat
  arity : Nat
  deriving Inhabited

structure Rule where
  decl : Name
  shape : Shape
  priority : Nat
  deriving Inhabited

structure Group where
  rules : List Rule := []
  adjust? : Option Adjust := none
  /-- Key position override (counting from the end). -/
  key? : Option Nat := none
  /-- Predicate alias (thus mutually exclusive with rules, etc.). -/
  unfold : Bool := false
  deriving Inhabited

structure Database where
  groups : PHashMap Name Group := {}
  deriving Inhabited

def Database.get (db : Database) (pred : Name) : Group :=
  db.groups.findD pred {}

inductive Entry where
  | rule (r : Rule)
  | adjust (a : Adjust)
  | key (n : Nat)
  | unfold
  deriving Inhabited

def insertRule (r : Rule) (rs : List Rule) : List Rule :=
  let (before, after) := rs.span (fun s => s.priority > r.priority)
  before ++ r :: after

def Group.insert (g : Group) : Entry → Group
  | .rule r =>
    { g with rules := insertRule r g.rules }
  | .adjust a => { g with adjust? := some a }
  | .key n => { g with key? := some n }
  | .unfold => { g with unfold := true }

initialize ext : SimpleScopedEnvExtension (Name × Entry) Database ←
  registerSimpleScopedEnvExtension {
    initial := {}
    addEntry := fun db (pred, e) =>
      { groups := db.groups.insert pred ((db.get pred).insert e) }
  }

def getDatabase : MetaM Database :=
  return ext.getState (← getEnv)

/-! ### Indexing -/

partial def peel (e : Expr) : Expr :=
  let e := e.consumeMData
  let f := e.getAppFn
  if f.isMData then peel (mkAppN f.consumeMData e.getAppArgs)
  else if e.isApp && f.isLambda then peel e.headBeta
  else e

partial def head? (e : Expr) : Option Head :=
  let e := peel e
  if e.isLambda then head? e.bindingBody!
  else match e.getAppFn with
    | .const n _ => some (.const n)
    | .fvar id => some (.fvar id)
    | _ => none

structure PredApp where
  pred : Name
  levels : List Level
  args : Array Expr
  deriving Inhabited

def PredApp.shape (t : PredApp) : Shape :=
  { pred := t.pred, keys := t.args.map head? }

partial def Database.pred? (db : Database) (e : Expr) : MetaM (Option PredApp) :=
  withIncRecDepth do
    let e := peel e
    let .const pred levels := e.getAppFn | return none
    if (db.get pred).unfold then
      if let some e ← unfoldDefinition? e (ignoreTransparency := true) then
        return ← db.pred? e
    return some { pred, levels, args := e.getAppArgs }

partial def spine (type : Expr) : Expr :=
  let t := peel type
  if t.isForall then t.updateForallE! t.bindingDomain! (spine t.bindingBody!) else t

def Database.shape? (db : Database) (type : Expr) : MetaM (Option Shape) := do
  let (_, _, conclusion) ← forallMetaTelescope (spine type)
  return (← db.pred? conclusion).map (·.shape)

/-! ### Registration -/

def checkIndependent (pred : Name) (arity : Nat) (positions : Array Nat) : MetaM Unit := do
  forallBoundedTelescope (← getConstInfo pred).type (some arity) fun ys _ => do
    unless ys.size == arity do throwError "charge_adjust: cannot check predicate telescope"
    for y in ys do
      let type ← inferType y
      for i in positions do
        if type.containsFVar ys[i]!.fvarId! then
          throwError "charge_adjust: dependency on adjustable parameter {ys[i]!}"

def Database.checkAdjust (db : Database) (decl : Name) : MetaM (Name × Adjust) := do
  forallTelescope (spine (← getConstInfo decl).type) fun xs conclusion => do
    unless ← isProp conclusion do throwError "charge_adjust: expected lemma"
    let some t ← db.pred? conclusion | throwError "charge_adjust: expected predicate"
    let some source ← xs.findIdxM? (fun x => do
          let d ← x.fvarId!.getDecl
          return !d.binderInfo.isInstImplicit && (← isProp d.type))
      | throwError "charge_adjust: expected hypothesis"
    let some s ← db.pred? (← inferType xs[source]!)
      | throwError "charge_adjust: expected predicate in first hypothesis"
    unless s.pred == t.pred && s.args.size == t.args.size do
      throwError "charge_adjust: expected same predicate"
    let positions ← withImplicit <| (Array.range t.args.size).filterM
      (fun i => do
        let x := s.args[i]!
        let y := t.args[i]!
        unless ← isDefEq (← inferType x) (← inferType y) do
          throwError "charge_adjust: type mismatch for {x}, {y}"
        return !(← isDefEq x y))
    if positions.isEmpty then throwError "charge_adjust: no adjustable positions"
    checkIndependent t.pred t.args.size positions
    return (t.pred, { decl, positions, source, arity := t.args.size })

scoped syntax (name := charge_adjust) &"charge_adjust" (ppSpace (prio <|> ident))? : attr
attribute [macro charge_adjust] Attributes.qualified

initialize registerBuiltinAttribute {
  name := ``charge_adjust
  descr := "adjustment lemma for charge"
  add := fun decl stx kind => MetaM.run' do
    Attribute.Builtin.ensureNoArgs stx
    let (pred, a) ← (← getDatabase).checkAdjust decl
    ext.add (pred, .adjust a) kind
}

scoped syntax (name := charge_rule) &"charge_rule" (ppSpace (prio <|> ident))? : attr
attribute [macro charge_rule] Attributes.qualified

initialize registerBuiltinAttribute {
  name := ``charge_rule
  descr := "structural lemma for charge"
  add := fun decl stx kind => MetaM.run' do
    let priority ← Attribute.Builtin.getPrio stx
    let type := (← getConstInfo decl).type
    unless ← isProp type do throwError "charge_rule: expected lemma"
    let some shape ← (← getDatabase).shape? type
      | throwError "charge_rule: expected predicate"
    ext.add (shape.pred, .rule { decl, shape, priority }) kind
}

scoped syntax (name := charge_key) &"charge_key" (ppSpace (prio <|> ident))? : attr
attribute [macro charge_key] Attributes.qualified

initialize registerBuiltinAttribute {
  name := ``charge_key
  descr := "key argument (0-based index from end) for charge"
  add := fun pred stx kind => do
    if stx[1].isNone then throwError "charge_key: expected position"
    ext.add (pred, .key (← Attribute.Builtin.getPrio stx)) kind
}

scoped syntax (name := charge_unfold) &"charge_unfold" (ppSpace (prio <|> ident))? : attr
attribute [macro charge_unfold] Attributes.qualified

initialize registerBuiltinAttribute {
  name := ``charge_unfold
  descr := "predicate synonym for charge"
  add := fun pred stx kind => do
    Attribute.Builtin.ensureNoArgs stx
    ext.add (pred, .unfold) kind
}

/-! ## Hints and context -/

structure Hint where
  /-- Abstracted over any universe and term holes in a hint. -/
  proof : Expr
  levelParams : Array Name := #[]
  shape : Shape
  deriving Inhabited

def Hint.fresh (h : Hint) : MetaM Expr := do
  if h.levelParams.isEmpty then return h.proof
  let us ← h.levelParams.mapM fun _ => mkFreshLevelMVar
  return h.proof.instantiateLevelParamsArray h.levelParams us

def Database.mkHint? (db : Database) (proof : Expr)
    (levelParams : Array Name := #[]) : MetaM (Option Hint) := do
  let type ← instantiateMVars (← inferType proof)
  let some shape ← db.shape? type | return none
  return some { proof, levelParams, shape }

def Database.mkHint (db : Database) (proof : Expr)
    (levelParams : Array Name := #[]) : MetaM Hint := do
  let some h ← db.mkHint? proof levelParams | throwError "charge: expected predicate"
  return h

open Elab Tactic in
/-- Elaborate a hint; like `apply`, simple identifiers omit implicits. -/
def Database.elabHint (db : Database) (stx : Term) : TacticM Hint :=
  withRef stx do
    let r ← runTermElab <| withNewMCtxDepth <|
      Term.withoutModifyingElabMetaStateWithInfo do
        let id? ← if stx.raw.isIdent then Term.resolveId? stx (withInfo := true) else pure none
        let e ← id?.getDM (Term.elabTerm stx none)
        Term.synthesizeSyntheticMVarsNoPostponing
        let e ← instantiateMVars e
        unless ← isProof e do throwError "charge: expected lemma"
        abstractMVars e
    db.mkHint r.expr r.paramNames

structure Config where
  /-- Use globally (and locally) registered rules? When false, only adjustment
  is still run on hints. -/
  rules : Bool := true
  /-- Use adjustment lemmas to allow relaxed matching? -/
  relax : Bool := true
  /-- Infer cost metavariables from side conditions? -/
  inferCosts : Bool := true
  /-- Add hypotheses encountered during introductions as low-priority hints? -/
  introHyps : Bool := true
  /-- Maximum structural recursion depth. -/
  maxDepth : Nat := 40
  deriving Inhabited

structure Context where
  db : Database
  hints : Array Hint := #[]
  config : Config := {}
  deriving Inhabited

open Elab Tactic in
def mkContext (hints : Array Term) (config : Config := {}) : TacticM Context := do
  let db ← getDatabase
  return { db, hints := ← hints.mapM db.elabHint, config }

def Context.addHint (ctx : Context) (proof : Expr) : MetaM Context := do
  return { ctx with hints := ctx.hints.push (← ctx.db.mkHint proof) }

/-! ## Matching -/

def Context.group (ctx : Context) (t : PredApp) : MetaM Group := do
  let env ← getEnv
  let g := ctx.db.get t.pred
  return { g with adjust? := g.adjust?.filter fun a => a.arity == t.args.size && env.contains a.decl }

def Group.positions (g : Group) : Array Nat :=
  match g.adjust? with
  | some a => a.positions
  | none => #[]

def Group.keyIndex? (g : Group) (t : PredApp) : Option Nat :=
  if let some n := g.key? then
    if t.args.size ≤ n then none else some (t.args.size - n - 1)
  else
    ((Array.range t.args.size).reverse).find? fun i => !g.positions.contains i

/-- Is the term a lone metavariable, up to beta/eta? -/
partial def single? (e : Expr) (n : Nat := 0) : Option MVarId := do
  let e := peel e
  if e.isLambda then return ← single? e.bindingBody! (n + 1)
  let .mvar id := e.getAppFn | none
  let args := e.getAppRevArgs
  if args.size != n then none
  else if (Array.range n).all (fun i => peel args[i]! == .bvar i) then some id
  else none

/-- Unify an estimate pattern against a goal. `skip` positions must be
non-dependent (checked at registration). -/
def unify (pattern tgt : PredApp) (skip : Array Nat := #[]) : MetaM Bool := do
  unless pattern.pred == tgt.pred && pattern.args.size == tgt.args.size do return false
  for u in pattern.levels, v in tgt.levels do
    unless ← isLevelDefEq u v do return false
  for i in [:pattern.args.size] do
    unless skip.contains i do
      let a := pattern.args[i]!
      let b := tgt.args[i]!
      unless ← isDefEq a b do
        trace[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Charge.unify] "arg {i}: {a} ≟ {b}"
        return false
  return true

/-- After unifying rigid slots (`unify` above), forward targets in free adjustable
slots as well. This is a heuristic: we test for a bare metavariable created since `start`. -/
def passFree (start : Nat) (pattern tgt : PredApp) (positions : Array Nat) : MetaM Unit := do
  for i in positions do
    let a ← instantiateMVars pattern.args[i]!
    let some g := single? a | continue
    if (← g.getDecl).index < start then continue
    discard <| isDefEq (.mvar g) tgt.args[i]!

/-- Quick-ish, nonassigning defeq. -/
def same (a b : Expr) : MetaM Bool :=
  withReducible <| withNewMCtxDepth <| isDefEqGuarded a b

structure Premise where
  goal : MVarId
  isInst : Bool := false
  deriving Inhabited

structure Step where
  proof : Expr
  target : PredApp
  premises : Array Premise
  deriving Inhabited

def Database.instantiate? (db : Database) (fn : Expr) : MetaM (Option Step) := do
  let type ← instantiateMVars (← inferType fn)
  let (xs, bis, goal) ← forallMetaTelescope (spine type)
  let some t ← db.pred? goal | return none
  let premises := xs.zipIdx.map fun (x, i) => { goal := x.mvarId!, isInst := bis[i]!.isInstImplicit }
  return some { proof := mkAppN fn xs, target := t, premises }

/-- Assign a term after its type has been unified with the goal. -/
def assign (g : MVarId) (proof : Expr) : MetaM Bool := do
  if ← g.isAssignedOrDelayedAssigned then return false
  g.checkedAssign (← instantiateMVars proof)

/-- If any loosened slots are actually needed, insert the adjustment lemma. -/
def Database.wrap? (db : Database) (ad : Adjust) (r : Step) (t : PredApp) :
    MetaM (Option Step) := do
  if ← ad.positions.allM (fun i => same r.target.args[i]! t.args[i]!) then return some r
  let some w ← db.instantiate? (← mkConstWithFreshMVarLevels ad.decl) | return none
  unless ← unify w.target t do return none
  let some source := w.premises[ad.source]? | return none
  let some s ← db.pred? (← instantiateMVars (← source.goal.getType)) | return none
  unless ← unify s r.target do return none
  unless ← assign source.goal r.proof do return none
  return some { w with premises := r.premises ++ w.premises }

@[inline]
def orRestore? {α : Type} (k : MetaM (Option α)) : MetaM (Option α) := do
  let s ← saveState
  if let some a ← k then return some a
  s.restore
  return none

def Context.tryLemma? (ctx : Context) (adj : Option Adjust)
    (g : MVarId) (t : PredApp) (lemmaExpr : MetaM Expr) : MetaM (Option (Array Premise)) :=
  orRestore? do
    let start := (← getMCtx).mvarCounter
    let e ← lemmaExpr
    trace[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Charge.unify] "trying {e}"
    let some r ← ctx.db.instantiate? e | return none
    let result? ← approxDefEq do
      if let some a := adj then
        unless ← unify r.target t a.positions do return none
        passFree start r.target t a.positions
        ctx.db.wrap? a r t
      else
        unless ← unify r.target t do return none
        return some r
    let some w := result? | return none
    unless ← assign g w.proof do return none
    trace[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Charge] "applied {e}"
    return some w.premises

/-- Find and apply the first matching rule. -/
def Context.step? (ctx : Context) (g : MVarId) (t : PredApp) : MetaM (Option (Array Premise)) := do
  let grp ← ctx.group t
  let keyIndex? := grp.keyIndex? t
  let key := keyIndex?.bind fun i => head? t.args[i]!
  let ok := fun (shape : Shape) =>
    shape.pred == t.pred && shape.keys.size == t.args.size && Id.run do
      if let some i := keyIndex? then
        return shape.keys[i]!.isNone || shape.keys[i]! == key
      else return true
  let adj := if ctx.config.relax then grp.adjust? else none
  for h in ctx.hints do
    if ok h.shape then
      if let some ps ← ctx.tryLemma? adj g t h.fresh then return some ps

  if ctx.config.rules then
    let env ← getEnv
    for r in grp.rules do
      if ok r.shape && env.contains r.decl then
        if let some ps ← ctx.tryLemma? adj g t (mkConstWithFreshMVarLevels r.decl) then
          return some ps
  return none

/-! ## Structural recursion

Depth-first, retrying leaves when more is inferred.
-/

structure Job extends Premise where
  ctx : Context
  depth : Nat := 0
  last? : Option Expr := none
  deriving Inhabited

def isCost (pred : Name) : Bool :=
  pred == ``LE.le || pred == ``Bound || pred == ``Budget.Bound

def Job.step? (j : Job) (type : Expr) : MetaM (Option (Array Job)) := do
  let g := j.goal
  if j.isInst then
    let m ← instantiateMVars (.mvar g)
    -- May have become a metavariable application after unification under binders.
    unless (peel m).getAppFn.isMVar do return some #[]
    let .some inst ← trySynthInstance type | return none
    unless ← approxDefEq (isDefEq m inst) do return none
    return some #[]
  if ← g.isAssignedOrDelayedAssigned then return some #[]
  unless ← isProp type do return none
  let n := (spine type).getNumHeadForalls
  if n > 0 then
    let (xs, g') ← g.introN n
    let mut ctx := j.ctx
    if ctx.config.introHyps then
      let hints ← g'.withContext <| xs.filterMapM fun x => do
        unless ← isProp (← x.getType) do return none
        j.ctx.db.mkHint? (.fvar x)
      ctx := { ctx with hints := ctx.hints ++ hints }
    return some #[{ goal := g', ctx, depth := j.depth }]
  let some t ← j.ctx.db.pred? type | return none
  if isCost t.pred then return none
  trace[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Charge] "goal {type}"
  let some ps ← j.ctx.step? g t | return none

  if j.depth >= j.ctx.config.maxDepth then
    throwError "charge: step limit; check that rules ensure structural progress at {type}"
  let ps := ps.filter (·.isInst) ++ ps.filter (!·.isInst)
  return some (ps.map fun p => { p with ctx := j.ctx, depth := j.depth + 1 })

/-- Structural saturation. -/
def runJobs (jobs : Array Job) : MetaM (Array Job) := do
  let mut curr := jobs
  repeat
    let mut progress := false
    let mut next := #[]
    let mut todo := curr.toList
    while true do
      checkSystem "charge"
      let j :: js := todo | break
      todo := js
      if !j.isInst && (← j.goal.isAssignedOrDelayedAssigned) then continue
      let type ← instantiateMVars (← j.goal.getType)
      if some type == j.last? then
        next := next.push j
        continue
      match ← j.goal.withContext <| j.step? type with
      | none => next := next.push { j with last? := some type }
      | some jobs =>
        progress := true
        todo := jobs.toList ++ todo
    curr := next
    if !progress then break
  return curr

/-! ## Cost metavariable inference

After running the structural matcher, detect remaining leaves of recognized
cost-inequality types. Discharge reflexivity; infer bare RHS metavariables using
all available lower bounds (when these are concrete enough). The latter step
commits to a witness, a binary join tree; it also proves the lower bounds.
-/

structure Cost where
  goal : MVarId
  lhs : Expr
  rhs : Expr
  type : Expr
  rel : Expr
  /-- Closed join function from one of our Kit instances. -/
  join : Expr
  /-- Certificate: Kit rel join -/
  kit : Expr
  deriving Inhabited

private def kit? (rel : Expr) : Option Expr :=
  if rel.isConstOf ``Bound then
    some (mkConst ``boundKit)
  else if rel.isAppOfArity ``Budget.Bound 1 then
    some (mkApp (mkConst ``budgetKit) rel.appArg!)
  else if rel.isAppOfArity ``LE.le 2 then
    match (peel rel.appFn!.appArg!).constName? with
    | some ``Nat => some (mkConst ``natKit)
    | some ``Int => some (mkConst ``intKit)
    | some ``Real => some (mkConst ``realKit)
    | _ => none
  else none

def cost? (goal : MVarId) : MetaM (Option Cost) := do
  let .app (.app rel lhs) rhs := peel (← instantiateMVars (← goal.getType)) | return none
  let some kit := kit? rel | return none
  let args := (← inferType kit).getAppArgs
  unless ← withNewMCtxDepth (isDefEqGuarded args[1]! rel) do return none
  return some { goal, lhs, rhs, type := args[0]!, rel := args[1]!, join := args[2]!, kit }

def Cost.useKit (c : Cost) (name : Name) : Expr :=
  mkAppN (mkConst name) #[c.type, c.rel, c.join, c.kit, c.lhs]

inductive Tree where
  | leaf (val : Expr)
  | fork (val : Expr) (mid : Nat) (left right : Tree)
  deriving Inhabited

def Tree.val : Tree → Expr
  | .leaf v | .fork v .. => v

partial def mkTree (join : Expr) (xs : Array Expr) (lo hi : Nat) : Tree :=
  if hi ≤ lo + 1 then .leaf xs[lo]!
  else
    let mid := (lo + hi) / 2
    let l := mkTree join xs lo mid
    let r := mkTree join xs mid hi
    .fork (join.beta #[l.val, r.val]) mid l r

def Cost.proof (c : Cost) (i : Nat) : Tree → Expr
  | .leaf _ => c.useKit ``Kit.refl
  | .fork _ mid l r =>
    if i < mid then mkApp3 (c.useKit ``Kit.left) l.val r.val (c.proof i l)
    else mkApp3 (c.useKit ``Kit.right) l.val r.val (c.proof i r)

def inferCost (id : MVarId) (cs : Array Cost) : MetaM Bool := id.withContext do
  let some first := cs[0]? | return false
  if ← id.isAssignedOrDelayedAssigned then return false
  let lctx ← getLCtx
  let mut seen : Std.HashMap Expr Nat := {}
  let mut xs := #[]
  let mut indices := #[]
  for c in cs do
    unless c.join == first.join do return false
    -- Move lhs into metavariable's context, tree back to all constraints.
    unless lctx.isSubPrefixOf (← c.goal.getDecl).lctx do return false
    let x := (← Core.betaReduce (← instantiateMVars c.lhs)).eta
    if x.hasExprMVar then return false
    if x.hasFVar && (x.find? fun e => e.isFVar && !lctx.containsFVar e).isSome then return false
    if let some i := seen[x]? then
      indices := indices.push i
    else
      indices := indices.push xs.size
      seen := seen.insert x xs.size
      xs := xs.push x
  let tree := mkTree first.join xs 0 xs.size
  trace[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Charge] "trying cost {mkMVar id} := {tree.val}"
  unless ← isDefEqGuarded (.mvar id) tree.val do return false
  unless ← id.isAssigned do return false
  for c in cs, i in indices do
    discard <| c.goal.withContext (assign c.goal (c.proof i tree))
  return true

def doCosts (jobs : Array Job) : MetaM Bool := do
  let mut progress := false
  let mut order := #[]
  let mut bucket : Std.HashMap MVarId (Array Cost) := {}
  for j in jobs do
    let g := j.goal
    if ← g.isAssignedOrDelayedAssigned then continue
    let some c ← g.withContext (cost? g) | continue
    if ← g.withContext (same c.lhs c.rhs) then
      if ← g.withContext (assign g (c.useKit ``Kit.refl)) then
        progress := true
        continue
    if j.ctx.config.inferCosts then
      if let some id := single? c.rhs then
        if !bucket.contains id then order := order.push id
        bucket := bucket.alter id (fun cs => some ((cs.getD #[]).push c))
  for id in order do
    if ← inferCost id bucket[id]! then progress := true
  return progress

def run (jobs : Array Job) : MetaM (Array Job) :=
  withImplicit do
    let mut js := jobs
    repeat
      js ← runJobs js
      unless ← doCosts js do break
    return js

/-! ## Collecting remaining goals and tactic -/

/-- Leaves in traversal order, plus any extra metavariables appearing in the
proofs or goal types (e.g., unification can create new metavariables).
Keep proof leaves in front and deduplicate them where possible. -/
def collectGoals (roots : Array MVarId) (start : Nat) (jobs : Array Job) :
    MetaM (List MVarId) := do
  let mut all := jobs.map (·.goal)
  for g in roots do
    all := all ++ (← getMVarsNoDelayed (.mvar g))
    all := all ++ (← getMVarsNoDelayed (← g.getType))
  let mut seen : Std.HashSet MVarId := {}
  let mut byType : Std.HashMap Expr MVarId := {}
  let mut proofs := #[]
  let mut others := #[]
  for g in all do
    if seen.contains g then continue
    seen := seen.insert g
    if ← g.isAssignedOrDelayedAssigned then continue
    let d ← g.getDecl
    if d.index < start && !roots.contains g then continue
    let t ← instantiateMVars d.type
    if ← g.withContext (isProp t) then
      let t ← Core.betaReduce t
      if let some h := byType[t]? then
        if (← h.getDecl).lctx.isSubPrefixOf d.lctx then
          if ← g.withContext (assign g (.mvar h)) then continue
      byType := byType.insert t g
      proofs := proofs.push g
    else
      others := others.push g
  return (proofs ++ others).toList

/-- Apply charge to one or several goals, with shared hint set
(in scope in each goal) and configuration. Returns remaining goals. -/
def solve (ctx : Context) (goals : Array MVarId) : MetaM (List MVarId) :=
  withConfig (fun _ => {}) do
    let start := (← getMCtx).mvarCounter
    let jobs ← run (goals.map fun goal => { goal, ctx })
    collectGoals goals start jobs

open Elab Tactic

declare_config_elab elabConfig Config

/-- Try structural estimate rules and infer upper bounds as needed. Any
unsolved subgoals remain as goals of the tactic (in particular, finish
off with your cost solver of choice). See module docstring. -/
scoped syntax (name := tactic) &"charge" Lean.Parser.Tactic.optConfig (" [" term,* "]")? : tactic

@[tactic tactic]
def evalCharge : Tactic
  | `(tactic| charge $cfg $[[$hints,*]]?) => withMainContext do
    let config ← elabConfig cfg
    let hints := hints.map (·.getElems) |>.getD #[]
    let ctx ← mkContext hints config
    let g ← getMainGoal
    let goals ← solve ctx #[g]
    if goals.contains g then throwError "charge made no progress"
    replaceMainGoal goals
  | _ => throwUnsupportedSyntax

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Charge
