module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast


open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

namespace HarmonicTransfer.EstimatePropagation

public section

variable (x y : ℝ)

theorem ofEq : x = y → x ≤ y := le_of_eq
theorem ofLt : x < y → x ≤ y := le_of_lt
theorem refl : x ≤ x := le_rfl

/-- A rule to pass from the left to the right side of an inequality.
Usage: `spend2 [EstimatePropagation.via h, ...]`. -/
theorem via {x y : ℝ} (h : x ≤ y) (a : ℝ) : y ≤ a → x ≤ a := h.trans

theorem viaLt {x y : ℝ} (h : x ≤ y) (a : ℝ) : y < a → x < a := lt_of_le_of_lt h

end

public meta section

open Lean Meta Elab Tactic

inductive Rel
  | le | lt | eq
  deriving BEq

/-- A real comparison. We require canonical order instances throughout. -/
structure Cmp where
  x : Expr
  y : Expr
  rel : Rel

def parse (e : Expr) : MetaM Cmp := do
  let some (α, c) := view? (← whnfHeadPred e fun t => return (view? t).isNone)
    | throwError "spend2: expected comparison, got{indentExpr e}"
  if α.hasMVar || !(← isDefEq α (mkConst ``Real)) then
    throwError "spend2: expected real comparison, got{indentExpr e}"
  return c
where
  view? (t : Expr) : Option (Expr × Cmp) := do
    if let some (α, x, y) := t.le? then return (α, ⟨x, y, .le⟩)
    if let some (α, x, y) := t.lt? then return (α, ⟨x, y, .lt⟩)
    if let some (α, x, y) := t.eq? then return (α, ⟨x, y, .eq⟩)
    none

/-! ## Rule registry

Coarse keys. Inspect a few symbols along *one* path down the expression,
plus a type symbol for norms. For `‖x+y‖` use "norm / add" and type;
for a difference also peek inside the second term (to allow many rules
on differences). Function-like objects are further distinguished by
type and head.
-/

inductive Sym where
  | const (n : Name)
  | proj (n : Name) (i : Nat)
  | var (v : FVarId)
  | lit (l : Literal)
  deriving BEq, Hashable

abbrev Key := List Sym × Option Sym

def head (e : Expr) : MetaM Expr := do
  whnfHeadPred e fun t => do
    if let some f := t.getAppFn.constName? then
      if let some p ← getProjectionFnInfo? f then
        return !p.fromClass
    return true

def symbol? (e : Expr) : Option Sym :=
  match e.getAppFn with
  | .const n _ => some (.const n)
  | .proj n i _ => some (.proj n i)
  | .fvar v => some (.var v)
  | .lit l => some (.lit l)
  | _ => none

def key (e : Expr) : MetaM Key := do
  let t ← head e
  let typ ←
    if t.isAppOfArity ``Norm.norm 3 then
      pure (symbol? (← head (t.getArg! 0)))
    else pure none
  return (← go 5 t, typ)
where
  go : Nat → Expr → MetaM (List Sym)
  | 0, _ => pure []
  | i+1, e => do
    let t ← head e
    let some k := symbol? t | return []
    if t.isAppOf ``DFunLike.coe && 5 ≤ t.getAppNumArgs then
      let some a := symbol? (← head (t.getArg! 0)) | return [k]
      return k :: a :: (← go i (t.getArg! 4))
    if (t.isAppOf ``Norm.norm || t.isAppOf ``Dist.dist || t.isAppOf ``Inv.inv ||
        t.isAppOf ``HSub.hSub) && t.isApp then
      return k :: (← go i t.appArg!)
    if t.isAppOfArity ``OfNat.ofNat 3 then
      return k :: (← go i (t.getArg! 1))
    return [k]

def ruleKey (type : Expr) : MetaM Key :=
  withReducible do
    let (_, _, body) ← forallMetaTelescope type
    key (← parse body).x

structure Entry where
  name : Name
  chain : Bool
  priority : Nat
  deriving Inhabited

abbrev Registry := Std.HashMap Key (Array Entry)

initialize registry : SimpleScopedEnvExtension (Key × Entry) Registry ←
  registerSimpleScopedEnvExtension {
    initial := ∅
    addEntry := fun m (k, r) => m.alter k fun rs => some ((rs.getD #[]).push r)
  }

/-- Register a lemma for `spend2`. Optional `↓`: continue on the RHS too. -/
syntax (name := spend_rule) &"spend_rule" (" ↓")? (ppSpace num)? : attr

initialize registerBuiltinAttribute {
  name := `spend_rule
  descr := "register an estimate for spend2"
  add := fun decl stx kind => do
    ensureAttrDeclIsPublic `spend_rule decl kind
    let `(attr| spend_rule $[↓%$chain]? $[$p:num]?) := stx | throwError "invalid spend_rule"
    let k ← MetaM.run' <| ruleKey (← getConstInfo decl).type
    if k.1.isEmpty then throwError "spend_rule: LHS must have a fixed head"
    let p := (p.map TSyntax.getNat).getD 1000
    registry.add (k, ⟨decl, chain.isSome, p⟩) kind
}

initialize registerTraceClass `OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.EstimatePropagation.search

/-! ## Matching -/

structure Rules where
  user : Array (Key × Expr)
  attrs : Registry

def getRules (user : Array Expr) : MetaM Rules := do
  let u ← user.mapM fun e => do
    let type ← instantiateMVars (← inferType e)
    if e.hasMVar || type.hasMVar then
      throwError "spend2: unresolved metavariable in rule{indentExpr e}"
    return (← ruleKey type, e)
  return ⟨u, registry.getState (← getEnv)⟩

def lookup (attrs : Registry) (k : Key) : Array Entry := Id.run do
  let mut rs := #[]
  for i in [:k.1.length+1] do
    let p := k.1.take i
    if let some es := attrs[((p, none) : Key)]? then rs := rs ++ es
    if k.2.isSome then
      if let some es := attrs[(p, k.2)]? then rs := rs ++ es
  return rs.qsort fun a b =>
    if a.priority != b.priority then a.priority > b.priority
    else if a.name == b.name then a.chain && !b.chain else a.name.lt b.name

structure Hit where
  rule : Expr
  chain : Bool
  args : Array Expr
  rhs : Expr
  rel : Rel

def findRule? (rules : Rules) (x : Expr) : MetaM (Option Hit) :=
  withReducible do
    let k ← key x
    for (p, e) in rules.user do
      if p.1.isPrefixOf k.1 && (p.2.isNone || p.2 == k.2) then
        if let some r ← matchRule e false then return some r
    for entry in lookup rules.attrs k do
      let e ← mkConstWithFreshMVarLevels entry.name
      if let some r ← matchRule e entry.chain then return some r
    return none
where
  matchRule (e : Expr) (chain : Bool) : MetaM (Option Hit) := do
    let (args, bis, type) ← forallMetaTelescope (← instantiateMVars (← inferType e))
    let cmp ← parse type
    unless ← isDefEq cmp.x x do return none
    for m in args, bi in bis do
      if bi.isInstImplicit && !(← m.mvarId!.isAssignedOrDelayedAssigned) then
        match ← trySynthInstance (← instantiateMVars (← inferType m)) with
        | .some v => unless ← isDefEq m v do return none
        | _ => return none
    return some ⟨e, chain, args, cmp.y, cmp.rel⟩

/-! ## Computing bounds

Input: a real expression, no metavariables.
Output: a real expression (no metavariables), and a proof, possibly with
metavariables of subgoals, that the input is at most the output.
-/

structure Bound where
  val : Expr
  proof : Expr
  deriving Inhabited

structure State where
  bounds : Std.HashMap Expr (Option Bound) := ∅
  holes : Std.HashMap Expr Expr := ∅
  goals : Array MVarId := #[]

abbrev M := StateRefT State MetaM

def sideGoal (rule target : Expr) : M Expr := do
  if target.hasMVar || !(← isProp target) then
    throwError "spend2: couldn't infer all arguments of rule {rule}"
  if let some m := (← get).holes[target]? then return m
  let m ← mkFreshExprSyntheticOpaqueMVar target
  modify fun s => { s with holes := s.holes.insert target m, goals := s.goals.push m.mvarId! }
  return m

partial def bound (rules : Rules) (x : Expr) : M Bound :=
  withIncRecDepth do
    if let some r := (← get).bounds[x]? then
      if let some b := r then return b
      throwError "spend2: cycle at{indentExpr x}"
    modify fun s => { s with bounds := s.bounds.insert x none }
    let b ← step
    modify fun s => { s with bounds := s.bounds.insert x (some b) }
    return b
where
  step : M Bound := do
    let some h ← findRule? rules x | return ⟨x, mkApp (mkConst ``refl) x⟩
    trace[OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.EstimatePropagation.search]
      "{h.rule} for {x}"
    -- Recurse on premises with an output variable, in argument order.
    let mut proofs : Std.HashMap Expr Expr := ∅
    for arg in h.args do
      unless ← arg.mvarId!.isAssignedOrDelayedAssigned do
        let target ← instantiateMVars (← arg.mvarId!.getType)
        if let some (α, l, r) := target.le? then
          if r.isMVar && !l.hasMVar && !α.hasMVar && (← isDefEq α (mkConst ``Real)) then
            let b ← bound rules l
            unless (← isDefEq r b.val) && !(← arg.mvarId!.isAssignedOrDelayedAssigned) do
              throwError "spend2: failed to assign result for {l}"
            proofs := proofs.insert arg b.proof
    -- Any remaining arguments must be (independent) propositions.
    let args ← h.args.mapM fun arg => do
      if ← arg.mvarId!.isAssignedOrDelayedAssigned then
        let e ← instantiateMVars arg
        if e.hasMVar then throwError "spend2: unresolved variable from {h.rule}"
        return e
      if let some p := proofs[arg]? then return p
      sideGoal h.rule (← instantiateMVars (← arg.mvarId!.getType))
    let y ← instantiateMVars h.rhs
    if y.hasMVar then throwError "spend2: unresolved bound from {h.rule}"
    let rule ← instantiateMVars h.rule
    if rule.hasMVar then throwError "spend2: unresolved universe from {rule}"
    let p := mkAppN rule args
    let p :=
      match h.rel with
      | .le => p
      | .lt => mkApp3 (mkConst ``ofLt) x y p
      | .eq => mkApp3 (mkConst ``ofEq) x y p
    if h.chain then
      let b ← bound rules y
      return ⟨b.val, mkApp5 (mkConst ``via) x y p b.val b.proof⟩
    return ⟨y, p⟩

/-- Compute an upper bound and return any side goals. Assumptions:
no metavariables (including in the local context), canonical order
instances, input of type `ℝ`. -/
def upper (x : Expr) (user : Array Expr := #[]) : MetaM (Bound × Array MVarId) := do
  let (b, s) ← (bound (← getRules user) x).run {}
  return (b, s.goals)

/-! ## Tactic -/

private def solve (target : Expr) (user : Array Expr) (leave : Bool) :
    MetaM (Expr × List MVarId) := do
  if target.hasMVar then throwError "spend2: metavariable in target"
  let ⟨x, y, rel⟩ ← parse target
  if rel == .eq then throwError "spend2: expected inequality"
  let (b, goals) ← upper x user
  if !leave && rel == .le && b.val == y then
    return (b.proof, goals.toList)
  let lt := rel == .lt
  let residual ← (if lt then mkLt else mkLe) b.val y
  let finish (p : Expr) :=
    mkApp5 (mkConst (if lt then ``viaLt else ``via)) x b.val b.proof y p
  if leave then
    let m ← mkFreshExprSyntheticOpaqueMVar residual
    return (finish m, m.mvarId! :: goals.toList)
  let p ← try TFast.prove residual catch ex =>
    throwError "spend2: couldn't close{indentExpr residual}\n{ex.toMessageData}"
  return (finish p, goals.toList)

def runTac (user : Array Syntax) (leave : Bool) : TacticM Unit :=
  withMainContext do
    let g ← getMainGoal
    let u ← user.mapM fun s => elabTermForApply s (mayPostpone := false)
    let (p, gs) ← solve (← instantiateMVars (← g.getType)) (← u.mapM instantiateMVars) leave
    if (← getMainGoal) != g || (← g.isAssignedOrDelayedAssigned) then
      throwError "spend2: unexpected goal change"
    unless ← g.checkedAssign p do throwError "spend2: assignment failed"
    replaceMainGoal gs

syntax &"spend2" (" [" term,* "]")? : tactic

/-- Like `spend2` but leave the final comparison as a goal (first goal). -/
syntax &"spend2?" (" [" term,* "]")? : tactic

elab_rules : tactic
  | `(tactic| spend2 $[[$u:term,*]]?) => runTac ((u.map (·.getElems.map (·.raw))).getD #[]) false
  | `(tactic| spend2? $[[$u:term,*]]?) => runTac ((u.map (·.getElems.map (·.raw))).getD #[]) true

end

end HarmonicTransfer.EstimatePropagation

end OAI.MathematicalPhysics.NavierStokes
