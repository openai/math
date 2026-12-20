module
public import OAI.NumberTheory.EllipticRank.Low.Render

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

def Sends {G L} (_ : Tune G L) (P Q : Prop) := P → Q

theorem Sends.atHigh {G L} (t : Tune G L) {P Q : Prop} (p : P) (s : Sends t P Q) : Q := s p

end OAI.NumberTheory.EllipticRank.Low
end
end

/-!
## Relay inference tactic

Follows RC `legal` automation in spirit and parts of implementation
(rule attributes, local rules).
-/

public meta section
namespace OAI.NumberTheory.EllipticRank.Low.RelayAuto
open Lean Meta Elab Tactic

initialize registerTraceClass `Low.relate

abbrev Key := Name × Name

def left? (e : Expr) : Option (Name × Expr) := do
  let n ← e.getAppFn.constName?
  if n == ``Portal.Gentle then
    return (n, ← e.getAppArgs[6]?)
  if [``Portal, ``Portal.Matches, ``Portal.Maps, ``Tune.Span, ``Tune.Fix, ``Sends].contains n then
    let .app (.app _ l) _ := e | none
    return (n,l)
  none

/-- Distinguish multiplication by the unit, and distinguish numerals. -/
def ruleName? (l : Expr) : Option Name := do
  let k ← l.getAppFn.constName?
  if k == ``HMul.hMul then
    if let .app (.app _ a) _ := l then
      if a.getAppFn.isConstOf ``OAI.NumberTheory.RankCircuits.Square.Chassis.unit then
        return k ++ `unit
  if k == ``OfNat.ofNat then
    if let .app (.app _ (.lit (.natVal i))) _ := l then
      return Name.num k i
  return k

def key? (e : Expr) : Option Key := do
  let (n,l) ← left? (e.getForallBody.consumeMData)
  return (n, ← ruleName? l)

abbrev Rules := PersistentHashMap Key (List (Name × Nat))

def insert (s : Rules) (r : Key × Name × Nat) : Rules :=
  let (k,n,p) := r
  let (a,b) := ((s.find? k).getD []).span (fun x => x.2 > p)
  s.insert k (a ++ ((n,p)::b))

initialize ext : SimpleScopedEnvExtension (Key × Name × Nat) Rules ←
  registerSimpleScopedEnvExtension { initial := {}, addEntry := insert }

initialize registerBuiltinAttribute {
  name := `relay
  descr := "rule for Portal relation inference"
  add := fun n stx k => do
    ensureAttrDeclIsPublic `relay n k
    let some key := key? (← getConstInfo n).type |
      throwError "expected paired rule with recognizable fixed left head"
    let p ← Attribute.Builtin.getPrio stx
    ext.add (key,n,p) k
}

def applyRule? (g : MVarId) (goal f : Expr) : MetaM (Option (List MVarId)) := do
  let save ← saveState
  let (xs,_,r) ← forallMetaTelescope (← inferType f)
  if !(← isDefEq r goal) then
    save.restore
    return none
  let pr := mkAppN f xs
  if !(← g.checkedAssign pr) then
    save.restore
    return none
  trace[Low.relate] "rule {f}"
  return some (xs.toList.map Expr.mvarId!)

def useLocal? (g : MVarId) (goal : Expr) : MetaM (Option (List MVarId)) := do
  let n? := goal.getAppFn.constName?
  for d in (← getLCtx) do
    unless d.isImplementationDetail do
      if n? == d.type.getForallBody.getAppFn.constName? then
        if let some gs ← withReducible (applyRule? g goal d.toExpr) then return some gs
  return none

/-- Match at left, allowing unfolding a few definitions. -/
def choose? (g : MVarId) (goal : Expr) (n : Name) (lhs : Expr) :
    MetaM (Option (List MVarId)) := do
  let db := ext.getState (← getEnv)
  let mut e := lhs
  for _ in [:10] do
    e := e.consumeMData.headBeta
    if let some name := ruleName? e then
      trace[Low.relate] "try key {name}"
      for (f,_) in (db.find? (n,name)).getD [] do
        if let some gs ← applyRule? g goal (← mkConstWithFreshMVarLevels f) then return some gs
    if let some e' ← unfoldDefinition? e then e := e'
    else
      let e' ← whnfCore e
      if e == e' then break
      e := e'
  return none

partial def solve (g : MVarId) : MetaM (List MVarId) := withIncRecDepth do
  if ← g.isAssigned then return []
  let goal ← instantiateMVars (← g.getType)
  let some (n,lhs) := left? goal | return [g]
  withTraceNode `Low.relate (fun _ => return m!"goal {goal}") do
    if let some gs ← useLocal? g goal then
      return (← gs.mapM solve).flatten
    if let some gs ← choose? g goal n lhs then
      return (← gs.mapM solve).flatten
    throwError "could not solve portal relation goal:{indentExpr goal}"

/-- Infer portal matches/maps/masses by syntax-directed rules.
May leave side goals, for example moderateness of parameters. -/
elab "relates" : tactic => withMainContext do
  let g ← getMainGoal
  let gs ← solve g
  let gs ← gs.filterM (fun v => return !(← v.isAssigned))
  for v in gs do v.setKind .syntheticOpaque
  replaceMainGoal gs

/-- Transfer the given proof using `Sends` rules. -/
macro "ferry " t:term " using " p:term : tactic =>
  `(tactic| (refine Sends.atHigh $t $p ?_; relates))
