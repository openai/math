module
public meta import Lean

public meta section

namespace OAI.NumberTheory.EllipticRank.XDerive
open Lean Meta

partial def strip (e : Expr) : Expr :=
  let e' := e.headBeta.consumeMData
  if e == e' then e else strip e'

structure Key where
  cat : Name
  input : Name
deriving Inhabited, BEq, Hashable

structure Table where
  normal : PHashMap Key (List Name) := {}
  /-- Rules tried regardless of input head, first. -/
  priority : NameMap (List Name) := {}
  heads : NameSet := {}
deriving Inhabited

private def key (target : Expr) : Key :=
  ⟨target.getAppFn.constName?.getD .anonymous,
    (strip target.appArg!).getAppFn.constName?.getD .anonymous⟩

initialize db : SimpleScopedEnvExtension (Key × Bool × Name) Table ←
  registerSimpleScopedEnvExtension {
    initial := {}
    addEntry := fun t (k,p,n) =>
      let t := { t with heads := t.heads.insert k.cat }
      if p then
        { t with priority := t.priority.insert k.cat (n :: (t.priority.find? k.cat).getD []) }
      else
        { t with normal := t.normal.insert k (n :: (t.normal.find? k).getD []) }
  }

def register (name : Name) (priority : Bool) : IO Unit :=
  registerBuiltinAttribute {
    name := name
    descr := "Evaluator rule for XDerive"
    add := fun n _ kind => do
      let decl ← getConstInfo n
      let k ← MetaM.run' <| forallTelescope decl.type fun _ e => do
        let .app target _ := strip e | throwError "expected evaluator relation"
        unless target.isApp && target.getAppFn.isConst do
          throwError "expected evaluator relation"
        return key target
      db.add (k,priority,n) kind
  }

initialize register `xderive false
initialize register `xderive_first true
initialize registerTraceClass `XDerive

/-- While matching inputs, prefer to syntactically solve all variables in
applications (can't let projection simplification lose an argument). -/
partial def matchesAux (pattern subject : Expr) : MetaM Bool := do
  let p := strip pattern
  let s := strip subject
  if p.hasMVar && p.getAppFn.isConst && p.isApp && s.isAppOfArity p.getAppFn.constName! p.getAppNumArgs then
    unless ← isDefEq p.getAppFn s.getAppFn do return false
    for a in p.getAppArgs, b in s.getAppArgs do
      unless ← matchesAux a b do return false
    return true
  isDefEq p s

abbrev M := StateT (Std.HashMap Expr (Option Expr)) MetaM

private def deeper {α} (m : M α) : M α := fun s => withIncRecDepth <| m s

mutual

/-- Core solver. Target is category, prefix args, and input, applied. Returns
a proof (including the output arg at the end of its type). -/
partial def solveCore (target : Expr) : M (Option Expr) := do
  if let some result := (← get)[target]? then return result
  deeper do
    checkSystem "XDerive"
    let result ← runRules target
    modify (·.insert target result)
    return result

partial def runRules (target : Expr) : M (Option Expr) := do
  let k := key target
  let table := db.getState (← getEnv)
  for n in (table.priority.find? k.cat).getD [] do
    if let some pf ← attempt n target then return some pf
  if !k.input.isAnonymous then
    for n in (table.normal.find? k).getD [] do
      if let some pf ← attempt n target then return some pf
  -- Try unfolding let input
  let x := strip target.appArg!
  if let .fvar id := x.getAppFn then
    if let some v := (← id.getDecl).value? then
      if let some pf ← solveCore (mkApp target.appFn! (mkAppN v x.getAppArgs)) then return some pf
  for n in (table.normal.find? { k with input := .anonymous }).getD [] do
    if let some pf ← attempt n target then return some pf
  trace[XDerive] "no solution for {target}"
  return none

partial def attempt (n : Name) (target : Expr) : M (Option Expr) := do
  let pf ← mkConstWithFreshMVarLevels n
  let (xs,bis,r) ← forallMetaTelescope (← inferType pf)
  let pattern := (strip r).appFn!
  unless ← matchesAux pattern target do return none
  trace[XDerive] "trying {n} at {target}"
  for x in xs,bi in bis do
    if ← x.mvarId!.isAssigned then continue
    let p ← instantiateMVars (← inferType x)
    if bi.isInstImplicit then
      let .some inst ← trySynthInstance p | return none
      unless ← isDefEq x inst do return none
    else if p.isApp then
      if let some h := p.getAppFn.constName? then
        if (db.getState (← getEnv)).heads.contains h && p.appFn!.isApp then
          let some sub ← solveCore p.appFn! | return none

          let type ← inferType sub
          unless ← matchesAux p type do return none
          unless ← isDefEq x sub do return none
  for x in xs do
    unless ← x.mvarId!.isAssigned do
      trace[XDerive] "unassigned: {← inferType x}"
      return none
  return some (← instantiateMVars (mkAppN pf xs))

end

def solve (target : Expr) : MetaM Expr := do
  let result ← withNewMCtxDepth <| withReducibleAndInstances <| (solveCore target).run' {}
  let some pf := result
    | throwError "couldn't derive {target}; try trace.XDerive"
  return pf

end OAI.NumberTheory.EllipticRank.XDerive
