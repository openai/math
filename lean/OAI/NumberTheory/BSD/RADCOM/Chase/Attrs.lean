module
public meta import Lean.Meta.HasAssignableMVar
public meta import Lean.Meta.ExprDefEq

/-!
# Trigger and proposition extension attributes

Rules are indexed by head constant (typically the new constant being given
a specification). They must be applicable without any side-conditions or
instance synthesis.
-/

public meta section
namespace OAI.NumberTheory.BSD.RADCOM.Chase
open Lean Meta

namespace Triggers

/-- False for term triggers, true for proposition iff. -/
abbrev Key := Bool × Name

structure Entry where
  key : Key
  name : Name
  deriving Inhabited

abbrev Rules := Std.HashMap Key (List Name)

initialize ext : SimpleScopedEnvExtension Entry Rules ←
  registerSimpleScopedEnvExtension {
    initial := {}
    addEntry := fun s e => s.alter e.key fun
      | none => some [e.name]
      | some xs => some (if xs.contains e.name then xs else e.name :: xs)
  }

def rules (isIff : Bool) (head : Name) : CoreM (List Name) := do
  return (ext.getState (← getEnv) |>.getD (isIff, head) []).mergeSort Name.lt

/-- Just the literal binders. -/
private def split (e : Expr) : Array Expr × Expr :=
  go #[] e
where
  go (ds : Array Expr) : Expr → Array Expr × Expr
  | .forallE _ d b _ => go (ds.push d) b
  | e => (ds, e)

private def lhs? (e : Expr) : Option Expr :=
  if e.isAppOfArity ``Iff 2 then some e.appFn!.appArg! else none

/-- First occurrence, skipping binder and let nodes. -/
private def first? (head : Name) (e : Expr) : Option Expr :=
  (go e).run' {}
where
  go (e : Expr) : StateM (Std.HashSet Expr) (Option Expr) := do
    if (← get).contains e then return none
    modify (·.insert e)
    if e.isAppOf head then return some e
    match e with
    | .app f a =>
      if let some v ← go f then return some v
      go a
    | .proj _ _ b | .mdata _ b => go b
    | _ => return none

private def add (isIff : Bool) (name : Name) (stx : Syntax) (kind : AttributeKind) :
    AttrM Unit := do
  ensureAttrDeclIsPublic (if isIff then `chase_iff else `chase_on) name kind
  let head ← withExporting (isExporting := kind != .local) do
    let type := (← getAsyncConstInfo name).sig.get.type
    unless ← MetaM.run' (isProp type) do throwError "expected theorem"
    let (_, e) := split type
    if isIff then
      Attribute.Builtin.ensureNoArgs stx
      let some lhs := lhs? e | throwError "expected Iff"
      let some h := lhs.getAppFn.constName? | throwError "expected head constant"
      return h
    else
      let h ← resolveGlobalConstNoOverload (← Attribute.Builtin.getIdent stx)
      if (first? h e).isNone then
        throwError "head constant {h} not found in conclusion"
      return h
  ext.add ⟨(isIff, head), name⟩ kind

initialize
  registerBuiltinAttribute {
    name := `chase_on
    descr := "term trigger rule for chase"
    applicationTime := .afterCompilation
    add := add false }
  registerBuiltinAttribute {
    name := `chase_iff
    descr := "proposition expansion rule for chase"
    applicationTime := .afterCompilation
    add := add true }

/-- We use isDefEq for rigid comparisons as well as for rule matching.
In particular in the latter case don't continue with postponed universe constraints. -/
def same (x y : Expr) : MetaM Bool :=
  if x == y then pure true
  else checkpointDefEq (mayPostpone := false) (isDefEq x y)

private def prefixOf (ds : Array Expr) (t : Expr) : Bool := Id.run do
  let mut t := t
  for d in ds do
    let .forallE _ d' b _ := t | return false
    if d != d' then return false
    t := b
  return true

/-- Fast case: theorem is literally quantified over the head's arguments. -/
private def direct (ds : Array Expr) (pattern : Expr) : MetaM Bool := do
  let .const h [] := pattern.getAppFn | return false
  let args := pattern.getAppRevArgs
  if args.size != ds.size then return false
  for a in args, i in [:args.size] do
    if a != (.bvar i) then return false
  return prefixOf ds (← getAsyncConstInfo h).sig.get.type

/-- Rule application: the resulting formula and its proof.
Called in a new metavariable depth with `e` rigid. -/
def fire? (isIff : Bool) (name : Name) (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let some head := e.getAppFn.constName? | return none
  let sig := (← getAsyncConstInfo name).sig.get
  let ps := sig.levelParams
  let us ← mkFreshLevelMVars ps.length
  let type := if us.isEmpty then sig.type else sig.type.instantiateLevelParams ps us
  let f := mkConst name us
  let (ds, conclusion) := split type
  let some pattern := if isIff then lhs? conclusion else first? head conclusion
    | return none
  if !pattern.isAppOfArity head e.getAppNumArgs then return none
  let args := e.getAppArgs
  if us.isEmpty && (← direct ds pattern) then
    return some (conclusion.instantiateRev args, mkAppN f args)

  for u in pattern.getAppFn.constLevels!, v in e.getAppFn.constLevels! do
    unless ← same (.sort u) (.sort v) do return none
  let (xs, _, _) ← forallMetaTelescope type
  for x in pattern.getAppArgs, y in args do
    unless ← same (x.instantiateRev xs) y do return none
  let proof ← instantiateMVars (mkAppN f xs)
  if ← hasAssignableMVar proof then return none
  let conclusion ← instantiateMVars (conclusion.instantiateRev xs)
  if ← hasAssignableMVar conclusion then return none
  return some (conclusion, proof)

end Triggers
end OAI.NumberTheory.BSD.RADCOM.Chase
