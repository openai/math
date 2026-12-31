module

public meta import Lean.ScopedEnvExtension

public meta section

namespace OAI.MathematicalPhysics.NewtonianGravity.NC.Tactic

open Lean

structure PredInfo where
  skip : Nat := 0
  arity : Nat := 1
  introduce : Bool := false
  deriving Inhabited

inductive Head where
  | const (name : Name) (argc : Nat)
  | fvar (id : FVarId) (argc : Nat)
  | bvar (idx : Nat) (argc : Nat)
  | lam
  | wild
  deriving BEq, Hashable, Inhabited

structure RuleInfo where
  declName : Name
  priority : Nat
  constant : Bool
  deriving Inhabited

structure Rules where
  preds : NameMap PredInfo := {}
  aliases : NameSet := {}
  index : PersistentHashMap (Name × Head) (List RuleInfo) := {}
  deriving Inhabited

inductive Entry where
  | predicate (name : Name) (info : PredInfo)
  | alias (name : Name)
  | rule (pred : Name) (head : Head) (info : RuleInfo)
  deriving Inhabited

def Rules.candidates (s : Rules) (pred : Name) (head : Head) : List RuleInfo :=
  (s.index.find? (pred, head)).getD []

initialize extension : SimpleScopedEnvExtension Entry Rules ←
  registerSimpleScopedEnvExtension {
    initial := {}
    addEntry := fun s e => match e with
      | .predicate n i => { s with preds := s.preds.insert n i }
      | .alias n => { s with aliases := s.aliases.insert n }
      | .rule p h i => { s with index := s.index.insert (p, h) (i :: s.candidates p h) }
  }

def getRules {m : Type → Type} [Monad m] [MonadEnv m] : m Rules := do
  return extension.getState (← getEnv)

/-- Head βζ, skipping metadata. Works also with loose bvars. -/
partial def headReduce (e : Expr) : Expr :=
  let fn := e.getAppFn
  match fn with
  | .mdata .. => headReduce (mkAppRev fn.consumeMData e.getAppRevArgs)
  | .lam .. => if e.isApp then headReduce e.headBeta else e
  | .letE _ _ v b _ => headReduce (mkAppRev (b.instantiate1 v) e.getAppRevArgs)
  | _ => e

/-- Expand marked aliases at the predicate head. -/
partial def Rules.expand (s : Rules) (type : Expr) : CoreM Expr := do
  let t := headReduce type
  let .const n us := t.getAppFn | return t
  unless s.aliases.contains n do return t
  let ci ← getConstInfo n
  unless ci.hasValue do throwError "nc_alias not transparent: {n}"
  s.expand (mkAppRev (← Core.instantiateValueLevelParams ci us) t.getAppRevArgs)

/-- Place `arity` bvars after the distinguished argument; head-reduce. -/
def PredInfo.body? (i : PredInfo) (type : Expr) : Option Expr := do
  let f ← type.getAppRevArgs[i.skip]?
  let xs := (Array.range i.arity).map mkBVar
  return headReduce (mkAppRev (f.liftLooseBVars 0 i.arity) xs)

/-- Head operation, from `body?`. Bvars beyond the arity are pattern variables. -/
def PredInfo.head (i : PredInfo) (body : Expr) : Head :=
  match body.getAppFn with
  | .const n _ => .const n body.getAppNumArgs
  | .fvar id => .fvar id body.getAppNumArgs
  | .bvar idx => if idx < i.arity then .bvar idx body.getAppNumArgs else .wild
  | .lam .. => .lam
  | _ => .wild

/-- Mark a predicate for `nc`; optional `skip`, `arity`, `intro`. -/
syntax (name := nc_pred) &"nc_pred" (ppSpace num (ppSpace num)?)? (&" intro")? : attr
/-- Mark a predicate alias for `nc`. -/
syntax (name := nc_alias) &"nc_alias" : attr
/-- Mark a rule for `nc`, optionally with priority. -/
syntax (name := nc) &"nc" (ppSpace prio)? : attr

initialize
  registerBuiltinAttribute {
    name := `nc_pred
    descr := "predicate for nc"
    add := fun name stx kind => do
      ensureAttrDeclIsPublic `nc_pred name kind
      let `(attr| nc_pred $[$sk $[$ar]?]? $[intro%$i]?) := stx
        | throwError "invalid nc_pred"
      extension.add (.predicate name {
        skip := (sk.map TSyntax.getNat).getD 0
        arity := (ar.join.map TSyntax.getNat).getD 1
        introduce := i.isSome
      }) kind
  }
  registerBuiltinAttribute {
    name := `nc_alias
    descr := "predicate alias for nc"
    add := fun name _ kind => do
      ensureAttrDeclIsPublic `nc_alias name kind
      extension.add (.alias name) kind
  }
  registerBuiltinAttribute {
    name := `nc
    descr := "rule for nc"
    add := fun name stx kind => do
      ensureAttrDeclIsPublic `nc name kind
      let priority ← getAttrParamOptPrio stx[1]
      let s ← getRules
      let t ← s.expand (← getConstVal name).type.getForallBody
      let .const p _ := t.getAppFn
        | throwError "conclusion for nc rule must use a registered predicate"
      let some i := s.preds.find? p
        | throwError "not a registered predicate for nc: {p}"
      let some body := i.body? t
        | throwError "missing nc predicate argument for {p}"
      let constant := !(List.range i.arity).any body.hasLooseBVar
      extension.add (.rule p (i.head body) { declName := name, priority, constant }) kind
  }

end OAI.MathematicalPhysics.NewtonianGravity.NC.Tactic
