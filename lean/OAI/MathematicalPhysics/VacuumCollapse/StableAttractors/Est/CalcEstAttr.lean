module
public meta import Lean.Elab.Tactic.Basic
public meta import Lean.ScopedEnvExtension
public meta import OAI.MathematicalPhysics.VacuumCollapse.Attributes

/-! # Estimate synthesis: predicates and rules

Attribute and rule database for the `est` tactic.
An estimate predicate has one signature (`Spec`), one optional weakening rule
and arbitrarily many syntax-directed synthesis rules. Their keys — predicate
and syntactic head of subject — are computed at registration, so in particular
don't change the subject argument after registering rules. -/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Est

set_option autoImplicit false

@[expose] public meta section

open Lean

/-- An `est` goal predicate. First name is subject binder for indexing (strict
input); prefix any additional binder names by `+` for weakenable inputs or `-`
for synthesized outputs. Use distinct names. Remaining binders are strict inputs. -/
scoped syntax (name := estimate) &"estimate" ident ("+" ident)* ("-" ident)* : attr
attribute [macro estimate] Attributes.qualified

/-- Rule for the `est` tactic, optionally with priority (higher first). -/
scoped syntax (name := est) &"est" (ppSpace prio)? : attr
attribute [macro est] Attributes.qualified

/-- Subsumption (weakening) rule for the `est` tactic.
Must be of form `∀ ..., P ... → <conditions> → P ...`. -/
scoped syntax (name := est_weaken) &"est_weaken" : attr
attribute [macro est_weaken] Attributes.qualified

inductive Mode
  | strict
  | input
  | output
  deriving Inhabited, BEq

structure Spec where
  subject : Nat
  modes : Array Mode
  deriving Inhabited

structure Key where
  pred : Name
  hd : Name -- anonymous wildcard
  deriving BEq, Hashable

structure Rule (α : Type) where
  prio : Nat
  val : α

/-- Rule index (both global and local). Buckets in reverse insertion order. -/
abbrev Index (α : Type) := PersistentHashMap Key (List (Rule α))

def Index.insertRule {α : Type} (i : Index α) (k : Key) (r : Rule α) : Index α :=
  i.insert k (r :: i.findD k [])

inductive Entry
  | spec (pred : Name) (s : Spec)
  | rule (k : Key) (r : Rule Name)
  | weaken (pred decl : Name)
  deriving Inhabited

structure State where
  specs : NameMap Spec := {}
  rules : Index Name := {}
  weakens : NameMap Name := {}
  deriving Inhabited

initialize ext : SimpleScopedEnvExtension Entry State ←
  registerSimpleScopedEnvExtension {
    initial := {}
    addEntry := fun st e => match e with
      | .spec n s => { st with specs := st.specs.insert n s }
      | .rule k r => { st with rules := st.rules.insertRule k r }
      | .weaken n d => { st with weakens := st.weakens.insert n d }
  }

initialize Attributes.register {
  name := ``estimate
  descr := "predicate for the est tactic"
  add := fun decl stx kind => do
    let `(attr| estimate $subj $[+ $ins]* $[- $outs]*) := stx | throwError "invalid attribute"
    let names := (← getConstInfo decl).type.getForallBinderNames.map Name.eraseMacroScopes
    let idx (id : Ident) := do
      let some i := names.idxOf? id.getId.eraseMacroScopes
        | throwError "unknown binder {id}; have {names}"
      pure i
    let s ← idx subj
    let mut modes := Array.replicate names.length Mode.strict
    for id in ins do modes := modes.set! (← idx id) .input
    for id in outs do modes := modes.set! (← idx id) .output
    ext.add (.spec decl ⟨s, modes⟩) kind
}

/-- Quick syntactic head under lambdas, for indexing open expressions.
Takes some head β-reductions (not trying to get to head normal form). -/
partial def headName (e : Expr) : Name :=
  let e := e.consumeMData.headBeta
  match e.getAppFn with
  | .const n _ => n
  | .lam _ _ b _ => headName b
  | .fvar i => i.name
  | _ => .anonymous

def key? (st : State) (type : Expr) : Option Key := do
  let body := type.getForallBody.consumeMData
  let pred ← body.getAppFn.constName?
  let s ← st.specs.find? pred
  let arg ← body.getAppArgs[s.subject]?
  return ⟨pred, headName arg⟩

def keyOf (decl : Name) : CoreM Key := do
  let ty := (← getConstInfo decl).type
  let some k := key? (ext.getState (← getEnv)) ty
    | throwError "expected an @[estimate] predicate, got {ty}"
  return k

initialize Attributes.register {
  name := ``est
  descr := "rule for the est tactic"
  add := fun decl stx kind => do
    let prio ← getAttrParamOptPrio stx[1]
    ext.add (.rule (← keyOf decl) ⟨prio, decl⟩) kind
}

initialize Attributes.register {
  name := ``est_weaken
  descr := "weakening rule for the est tactic"
  add := fun decl _ kind => do ext.add (.weaken (← keyOf decl).pred decl) kind
}

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Est
