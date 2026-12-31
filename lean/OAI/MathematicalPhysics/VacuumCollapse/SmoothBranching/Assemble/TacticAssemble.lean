module

public meta import Lean.Elab.Tactic.Basic
public meta import Lean.Meta.Closure
public meta import Lean.Meta.Instances
public meta import Lean.Compiler.NoncomputableAttr

/-!
# Assembly of the final proof

To help keep compilation time and dependencies under control at this scale, we often
use small interfaces. A consumer assumes certain contracts (given as classes); each
provider supplies one contract from previous ones.

When assembling the final proof, we want to discharge *all* the assumptions. We could
just write out a long term with let-bindings or helper definitions. Often we can use
ordinary typeclass search, by activating scoped instances for providers. Here we also
supply an `assemble` tactic, for large DAGs of dependencies.

It's especially simple if each class has only one provider; synthesis can amount to
just a topological sort. If a contract depends on data from other contracts we can
still do this. We don't try to choose dependencies by unification; we expect each
dependency to be canonical. That is, when a provider asks for X we just give it
the unique instance of X that we'd give to every other provider (in the same context).
In particular, any data parameters they depend on must match.

A higher-order variant: a provider can request `∀ [Index], X`, pointwise. Then we also
solve in a context with `[Index]` available, again canonically.

The solver generates an application for each node. To keep terms short we share
subterms via Lean auxiliary definitions (as if we supplied a `private` helper per
application).

See `assemble` below for usage.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assemble

set_option autoImplicit false

open Lean Meta

public meta section

/-! ## Resolver

Index classes (which we call axes) are nullary; an assumption of such a class
can be shared independently of other assumptions. Thus we work in a fixed local
context that also assumes one instance of each axis type. We keep track of which
are available. A request is keyed by class name and available axes only.
-/

structure Key where
  cls : Name
  axes : List Name := []
  deriving BEq, Hashable

instance : ToString Key where
  toString k :=
    if k.axes.isEmpty then toString k.cls else s!"{k.cls} in {k.axes}"

/-- Caller's policy for choosing the provider to use. For example, we could have
different providers depending on context (used for diagonalization). -/
abbrev Policy := Key → MetaM Expr

/-- Resolver configuration. -/
structure Config where
  select : Policy
  /-- Hypothetical axes; value is a local variable. -/
  axes : NameMap Expr := {}

/-- Cache closed definitions, like Lean's cache for auxiliary lemmas. Restrict
reuse to the same auxiliary-name prefix. As with Lean's cache this is local to
the current environment branch. For best sharing across tactic calls keep
calls in one proof and use `set_option Elab.async false`. -/
private structure CacheKey where
  declPrefix : Name
  exporting : Bool
  type : Expr
  value : Expr
  deriving BEq, Hashable

private initialize cache : EnvExtension (PHashMap CacheKey Name) ←
  registerEnvExtension (pure {}) (asyncMode := .local)

/-- Share a term via a noncomputable aux definition. We're building final proofs.
Use Lean's usual auxiliary definition mechanism to abstract over just the
local variables needed. Reuse definitions when possible: besides saving work,
this can help keep terms cheap to compare. -/
def share (e : Expr) : MetaM Expr := do
  check e
  let type := (← inferType e).headBeta
  -- Expand (dependent) let-variables in the closure. The intended use
  -- contexts are small, and this keeps let-dependency handling simple.
  let c ← Closure.mkValueTypeClosure type e (zetaDelta := true)
  unless c.levelParams.isEmpty do
    throwError "expected no universe parameters during assembly"
  let env ← getEnv
  let key : CacheKey := ⟨(← getDeclNGen).namePrefix, env.isExporting, c.type, c.value⟩
  let n ← match (cache.getState env).find? key with
    | some n => pure n
    | none =>
      let n ← mkAuxDeclName `_assembly
      -- Already closed, so no further abstraction.
      discard <| mkAuxDefinition n c.type c.value (zetaDelta := true) (compile := false)
      modifyEnv fun env => addNoncomputable env n
      modifyEnv fun env => cache.modifyState env (·.insert key n)
      pure n
  return mkAppN (mkConst n) c.exprArgs

/-- What is the class for a type, possibly after parameters? -/
def classOf (t : Expr) : MetaM Name := do
  let some n ← isClass? t | throwError "Expected contract class, got{indentExpr t}"
  return n

def provides (f : Expr) : MetaM Name := do
  classOf (← inferType f)

structure Input where
  vars : Array Expr
  key : Key

private def input (c : Config) (available : List Name) (ty : Expr) : MetaM Input :=
  forallTelescopeReducing ty fun xs t => do
    let cls ← classOf t
    let mut vars := #[]
    let mut axes := available
    for x in xs do
      let a ← classOf (← inferType x)
      let some v := c.axes.find? a | throwError "Not an assembly axis: {a}"
      vars := vars.push v
      axes := axes.insert a
    unless xs.isEmpty do axes := axes.mergeSort Name.quickLt
    return { vars, key := { cls, axes } }

/-- Provider to invoke, and its input contracts. -/
structure Call where
  fn : Expr
  inputs : Array Input

def call (c : Config) (axes : List Name) (f : Expr)
    (onlyLeading : Bool) : MetaM Call := do
  let t ← inferType f
  withReducible <| forallTelescopeReducing t fun xs _ => do
    let mut inputs := #[]
    for x in xs do
      let decl ← getFVarLocalDecl x
      if onlyLeading && !decl.binderInfo.isInstImplicit then break
      inputs := inputs.push (← input c axes decl.type)
    return { fn := f, inputs }

private abbrev Answers := Std.HashMap Key (Option Expr)

private def answer (ans : Answers) (key : Key) : MetaM Expr := do
  let some (some v) := ans[key]? | throwError "Missing assembly answer: {toString key}"
  return v

def applyCall (lookup : Key → MetaM Expr) (call : Call) : MetaM Expr := do
  let mut val := call.fn
  for i in call.inputs do
    let arg ← lookup i.key
    -- One at a time (allows shadowing even within the same input).
    let arg ← i.vars.foldrM (init := arg) fun v e => mkLambdaFVars #[v] e
    val := mkApp val arg
  return val

private def choose (c : Config) (k : Key) : MetaM Expr := do
  if k.axes.contains k.cls then
    if let some v := c.axes.find? k.cls then return v
  let f ← c.select k
  if let .const n (_ :: _) := f then throwError "Expected monomorphic provider: {n}"
  return f

private inductive Step where
  | visit (k : Key)
  | finish (k : Key) (call : Call)

private def path (todo : List Step) (msg : MessageData) : MessageData :=
  let parents := todo.filterMap fun
    | .finish k _ => some (toString k)
    | _ => none
  m!"{msg}\nAssembly path back to root:\n{String.intercalate "\n" parents}"

/-- Depth-first traversal of requests, memoizing intermediate answers and
introducing an auxiliary definition for each nontrivial application. -/
private def solve (c : Config) (roots : List Key) : MetaM Answers := do
  let mut ans := ∅
  let mut todo := roots.map Step.visit
  repeat
    let step :: rest := todo | break
    todo := rest
    match step with
    | .visit k =>
      if let some v := ans[k]? then
        if v.isNone then
          throwError "{path rest m!"Cycle at {toString k}"}"
      else
        ans := ans.insert k none
        let action : MetaM Call := do call c k.axes (← choose c k) false
        let call ← Meta.mapError action (path rest)
        todo := call.inputs.foldr (init := .finish k call :: rest)
          fun i more => .visit i.key :: more
    | .finish k call =>
      let val ← applyCall (answer ans) call
      let val ← if call.inputs.isEmpty then pure val else share val
      ans := ans.insert k (some val)
  return ans

def getContract (c : Config) (cls : Name) : MetaM Expr := do
  let key := { cls }
  answer (← solve c [key]) key

/-- Apply provider rules, filling leading instance arguments. -/
def supply (c : Config) (fs : Array Expr) : MetaM (Array Expr) := do
  let calls ← fs.mapM (call c [] · true)
  let ans ← solve c ((calls.flatMap (·.inputs)).map (·.key)).toList
  calls.mapM (applyCall (answer ans))

def supplyOne (c : Config) (f : Expr) : MetaM Expr := do
  let #[v] ← supply c #[f] | throwError "Missing assembly output"
  pure v

/-- Introduce temporary axes for a whole assembly action. -/
def withAxes (axes : List Name) (go : NameMap Expr → MetaM Expr) : MetaM Expr :=
  loop axes {}
where
  loop : List Name → NameMap Expr → MetaM Expr
    | [], m => go m
    | n :: ns, m => do
      let type := mkConst n
      -- Check before introducing a local declaration.
      check type
      discard <| getLevel type
      withLocalDecl `i .instImplicit type fun v => do
        let r ← loop ns (m.insert n v)
        if r.containsFVar v.fvarId! then throwError "Escaping assembly axis: {n}"
        return r

/-! ## Providers -/

abbrev Registry := NameMap (List Expr)

def add (r : Registry) (f : Expr) : MetaM Registry := do
  let cls ← provides f
  return r.insert cls (f :: r.getD cls [])

def registry (fs : Array Expr) : MetaM Registry :=
  fs.foldlM add {}

def scopedRules (scopes : Array Name) : MetaM (Array Expr) := do
  let env ← getEnv
  let entries := (instanceExtension.ext.getState env).scopedEntries.map
  let mut out := #[]
  for scope in scopes do
    if let some xs := entries.find? scope then
      for e in xs do
        out := out.push e.val
  return out

def unique (k : Key) (fs : List Expr) : MetaM Expr :=
  match fs with
  | [f] => return f
  | [] => throwError "Cannot assemble {toString k}: no provider"
  | _ => throwError "Ambiguous {toString k}. Providers: {fs}"

/-- Local instances (later shadows earlier). -/
def locals : MetaM (NameMap Expr) := do
  let mut out := {}
  for i in (← getLocalInstances) do
    out := out.insert i.className i.fvar
  return out

def monoConst (n : Name) : MetaM Expr := do
  unless (← getConstInfo n).levelParams.isEmpty do
    throwError "Expected no universe parameters: {n}"
  return mkConst n

def policy (scopes extras : Array Name) : MetaM Policy := do
  let base ← registry (← scopedRules scopes)
  let extra ← registry (← extras.mapM monoConst)
  let given ← locals
  return fun k =>
    match given.find? k.cls with
    | some v => pure v
    | none => unique k (extra.getD k.cls (base.getD k.cls []))

/-! ## Tactic -/

open Lean.Elab.Tactic

/-- Use assembly for a final theorem with fully specified target. -/
def closeWith (build : MetaM Expr) : TacticM Unit :=
  withMainContext do
    let g ← getMainGoal
    -- Keep checking and aux-definition generation in a fresh mvar depth.
    let val ← withNewMCtxDepth build
    check val
    let target ← g.getType
    let actual ← inferType val
    unless ← isDefEq actual target do
      throwError "Assembly got type{indentExpr actual}\nexpected{indentExpr target}"
    closeMainGoal `assemble val

syntax optionItem := "(" ident " := " "[" ident,* "]" ")"

structure Options where
  scopes : Array Name := #[`OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main]
  extras : Array Name := #[]
  axes : Array Name := #[]

def parseOptions (stxs : Array (TSyntax ``optionItem)) : Elab.TermElabM Options := do
  let mut opts : Options := {}
  let scopeKey (id : Ident) :=
    let n := id.getId.eraseMacroScopes
    let root := `OAI.MathematicalPhysics.VacuumCollapse
    if n.getRoot == `_root_ then n.replacePrefix `_root_ .anonymous
    else if root.isPrefixOf n then n
    else root ++ n
  let resolveConst (id : Ident) : Elab.TermElabM Name :=
    Elab.realizeGlobalConstNoOverloadWithInfo id
  let mut extraScopes := #[]
  for stx in stxs do
    let `(optionItem| ($k := [$xs,*])) := stx | Elab.throwUnsupportedSyntax
    if k.getId.eraseMacroScopes == `extraScopes then
      extraScopes := xs.getElems.map scopeKey
      continue
    opts ← match k.getId.eraseMacroScopes with
    | `scopes => pure { opts with scopes := xs.getElems.map scopeKey }
    | `extras => pure { opts with extras := ← xs.getElems.mapM resolveConst }
    | `axes => pure { opts with axes := ← xs.getElems.mapM resolveConst }
    | _ => throwError "Unknown assembly option '{k}'"
  let more ← (← scopedRules extraScopes).mapM fun
    | .const n [] => pure n
    | e => throwError "Expected monomorphic provider: {e}"
  return { opts with extras := opts.extras ++ more }

private def withProviders (opt : Options) (go : Config → MetaM Expr) : MetaM Expr := do
  let p ← policy opt.scopes opt.extras
  withAxes opt.axes.toList fun axes => go { select := p, axes }

private def assembledApp (name : Name) (opt : Options) : MetaM Expr := do
  let f ← monoConst name
  withProviders opt (supplyOne · f)

/--
`assemble finish`: apply the theorem `finish`, supplying the contracts for
its leading instance-implicit arguments, to close the goal. Intended for the
final assembly of a theorem; fully specified context and target; universe-monomorphic.

Providers (in order of precedence):

1. Local instances.
2. Providers in `(extras := [f, g])` and in scopes listed in
   `(extraScopes := [Scope1, Scope2])`.
3.

In `scopes` and `extraScopes`, use literal names relative to
`OAI.MathematicalPhysics.VacuumCollapse`. Use `_root_.N` to give an absolute
name. Each scope contributes the instances registered in it by the current
file and its imports, even without `open scoped`. A scope with no such
instances contributes an empty list.

Contracts are keyed by **class name only**. Providers may take any number of
contracts as arguments but no other parameters, including no universe parameters.
If a contract argument is higher-order, its domain(s) should be nullary classes
listed in `(axes := [Index])` (default none). Within this context we resolve
assuming an arbitrary instance for Index; an inner Index shadows an outer one.
-/
scoped elab &"assemble " f:ident opts:(ppSpace optionItem)* : tactic => do
  let name ← Elab.realizeGlobalConstNoOverloadWithInfo f
  let opt ← parseOptions opts
  closeWith (assembledApp name opt)

/-- Like `assemble f`, but produces a term (`f` applied to the instances).
For instance, `refine (assembled% f) ?_` if the theorem still needs one
more premise. Same options as `assemble`. -/
scoped elab "assembled% " f:ident opts:(ppSpace optionItem)* : term => do
  let name ← Elab.realizeGlobalConstNoOverloadWithInfo f
  let opt ← parseOptions opts
  let e ← withNewMCtxDepth (assembledApp name opt)
  check e
  return e

/-- If the goal itself is a contract, assemble it. Same options as `assemble`. -/
scoped elab &"solve_assembled" opts:(ppSpace optionItem)* : tactic => do
  let opt ← parseOptions opts
  let target ← getMainTarget
  closeWith do
    let cls ← classOf target
    withProviders opt (getContract · cls)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assemble
