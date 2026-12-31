module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Gates
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assemble.TacticAssemble

/-!
# Assembly for the reflecting-boundary proof

Repeatedly use a gate elimination theorem, one for each stage.
At each stage, form the conjunction of all gate conditions registered for that
stage (a balanced binary tree); pick parameters satisfying the conjunction;
move to the next stage with parameters and all the gate conclusions as available
assumptions. Obtain contract arguments for gate theorems and final output via
canonical providers.

In detail, after picking Blocks, in addition to our main context we assemble
in "track context", with [Track] available. There we have an individual [Block],
the one for that track. Even after we've diagonalized, we still enter track context
to solve inputs of the form `[∀ [Track], ...]`; we ignore Diag then and always
use the individual Block to obtain the Scene.

See `assemble_reflect` below.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assemble.Reflect

set_option autoImplicit false

open Lean Meta Ultra ADS

meta section

/-! ## Canonical providers -/

/-- Which providers can be used in track context?
* Ordinary: fine (as long as all inputs are available).
* Block (provider has a Block argument or comes from a BlockGate):
  usable *only* in track; takes precedence over an ordinary provider there.
* Diagonal: not usable in track.

This allows a contract with different providers before and after diagonalization.
-/
private inductive Mode where
  | ordinary | block | diagonal
  deriving BEq

/-- State of the proof. -/
private structure Ctx where
  rules : NameMap (List (Mode × Expr)) := {}
  axes : NameMap Expr

private def Ctx.config (c : Ctx) : SmoothBranching.Assemble.Config where
  axes := c.axes
  select k := Id.run do
    let rules := c.rules.getD k.cls []
    let pick (p : Mode → Bool) := rules.filterMap fun (mode, f) => if p mode then some f else none
    if k.axes.contains ``Track then
      match pick (· == .block) with
      | [] => return unique k (pick (· == .ordinary))
      | fs => return unique k fs
    return unique k (pick (· != .block))

private def Ctx.add (c : Ctx) (f : Expr) (mode : Mode := .ordinary) : MetaM Ctx := do
  let cls ← provides f
  let rules := (mode, f) :: c.rules.getD cls []
  return { c with rules := c.rules.insert cls rules }

private def providerMode (f : Expr) : MetaM Mode := do
  let t ← inferType f
  withReducible <| forallTelescopeReducing t fun xs _ => do
    for x in xs do
      let ty ← whnf (← inferType x)
      if ty.isAppOf ``Block then return .block
    return .ordinary

private def builtins : Array Name :=
  #[``Blocks.block, ``Block.scene, ``Diag.scene, ``Diag.sparse, ``Scene.moment]

private def initialRules (opt : SmoothBranching.Assemble.Options) : MetaM (Array Expr) := do
  let given := (← locals).toList.map Prod.snd
  let base ← scopedRules opt.scopes
  let more ← (builtins ++ opt.extras).mapM monoConst
  return base ++ more ++ given.toArray

private def start (fs : Array Expr) (axes : NameMap Expr) : MetaM Ctx :=
  fs.foldlM (init := { axes }) fun c f => do c.add f (← providerMode f)

/-! ## Conjunctions of gate conditions -/

private structure Stage where
  gate : Name
  label : Name

private def Stage.mode (s : Stage) : Mode :=
  if s.gate == ``BlockGate then .block
  else if s.gate == ``DiagGate then .diagonal
  else .ordinary

private def stages : MetaM (List Stage) := do
  let forecast := `OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.ForecastGate
  let extra := if (← getEnv).contains forecast then
      [⟨forecast, `OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.ForecastGate.forecast_gate⟩] else []
  return [⟨``DesignGate, `OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.DesignGate.design_gate⟩] ++ extra ++
    [⟨``BlockGate, `OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.BlockGate.block_gate⟩, ⟨``DiagGate, `OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.DiagGate.diag_gate⟩]

private inductive Shape where
  | empty
  | leaf
  | branch (left right : Shape)

private structure Condition where
  shape : Shape
  pred : Expr
  proof : Expr

private def domain (ty : Expr) : MetaM Expr := do
  let .forallE _ d _ _ ← whnf ty | throwError "Expected function type:{indentExpr ty}"
  return d

private def conjunction (andFn domain : Expr) (l r : Condition) : MetaM Condition := do
  let pred ← withLocalDecl `x .instImplicit domain fun x => do
    mkLambdaFVars #[x] (mkAnd (mkApp l.pred x) (mkApp r.pred x))
  let proof := mkApp4 andFn l.pred r.pred l.proof r.proof
  return {
    shape := .branch l.shape r.shape
    pred := ← share pred
    proof := ← share proof
  }

private def collect (c : Ctx) (s : Stage) : MetaM (Condition × Expr) := do
  let theorems ← labelled s.label
  let fns := #[s.gate ++ `of_forall, s.gate ++ `and, s.gate ++ `elim] ++ theorems
  let proofs ← supply c.config (← fns.mapM monoConst)
  for p in proofs do check p
  let ofForall :: andFn :: elim :: leaves := proofs.toList
    | throwError "Missing gate API for {s.gate}"
  let dom ← domain (← domain (← inferType ofForall))
  if leaves.isEmpty then
    let pred := mkLambda `x .instImplicit dom (mkConst ``True)
    let h := mkLambda `x .instImplicit dom (mkConst ``True.intro)
    return (⟨.empty, pred, mkApp2 ofForall pred h⟩, elim)
  let mut layer := #[]
  for leaf in leaves do
    let ty := (← inferType leaf).headBeta.consumeMData
    unless ty.isAppOf s.gate && ty.isApp do
      throwError "Expected {s.gate} type:{indentExpr ty}"
    layer := layer.push { shape := .leaf, pred := ty.appArg!, proof := leaf }
  repeat
    if layer.size ≤ 1 then break
    let mut pairs := layer.toList
    layer := #[]
    repeat
      let l :: r :: rest := pairs | break
      layer := layer.push (← conjunction andFn dom l r)
      pairs := rest
    layer := layer ++ pairs.toArray
  let some result := layer[0]? | throwError "Missing conjunction for {s.gate}"
  return (result, elim)

/-- Given the conjunction, add a provider for each individual condition.
For BlockGate we do this quantified over tracks. -/
private def split (mode : Mode) (xs : Array Expr) :
    Shape → Ctx → Expr → MetaM Ctx
  | .empty, c, _ => return c
  | .leaf, c, h => do
    c.add (← share (← mkLambdaFVars xs h)) mode
  | .branch l r, c, h => do
    let c ← split mode xs l c (mkProj ``And 0 h)
    split mode xs r c (mkProj ``And 1 h)

private def addConditions (mode : Mode) (shape : Shape) (c : Ctx) (h : Expr) : MetaM Ctx := do
  if mode != .block then
    split mode #[] shape c h
  else
    withLocalDecl `i .instImplicit (mkConst ``Track) fun i =>
      split mode #[i] shape c (mkApp h i)

/-! ## Stage transitions and main proof -/

private def transition (target : Expr) (s : Stage) (c : Ctx)
    (next : Ctx → MetaM Expr) : MetaM Expr := do
  let (cond, elim) ← collect c s
  let e := mkApp3 elim cond.pred target cond.proof
  check e
  let continuationType ← domain (← inferType e)
  forallBoundedTelescope continuationType (some 2) fun xs _ => do
    let #[param, hyp] := xs | throwError "Unexpected eliminator for {s.gate}"
    let c ← c.add param (if s.mode == .diagonal then .diagonal else .ordinary)
    let c ← addConditions s.mode cond.shape c hyp
    return mkApp e (← mkLambdaFVars xs (← next c))

private def proceed (target : Expr) : List Stage → Ctx → MetaM Expr
  | [], c => do getContract c.config (← classOf target)
  | s :: rest, c => transition target s c (proceed target rest)

private def proof (c : Ctx) (finish : Expr) : MetaM Expr := do
  let f ← supplyOne c.config finish
  check f
  let goal ← domain (← inferType f)
  forallBoundedTelescope goal (some 1) fun xs target => do
    let #[request] := xs | throwError "Expected Request binder"
    let h ← proceed target (← stages) (← c.add request)
    return mkApp f (← mkLambdaFVars xs h)

end
public meta section

open Lean.Elab.Tactic

/--
`assemble_reflect finish`: use `finish` of the form

    theorem finish [..] (h : ∀ [Request], Success) : Result

* Supply its instance arguments.
* Assume an arbitrary Request.
* Use all registered gates to pick parameters (Design, Forecast if
  present, Blocks, Diag).
* Prove the success contract in this setting.

Providers for all this as in `assemble`, plus gate conditions and
the built-in config providers. They should be unique (no overriding),
except that one can use two providers for a contract: one with a
direct Block argument (or BlockGate) used in track context, another
post-diagonalization.

As with `assemble`, only intended for final proofs, fully specified context
and target.
-/
scoped elab &"assemble_reflect " f:ident opts:(ppSpace optionItem)* : tactic => do
  let name ← resolveGlobalConstNoOverload f
  let opt ← parseOptions opts
  closeWith do
    let providers ← initialRules opt
    let finish ← monoConst name
    withAxes (``Track :: ``UIdx :: opt.axes.toList) fun axes => do
      proof (← start providers axes) finish

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assemble.Reflect
