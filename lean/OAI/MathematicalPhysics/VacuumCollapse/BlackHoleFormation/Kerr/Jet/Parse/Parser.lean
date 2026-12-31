module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.Parse.Operations
public meta import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.Rules

/-!
# Common parser of operations

For differentiated, pricing, and related tactics. See `Jet.Parse.matchOp`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.Parse

set_option autoImplicit false

public meta section

open Lean Meta

/-! ## API -/

/-- Always using real normed spaces in Type with canonical instances.
Cache type and instance arguments to facilitate constructing lemma applications. -/
structure Space where
  ty : Expr
  n : Expr
  s : Expr
  deriving Inhabited

def Space.args (t : Space) : Array Expr := #[t.ty, t.n, t.s]

structure Unary where
  src : Space
  tgt : Space
  f : Expr
  h : Expr
  deriving Inhabited

def Unary.args (u : Unary) : Array Expr := u.src.args ++ u.tgt.args

structure Binary where
  src1 : Space
  src2 : Space
  tgt : Space
  f : Expr
  h : Expr
  deriving Inhabited

def Binary.args (b : Binary) : Array Expr :=
  b.src1.args ++ b.src2.args ++ b.tgt.args

structure Index where
  ty : Expr
  fin : Expr
  deriving Inhabited

def Index.args (i : Index) : Array Expr := #[i.ty, i.fin]

structure Config where
  /-- Additional definition heads allowed for unfolding like `[jet_def]`. -/
  unfold : Name → Bool := fun _ => false
  /-- Also normalize evaluation `f x` of a `Jet`. -/
  jet : Bool := true

/-- Result of parsing `e`. Moving operands `a`, `b`, operations applied to them produce
the input definitionally. The operation itself (`f`, `h`, types) independent of moving
parameters. -/
inductive Op
  /-- `h : Linear f`. -/
  | linear (u : Unary) (a : Expr)
  /-- `h : Joint f`. -/
  | joint (u : Binary) (a b : Expr)
  /-- `h : Bilinear f`. -/
  | bilinear (u : Binary) (a b : Expr)
  /-- `h : ContDiff ℝ ∞ f`. -/
  | smooth (u : Unary) (a : Expr)
  /-- `e` is a function `ι → E`, recurse in the body under the index binder. -/
  | pi (i : Index) (E : Space) (name : Name) (body : Expr)
  /-- Try parsing again with `e'`. `pf` proves `e = e'` (definitional if none). -/
  | change (e' : Expr) (pf : Option Expr := none)
  | atom
  deriving Inhabited

def ctor (n : Name) (args : Array Expr) : Expr := mkAppN (mkConst n) args

private def small (E : Expr) : MetaM Unit := do
  unless ← isDefEq (← inferType E) (.sort 1) do throwError "expected small type"

def Space.ofTy (E : Expr) : MetaM Space := do
  small E
  let n ← synthInstance (mkApp (mkConst ``NormedAddCommGroup [0]) E)
  let semi := mkApp2 (mkConst ``NormedAddCommGroup.toSeminormedAddCommGroup [0]) E n
  let s ← synthInstance (← mkAppOptM ``NormedSpace #[some (mkConst ``Real), some E, none, some semi])
  return ⟨E,n,s⟩

def Index.ofTy (ι : Expr) : MetaM Index := do
  small ι
  return ⟨ι, ← synthInstance (mkApp (mkConst ``Fintype [0]) ι)⟩

abbrev Moving := FVarId → Bool

/-! ## Implementation -/

private def independent (p : Moving) (args : Array Expr) : MetaM Unit := do
  unless args.all (!·.hasAnyFVar p) do throwError "moving"

private def closed (e : Expr) : MetaM Expr := do
  let e ← instantiateMVars e
  if ← hasAssignableMVar e then throwError "metavariables"
  return e

private def checkIndex (p : Moving) (ι : Expr) : MetaM Index := do
  independent p #[ι]
  let i ← Index.ofTy ι
  let i : Index := ⟨← closed i.ty, ← closed i.fin⟩
  independent p i.args
  return i

private def checkSpace (p : Moving) (E : Expr) : MetaM Space := do
  independent p #[E]
  let t ← Space.ofTy E
  let t : Space := ⟨← closed t.ty, ← closed t.n, ← closed t.s⟩
  independent p t.args
  return t

private def assignInstances (ms : Array Expr) (bis : Array BinderInfo) : MetaM Unit := do
  for m in ms, bi in bis do
    if bi.isInstImplicit && (← instantiateMVars m).hasMVar then
      let ty ← instantiateMVars (← inferType m)
      let inst ← synthInstance ty
      unless ← isDefEq m inst do throwError "failed to assign instance"

private def applyRule (p : Moving) (e : Expr) (r : Rule) : MetaM Op := do
  let f := e.getBoundedAppFn r.kind.slots
  independent p #[f]
  let th ← mkConstWithFreshMVarLevels r.lemmaName
  let (ms,bis,type) ← forallMetaTelescope (← inferType th)
  unless ← isDefEq f type.appArg!.eta do throwError "mismatch"
  assignInstances ms bis
  let mut h ← closed (mkAppN th ms)
  if r.kind == .isLinear then h ← mkAppM ``linear #[f,h]
  if r.kind == .isBilinear then h ← mkAppM ``bilinear #[f,h]
  h ← closed h
  independent p #[h]
  let .forallE _ E F _ ← whnf (← inferType f) | throwError "not forall"
  if F.hasLooseBVars then throwError "dependent"
  let src ← checkSpace p E
  if r.kind.slots == 1 then
    let op := if r.kind == .smooth then Op.smooth else Op.linear
    return op ⟨src, ← checkSpace p F, f, h⟩ e.appArg!
  let .forallE _ B G _ ← whnf F | throwError "not forall"
  if G.hasLooseBVars then throwError "dependent"
  let op := if r.kind == .joint then Op.joint else Op.bilinear
  return op ⟨src, ← checkSpace p B, ← checkSpace p G, f, h⟩ e.appFn!.appArg! e.appArg!

private def parseLambda (p : Moving) (e : Expr) : MetaM Op := do
  let .forallE n ι E _ ← inferType e | throwError "not forall"
  if E.hasLooseBVars then throwError "dependent"
  return .pi (← checkIndex p ι) (← checkSpace p E) n e.bindingBody!

/-- View a trailing constant argument as array indexing, if types allow. -/
private def peel (p : Moving) (f i : Expr) : MetaM Op := do
  let ty ← whnf (← inferType f)
  -- Also support matrix indexing if Matrix.row operations are enabled. Do not
  -- conflate matrix and function types when emitting norm estimates.
  -- Use the very same certificate: elementwise norm, hence definitionally the same.
  let funTy ← if ty.isAppOfArity ``Matrix 3 &&
                  (ruleExt.getState (← getEnv)).contains ``Matrix.row then
                withTransparency .default <| whnf ty
              else pure ty
  let .forallE _ ι E _ := funTy | throwError "not forall"
  if E.hasLooseBVars then throwError "dependent"
  let idx ← checkIndex p ι
  let tgt ← checkSpace p E
  let src ← if ty.isForall then checkSpace p (← mkArrow ι E) else checkSpace p ty
  let fn := mkLambda `f .default src.ty (mkApp (.bvar 0) i)
  let h := ctor ``index (tgt.args ++ idx.args ++ #[i])
  return .linear ⟨src,tgt,fn,h⟩ f

private def cheap? (e : Expr) : Option Expr :=
  let head := e.getAppFn
  match head with
  | .letE _ _ v b _ => some (mkAppN (b.instantiate1 v) e.getAppArgs)
  | .mdata _ h => some (mkAppN h e.getAppArgs)
  | .lam .. => if e.isApp then some e.headBeta else none
  | _ =>
    if e.isAppOfArity ``Prod.fst 3 && e.appArg!.isAppOfArity ``Prod.mk 4 then
      some e.appArg!.appFn!.appArg!
    else if e.isAppOfArity ``Prod.snd 3 && e.appArg!.isAppOfArity ``Prod.mk 4 then
      some e.appArg!.appArg!
    else none

private def allow (cfg : Config) (n : Name) : CoreM Bool := do
  return cfg.unfold n || (unfoldExt.getState (← getEnv)).contains n

private def runLemma (e : Expr) (n : Name) : MetaM Op := do
  let th ← mkConstWithFreshMVarLevels n
  let (ms,bis,type) ← forallMetaTelescope (← inferType th)
  unless ← isDefEq e type.appFn!.appArg! do throwError "run mismatch"
  assignInstances ms bis
  return .change (← instantiateMVars type.appArg!) (some (← closed (mkAppN th ms)))

private def runLemmas : Name → List Name
  | ``Jet.of => [``run_of]
  | ``Jet.const => [``run_const]
  | ``Jet.coord => [``run_coord]
  | ``Jet.post => [``run_post]
  | ``Jet.pair => [``run_pair]
  | ``Jet.fst => [``run_fst]
  | ``Jet.snd => [``run_snd]
  | ``Jet.pi => [``run_pi]
  | ``Jet.get => [``run_get]
  | ``Jet.ap => [``run_ap]
  | ``Finset.sum => [``run_sum]
  | ``OfNat.ofNat => [``run_zero, ``run_one, ``run_ofNat]
  | ``Neg.neg => [``run_neg]
  | ``HAdd.hAdd => [``run_add]
  | ``HSub.hSub => [``run_sub]
  | ``HSMul.hSMul => [``run_smul, ``run_real_smul, ``run_nsmul, ``run_zsmul]
  | ``HMul.hMul => [``run_mul]
  | ``HPow.hPow => [``run_pow]
  | ``Nat.cast => [``run_natCast]
  | ``Int.cast => [``run_intCast]
  | _ => []

private def parseRun (cfg : Config) (e : Expr) : MetaM Op := do
  let .app (.app (.app fn f) i) x := e | return .atom
  if let some f' := cheap? f then return .change (mkApp3 fn f' i x)
  if f.isAppOfArity ``Jet.mk 6 then
    return .change (mkApp2 f.appFn!.appArg! i x)
  let .const n _ := f.getAppFn | return .atom
  for lem in runLemmas n do
    if let some op ← observing? (runLemma e lem) then return op
  if ← allow cfg n then
    if let some f' ← unfoldDefinition? f (ignoreTransparency := true) then
      return .change (mkApp3 fn f' i x)
  return .atom

private partial def matchRule (p : Moving) (e : Expr) : MetaM (Option Op) :=
  withIncRecDepth do
    let .const n _ := e.getAppFn | return none
    let rules := (ruleExt.getState (← getEnv)).getD n []
    for r in rules do
      if e.getAppNumArgs == r.nargs + r.kind.slots then
        if let some op ← observing? (applyRule p e r) then return some op
    -- Smoothness extends to iterated fderiv of a smooth registered unary operation.
    if e.isAppOfArity ``fderiv 12 then
      observing? do
        unless ← isDefEq (e.getArg! 0) (mkConst ``Real) do throwError "not real"
        let f := e.appFn!
        let a := e.appArg!
        independent p #[f]
        let some (.smooth g _) ← matchRule p (mkApp f.appArg! a)
          | throwError "not a smooth operation"
        let h := ctor ``fderiv_cd (g.args ++ #[g.f, g.h])
        return .smooth ⟨g.src, ← checkSpace p (← inferType e), f, h⟩ a
    else
      return none

/-- Parse one operation. Call after handling constants (independent of moving variables).
Caller gives expression in the current context, and traveling variable(s) (solve
smoothness: point being varied; asymptotic calculations: implicit ultrafilter index).
See `Op`. Typically at a `change`, recurse on the new expression.

Assumes clean ordinary syntax with canonical normed space structures. Constructs raw
proof terms. Avoid metavariables, exotic notation, type mismatches, etc.; unsupported
uses may get kernel errors or other poor behavior. -/
def matchOp (cfg : Config) (p : Moving) (e : Expr) : MetaM Op :=
  withTransparency .implicit <| withNewMCtxDepth do
    if let some e' := cheap? e then return .change e'
    if e.isLambda then return (← observing? (parseLambda p e)).getD .atom
    if cfg.jet && e.isAppOfArity ``Jet.run 7 then return ← parseRun cfg e
    if let .const n _ := e.getAppFn then
      if let some op ← matchRule p e then return op
      if (cfg.jet && n == ``Jet.out) || (← allow cfg n) then
        if let some e' ← unfoldDefinition? e (ignoreTransparency := true) then
          return .change e'
    if let .app f i := e then
      if !i.hasAnyFVar p then
        if let some op ← observing? (peel p f i) then return op
    return .atom

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.Parse
