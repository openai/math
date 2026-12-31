module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.Parse.Parser
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.AD.Reads
public meta import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.Parse.Parser

/-!
# Pointwise symbolic differentiation

Calculate Reads proofs recursively over the common parser's operations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.AD

set_option autoImplicit false

public meta section

open Lean Meta Parse SmoothBranching.Ultra

/-! ## Proof generation

Raw proof terms as in the parser. Assumes canonical instances throughout and
metavariable-free input.

Work at one index `i`, with `x` free, abstracting `x` in operands when applying the rules.
Results are proofs (not containing `x`); this keeps the invariant that they can be pasted
directly into the parent rule, even when the expression has gone through normalization.
Maintain a flag when the returned derivative is written as constant zero. This lets us
suppress some product-rule terms, and do no differentiation in the quiet (pure smoothness)
case. Use a cache scoped to the current local context, e.g. to handle let expressions.
-/

private inductive Dir
  | quiet
  | d (Z : Expr)
  | p (k : Expr)

private structure Ctx where
  z : Expr
  i : Expr
  x : Expr -- free variable of type Loc
  dir : Dir

private def loc (z i : Expr) := ctor ``Zone.Loc #[z, i]

private def Ctx.mov (c : Ctx) : Moving := fun v => v == c.x.fvarId!

private def Ctx.lam (c : Ctx) (e : Expr) : Expr :=
  mkLambda `x .default (loc c.z c.i) (e.abstract #[c.x])

private def Ctx.Z (c : Ctx) : Expr :=
  match c.dir with
  | .quiet => ctor ``quiet #[c.z]
  | .d Z => Z
  | .p k => ctor ``basis #[c.z, k]

private def Ctx.args (c : Ctx) : Array Expr := #[c.z, c.i, c.Z]

private structure Result where
  pf : Expr -- Reads Z _ da
  zero : Bool -- da is fun _ => 0
  deriving Inhabited

/-- Derivative expression as a function of x. -/
private def Result.da (r : Result) : MetaM Expr := do
  let t ← inferType r.pf
  unless t.isAppOfArity ``Reads 8 do throwError "bad Reads proof"
  return t.appArg!

private def constResult (c : Ctx) (E : Space) (e : Expr) : Result :=
  ⟨ctor ``constant (c.args ++ E.args ++ #[e]), true⟩

private def coordResult (c : Ctx) : Result :=
  match c.dir with
  | .quiet => ⟨ctor ``coord0 #[c.z, c.i], true⟩
  | .d _ => ⟨ctor ``coord c.args, false⟩
  | .p k => ⟨ctor ``coordP #[c.z, c.i, k], false⟩

private def atomResult (c : Ctx) (E : Space) (f : Expr) : Result :=
  match c.dir with
  | .quiet => ⟨ctor ``atom0 (#[c.z, c.i] ++ E.args ++ #[f]), true⟩
  | .d _ => ⟨ctor ``atom (c.args ++ E.args ++ #[f]), false⟩
  | .p k => ⟨ctor ``atomP (#[c.z, c.i] ++ E.args ++ #[k, f]), false⟩

private def unary (c : Ctx) (n n₀ : Name) (args : Array Expr)
    (a : Expr) (r : Result) : MetaM Result := do
  let start := c.args ++ args ++ #[c.lam a]
  if r.zero then
    return ⟨ctor n₀ (start.push r.pf), true⟩
  else
    return ⟨ctor n (start ++ #[← r.da, r.pf]), false⟩

private def binary (c : Ctx) (isBil : Bool) (u : Binary) (a b : Expr)
    (r s : Result) : MetaM Result := do
  let start := c.args ++ u.args ++ #[u.f, u.h, c.lam a]
  let f := fun n mid => ctor n (start ++ mid ++ #[r.pf, s.pf])
  let b := c.lam b
  if r.zero && s.zero then
    return ⟨f (if isBil then ``bil0 else ``joint0) #[b], true⟩
  else if isBil && r.zero then
    return ⟨f ``bilR #[b, ← s.da], false⟩
  else if isBil && s.zero then
    return ⟨f ``bilL #[← r.da, b], false⟩
  else
    return ⟨f (if isBil then ``bil else ``joint) #[← r.da, b, ← s.da], false⟩

private def array (c : Ctx) (idx : Parse.Index) (E : Space) (n : Name)
    (j a : Expr) (r : Result) : MetaM Result := do
  let lam := fun e : Expr => mkLambda n .default idx.ty (e.abstract #[j])
  let start := c.args ++ E.args ++ idx.args ++ #[lam (c.lam a)]
  if r.zero then
    return ⟨ctor ``pi0 (start.push (lam r.pf)), true⟩
  else
    return ⟨ctor ``pi (start ++ #[lam (← r.da), lam r.pf]), false⟩

private def spaceAt (e : Expr) (pos : Nat) : Space :=
  ⟨e.getArg! pos, e.getArg! (pos+1), e.getArg! (pos+2)⟩

/-- Atomic cases. Quiet mode takes any field as an atom right away. When computing
derivatives we still take of/post early, but otherwise allow parsing first to find
constructor and algebraic-operation cases. -/
private def atom? (c : Ctx) (e : Expr) (early : Bool) : MetaM (Option Result) := do
  if e.isAppOfArity ``Subtype.val 3 then
    if ← isDefEq e.appArg! c.x then return some (coordResult c)
  if e.isAppOfArity ``Jet.run 7 then
    let f := e.getArg! 4
    if early && !(c.dir matches .quiet) && !f.isAppOf ``Jet.of && !f.isAppOf ``Jet.post then
      return none
    if !e.appFn!.hasAnyFVar c.mov && (← isDefEq e.appArg! c.x) &&
        (← isDefEq (e.getArg! 0) c.z) && (← isDefEq (e.getArg! 5) c.i) then
      return some (atomResult c (spaceAt e 1) f)
  return none

private def arith? (c : Ctx) (E : Space) (e : Expr) :
    MetaM (Option (Expr × (Result → MetaM Result))) := do
  let isPow := e.isAppOfArity ``HPow.hPow 6
  unless isPow || e.isAppOfArity ``HDiv.hDiv 6 do return none
  let real := mkConst ``Real
  let ty := if isPow then mkConst ``Nat else real
  unless (← isDefEq E.ty real) && (← isDefEq (e.getArg! 0) real) &&
      (← isDefEq (e.getArg! 1) ty) do return none
  let b := e.appArg!
  if b.hasAnyFVar c.mov then return none
  let a := e.appFn!.appArg!
  if isPow then
    return some (a, unary c ``pow ``pow0 #[b] a)
  let f := mkLambda `r .default real (mkApp2 e.appFn!.appFn! (.bvar 0) b)
  if f.hasAnyFVar c.mov then return none
  let args := E.args ++ E.args ++ #[f, ctor ``divLinear #[b]]
  return some (a, unary c ``AD.linear ``linear0 args a)

private abbrev Cache := Std.HashMap Expr Result

private partial def visit (c : Ctx) (E : Space) (e : Expr) :
    StateRefT Cache MetaM Result := withIncRecDepth do
  if !e.hasAnyFVar c.mov then return constResult c E e
  if let some r := (← getThe Cache)[e]? then return r
  let r ← go ()
  modify (·.insert e r)
  return r
where
  go (_ : Unit) : StateRefT Cache MetaM Result := do
    if let some r ← atom? c e true then return r
    match ← matchOp {} c.mov e with
    | .change a h? =>
      let r ← visit c E a
      if let some h := h? then
        return { r with pf := ctor ``changeVal (c.args ++ E.args ++
            #[c.lam e, c.lam a, ← r.da, c.lam h, r.pf]) }
      return r
    | .linear u a =>
      unary c ``AD.linear ``linear0 (u.args ++ #[u.f, u.h]) a (← visit c u.src a)
    | .smooth u a =>
      unary c ``chain ``chain0 (u.args ++ #[u.f, u.h]) a (← visit c u.src a)
    | .joint u a b =>
      binary c false u a b (← visit c u.src1 a) (← visit c u.src2 b)
    | .bilinear u a b =>
      binary c true u a b (← visit c u.src1 a) (← visit c u.src2 b)
    | .pi idx space n body =>
      let cache ← getThe Cache
      withLocalDeclD n idx.ty fun j => do
        let a := body.instantiate1 j
        let r ← visit c space a
        set cache
        array c idx space n j a r
    | .atom =>
      if let some r ← atom? c e false then return r
      if let some (a, k) ← arith? c E e then
        k (← visit c E a)
      else
        throwError "jet tactic does not know this expression:{indentExpr e}"

private def calculate (z i : Expr) (dir : Dir) (E : Space) (f : Expr) : MetaM Result :=
  withLocalDeclD `x (loc z i) fun x => withTransparency .implicit do
    let c := { z, i, x, dir : Ctx }
    let r ← (visit c E (.app f x)).run' {}
    if r.pf.hasAnyFVar c.mov then throwError "unexpected dependency"
    return r

/-! ## Entry points -/

private def finish (pf : Expr) : MetaM Expr := do
  let pf ← instantiateMVars pf
  if ← hasAssignableMVar pf then throwError "unexpected metavariables"
  if (← getEnv).isExporting then check pf
  return pf

def solveSmooth (g : MVarId) : MetaM Unit :=
  g.withContext do
    let pf ← withNewMCtxDepth do
      let target ← instantiateMVars (← g.getType)
      forallTelescope target fun xs t => do
        let t := t.consumeMData
        unless t.isAppOfArity ``Zone.Smooth 6 do throwError "expected a Zone.Smooth goal"
        let z := t.getArg! 0
        let i := t.getArg! 1
        let E := spaceAt t 2
        let f := t.appArg!
        let r ← calculate z i .quiet E f
        let pf := ctor ``AD.smooth (t.getAppArgs.push r.pf)
        finish (← mkLambdaFVars xs pf)
    unless ← g.checkedAssign pf do throwError "failed to assign smoothness"

private def runs (z : Expr) (E : Space) (f i : Expr) :=
  ctor ``Jet.run (#[z] ++ E.args ++ #[f, i])

/- simp aggressively caches. Don't pick up incidental local instances under binders.
As elsewhere we assume canonical spaces, now synthesizable already on entry to simp
(instances are filtered by the simp index cutoff). This can also help TC caching. -/

private def baseInsts {α : Type} (cut : Nat) (act : MetaM α) : MetaM α := do
  let lctx ← getLCtx
  let insts := (← getLocalInstances).filter fun i =>
    i.fvar.isFVar && (lctx.find? i.fvar.fvarId!).any (·.index < cut)
  withLCtx lctx insts act

/- Rewrite D or P, with a guard to leave a derivative on an atom. Used as a post simproc:
think of first computing derivatives on subexpressions, then applying this at a node.
Further rewriting in the result can also handle derivatives that were hidden (e.g. by
a jet_def). As with other simp lemmas one must use this sensibly to avoid loops. -/

private def rewrite (cut : Nat) (e : Expr) : MetaM Simp.Step :=
  withConfig (fun _ => {}) <| withNewMCtxDepth do
    let e ← instantiateMVars e
    let isP := e.isAppOfArity ``Jet.P 6
    unless isP || e.isAppOfArity ``Jet.D 6 do return .continue
    let z := e.getArg! 0
    let E := spaceAt e 1
    let k := e.getArg! 4
    let dir := if isP then Dir.p k else Dir.d k
    let Z := if isP then ctor ``basis #[z, k] else k
    let f := e.appArg!
    let ty := mkConst ``UIdx
    let pf? ← withLocalDecl `inst .instImplicit ty fun i => do
      let r ← baseInsts cut <| calculate z i dir E (runs z E f i)
      if (r.pf.isAppOf ``atom || r.pf.isAppOf ``atomP) && r.pf.appArg! == f then
        return none
      let da ← r.da
      if da.eta == runs z E e i then return none
      let lam := fun b : Expr => mkLambda `inst .instImplicit ty (b.abstract #[i])
      let h := ctor ``AD.eq (#[z, i, Z] ++ E.args ++ #[f, da, r.pf])
      return some <| ctor ``swap (#[z] ++ E.args ++ #[e, lam da, lam h])
    let some pf := pf? | return .continue
    let pf ← finish pf
    return .visit { expr := (← inferType pf).appArg!, proof? := some pf }

simproc_decl diffD (@Jet.D _ _ _ _ _ _) := fun e => do
  rewrite (← Simp.getContext).lctxInitIndices e

simproc_decl diffP (@Jet.P _ _ _ _ _ _) := fun e => do
  rewrite (← Simp.getContext).lctxInitIndices e

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.AD
