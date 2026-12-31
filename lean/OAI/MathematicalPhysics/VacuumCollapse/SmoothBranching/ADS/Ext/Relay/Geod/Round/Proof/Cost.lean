module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.KSize
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Cloud.ExteriorBaseRGrow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Cloud.RFast
meta import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.KSize
meta import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Cloud.ExteriorBaseRGrow
meta import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Cloud.RFast

/-!
# Conveniences for cloud cost estimates

A tactic `cost [hints]` in the round calculation. Similar to `rfast`.
`cost!` uses `rgrow` instead.
With `cost +size [hints]`, generate extra inequalities involving
Cartesian sizes, as in `ksize`. Some preprocessing to help recognize
atoms across the hints, e.g., modulo defeq implicit arguments.

Like the tools it calls, assumes ordinary syntax and instance
choices. Fully determined terms; binary operations on K have
K operands (except powers, with natural exponents). The extra
generated size facts should involve only supported types too.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod.Round.Proof

set_option autoImplicit false

meta section

open Lean Meta ZoomCalc ZoomCalc.Cloud

namespace Cost

structure Context where
  drop : Expr
  sizes : Bool

structure State where
  seen : Std.HashMap Expr Expr := {}
  extra : Array Expr := #[]

abbrev M := ReaderT Context (StateRefT State CanonM)

def wrap (e : Expr) : M Expr := do
  return ← mkLambdaFVars #[(← read).drop] e

def addHint (e : Expr) : M Unit := do
  let p ← wrap (← inferType e)
  let h := mkApp2 (mkConst ``Fell.of_forall) p (← wrap e)
  modify fun s => { s with extra := s.extra.push h }

/-- Normalize at (would-be) arithmetic atoms and subexpressions
and request size facts about them. Not recursive under lambda. -/
partial def visit (e : Expr) : M Expr := do
  let e := e.consumeMData
  if let some r := (← get).seen[e]? then return r
  let n := e.getAppFn.constName
  let binary := #[``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul, ``HDiv.hDiv, ``Max.max, ``Min.min]
  let unary := #[``Neg.neg, ``Inv.inv, ``abs, ``K.sqrt]
  let twoApps := e.isApp && e.appFn!.isApp
  let r ←
    if binary.contains n && twoApps then
      let f := e.appFn!
      pure (mkApp2 f.appFn! (← visit f.appArg!) (← visit e.appArg!))
    else if unary.contains n && e.isApp then
      pure (mkApp e.appFn! (← visit e.appArg!))
    else if n == ``HPow.hPow && twoApps then
      pure (mkApp2 e.appFn!.appFn! (← visit e.appFn!.appArg!) e.appArg!)
    else pure e
  let r ← canon r
  if (← read).sizes && !(← get).seen.contains r then
    for h in ← KSize.extra r do addHint h
  modify fun s => { s with seen := (s.seen.insert e r).insert r r }
  return r

def atDrop (p : Expr) : M Expr := do
  return ← Core.betaReduce (mkApp p (← read).drop)

/-- Parse the forms used in our estimates (K comparisons; ordinary
syntax for arithmetic connectives/operations with homogeneous K
operands and natural powers). -/
partial def norm (top : Bool) (p : Expr) : M Expr := do
  checkSystem "round-cost"
  let p := p.consumeMData
  let n := p.getAppFn.constName
  if #[``And, ``Or].contains n then
    return mkApp2 p.appFn!.appFn! (← norm top p.appFn!.appArg!) (← norm top p.appArg!)
  if n == ``Not then return mkApp p.appFn! (← norm top p.appArg!)
  if top && n == ``Fell then return mkApp p.appFn! (← wrap (← norm false (← atDrop p.appArg!)))
  if top && #[``CBound, ``CSame, ``CStrict, ``CLittle].contains n then
    return mkApp2 p.appFn!.appFn!
      (← wrap (← visit (← atDrop p.appFn!.appArg!)))
      (← wrap (← visit (← atDrop p.appArg!)))
  if !top && #[``Eq, ``Ne, ``LE.le, ``LT.lt, ``GE.ge, ``GT.gt].contains n &&
      (← whnfR (p.getArg! 0)).isAppOf ``K then
    return mkApp2 p.appFn!.appFn! (← visit p.appFn!.appArg!) (← visit p.appArg!)
  return p

def hint (h : Expr) : M Expr := do
  let p ← instantiateMVars (← inferType h)
  unless ← isProp p do throwError "not a proof"
  let p ← norm true (← Core.betaReduce p)
  return ← mkExpectedTypeHint h p

def prep (p : Expr) (hs : Array Expr) : M (Expr × Array Expr) := do
  let q ← norm true (← Core.betaReduce p)
  let mut ks ← hs.mapM hint
  let mut i := 0
  repeat
    let some h := (← get).extra[i]? | break
    if i >= 500 then throwError "too many size facts"
    ks := ks.push (← hint h)
    i := i + 1
  return (q, ks)

def prove (p : Expr) (hs : Array Expr) (sizes real : Bool) : MetaM Expr := do
  let p ← instantiateMVars p
  unless ← isProp p do throwError "not a proposition"
  withNewMCtxDepth do
    let (q, ks) ← withLocalDecl `d .instImplicit (mkConst ``Drop) fun drop =>
      Canonicalizer.CanonM.run' (((prep p hs).run {drop, sizes}).run' {})
    if real then RGrow.prove q ks else RFast.prove q ks

end Cost

open Elab Tactic

public section

scoped syntax "cost!" (" + " &"size")? " [" term,* "]" : tactic
scoped syntax &"cost" (" + " &"size")? " [" term,* "]" : tactic

/-- Constructor inside `Fell`: for structures of independent Prop fields. -/
scoped elab "rainmk" : tactic => liftMetaTactic fun goal => goal.withContext do
  let type := (← instantiateMVars (← goal.getType)).consumeMData.headBeta
  unless type.isAppOfArity ``Fell 1 do throwError "expected Fell, got {type}"
  let (ctor, claim, steps) ← withLocalDecl `d .instImplicit (mkConst ``Drop) fun d => do
    let p ← whnf (mkApp type.appArg! d)
    let some (nm, us) := p.getAppFn.const? | throwError "expected structure"
    unless isStructure (← getEnv) nm do throwError "expected structure"
    let c := getStructureCtor (← getEnv) nm
    let f := mkAppN (mkConst c.name us) p.getAppArgs
    let t ← inferType f
    let wrap := fun e => mkLambdaFVars #[d] e
    let mut steps := #[]
    let mut r := t
    for _ in [:c.numFields] do
      let .forallE name a b _ := r | throwError "unexpected field"
      if b.hasLooseBVars || !(← isProp a) then throwError "expected independent proof fields"
      steps := steps.push (name, ← wrap a, ← wrap b)
      r := b
    return (← wrap f, ← wrap t, steps)
  let mut proof := mkApp2 (mkConst ``Fell.of_forall) claim ctor
  let mut goals := #[]
  for (name, a, b) in steps do
    let h ← mkFreshExprSyntheticOpaqueMVar (mkApp (mkConst ``Fell) a) name
    goals := goals.push h.mvarId!
    proof := mkApp4 (mkConst ``Fell.mp) a b h proof
  goal.assign proof
  return goals.toList

private def runCost (hs : Syntax.TSepArray `term ",") (sizes real : Bool) : TacticM Unit :=
  closeMainGoalUsing `cost fun p _ => do
    let hints ← hs.getElems.mapM fun h => do instantiateMVars (← elabTerm h none)
    Cost.prove p hints sizes real

elab_rules : tactic
| `(tactic| cost $[+ size%$sizes]? [$hs,*]) => runCost hs sizes.isSome false
| `(tactic| cost! $[+ size%$sizes]? [$hs,*]) => runCost hs sizes.isSome true

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod.Round.Proof
