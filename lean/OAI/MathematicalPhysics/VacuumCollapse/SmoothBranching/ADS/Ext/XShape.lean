module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay
public meta import Lean.Elab.Tactic

/-!
# Canonicalizing the shape of price comparisons

Optional preprocessing before `xpay`.

```
-- x, y : Slip; n : x.page.Next y.page; h : y.x = x.f
xshape [x.x, y.x, x.page, y.page]
xpay x.pos [n, h]
```

Looks into aliases. Given explicit **anchors** for atoms and menus,
tries to unify defeq occurrences of those before applying `xpay`.
Thus, for example, `x.year.x` and `x.x`: write both as `x.x`.
Supply the forms that align with your `xpay` hints.

* Only changes the goal; no modification to hints, no inequality
  reasoning. Relies on `xpay`'s usual price comparison.
* Unfolds definitions at head until reaching supported operations.
  Also whnfs `Fin.val` (as with literal ranks as exponents).
* When hitting an atom, compares by defeq at transparency all
  with anchors of matching head after unfolding. Can fail if e.g.
  a quotient computation is not seen through the head.
  Anchor syntax: a term for the atom itself, e.g. a real weight,
  or a term for a menu. Terms and goal without metavariables.
* Use for prices which are inexpensive to compute/head-normalize
  and test definitional equality on down to the leaves (including
  slot names, aliases, finite indices): avoid hidden major computations
  in concrete expressions, large powers, etc. Prefer sparse anchors for
  atomic expressions, to avoid testing definitional equality at
  composite arithmetic expressions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XShape

set_option autoImplicit false

open Lean Meta Elab Tactic

meta section

/-- Number of trailing arguments to recurse into (except Menu.v, Fin.val). -/
def action? (n : Name) : Option Nat :=
  if [``And, ``LE.le, ``LT.lt, ``GE.ge, ``GT.gt, ``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul,
      ``HDiv.hDiv, ``HPow.hPow, ``Max.max, ``Min.min].contains n then some 2
  else if [``Neg.neg, ``Inv.inv, ``Nat.cast].contains n then some 1
  else if [``OfNat.ofNat, ``OfScientific.ofScientific, ``Menu.v, ``c,
      ``Fin.val].contains n then some 0
  else none

def actionE? (e : Expr) : Option Nat :=
  e.getAppFn.constName?.bind action?

partial def head (e : Expr) : MetaM Expr := withIncRecDepth do
  let e ← whnfCore e
  if (actionE? e).isSome then return e
  if let some e' ← unfoldDefinition? e then head e'
  else return e

structure Alias where
  arg : Expr
  type : Expr
  key : HeadIndex

def aliasOf (x : Expr) : MetaM Alias := do
  if x.hasMVar then throwError "anchor has metavariables"
  let type ← instantiateMVars (← inferType x)
  return ⟨x, type, (← head x).toHeadIndex⟩

abbrev M := StateRefT (Std.HashMap Expr Expr) MetaM

def binary (f : Expr → M Expr) : Expr → M Expr
  | .app (.app h x) y => return mkApp2 h (← f x) (← f y)
  | e => pure e

partial def shape (a : Array Alias) (e : Expr) : M Expr := withIncRecDepth do
  if let some b := (← get)[e]? then return b
  let b ← core
  modify fun s => s.insert e b
  return b
where
  core : M Expr := do
    let u ← head e
    -- Pick an anchor with matching key (reduce and compare only
    -- if the heads already agree in this weak sense).
    for x in a do
      if u.toHeadIndex == x.key then
        if ← isDefEq (← inferType e) x.type <&&> isDefEq e x.arg then return x.arg
    match actionE? u with
    | some 2 => binary (shape a) u
    | some 1 =>
      if let .app f x := u then return .app f (← shape a x)
      else return u
    | some _ =>
      if u.isAppOfArity ``Menu.v 5 then
        let t := u.appFn!
        return mkApp2 t.appFn! (← shape a t.appArg!) u.appArg!
      if u.isAppOfArity ``Fin.val 2 then return ← whnf u
      return u
    | none =>
      if u.rawNatLit?.isSome then return u
      return e

def run (args : Array Term) : TacticM Unit :=
  withMainContext do
    let xs ← args.mapM fun t => elabTerm t none >>= instantiateMVars
    let g ← getMainGoal
    let old ← instantiateMVars (← g.getType)
    if old.hasMVar then throwError "goal has metavariables"
    let e ← withNewMCtxDepth <| withTransparency .all do
      let a ← xs.mapM fun x => aliasOf x
      (shape a old).run' {}
    replaceMainGoal [← withTransparency .all <| g.change e]

end

public meta section

scoped elab &"xshape" " [" args:term,* "]" : tactic =>
  run args.getElems

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XShape
