module

public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.Costs

/-!
# Tactic `lin_simp` and rule registration
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Nonstandard

open OAI.NumberTheory.Transcendence.Groups Matrix

public meta section

open Lean Meta Elab Tactic LinearCosts

/-- Make `foo.linBill` and `foo.linRule` (the latter, a lemma usable in
`lin_simp`) from the eventual theorem `foo`.

Use the relative name `foo` exactly as in the declaration. As this
expands into regular Lean declarations, don't have any required section
variables in scope. -/
scoped macro "lin_bill " id:ident : command => do
  let bill := mkIdent (id.getId ++ `linBill)
  let rule := mkIdent (id.getId ++ `linRule)
  `(
    noncomputable def $bill:ident := make_bill% $id
    theorem $rule:ident : lin_rule_type% $id $bill := by lin_from_receipt
  )

/-- Derive `lin_simp` rules, registered with `linStar`, from the named
eventual theorems. See also `lin_bill`. -/
scoped macro "lin_rule " ids:ident,+ : command => do
  let cmds ← ids.getElems.mapM fun id => do
    let rule := mkIdent (id.getId ++ `linRule)
    `(
      lin_bill $id
      attribute [linStar] $rule
    )
  return ⟨mkNullNode (cmds.map (·.raw))⟩

namespace LinearCosts

/--
Rewrite any `redeem` application that used `hyp` for credit, instead
requesting that particular bill from our finite budget. Require
settlement to remove all occurrences of `hyp`.

The input expressions are typed in context extended by `hyp`. We
take the bill from a fully applied `redeem`, checking that the bill
itself uses only our base context variables. Thus the bill expression
is valid in our context (same typing after removing unused variables).
We replace proofs by proofs of the same proposition and hence the
result is defeq, in the extended context, but also can restrict back
to base context.
-/
def settle (w : Expr) (hyp : FVarId) (es : Array Expr) : MetaM (Array Expr) := do
  let visit (e : Expr) : StateRefT (Std.HashMap Expr Expr) MetaM Bool := do
    if e.isAppOfArity ``redeem 3 && e.appArg!.consumeMData == .fvar hyp then
      if !(← get).contains e then
        unless e.appFn!.appFn!.appArg!.consumeMData == w do
          throwError "Wrong world for settlement"
        let b := e.appFn!.appArg!
        if b.hasLooseBVars || b.containsFVar hyp then
          throwError "Bill depends on local hypotheses"
        let pf ← Budget.request (mkApp (mkConst ``Bill.event) b)
        modify fun m => m.insert e (mkApp3 (mkConst ``Receipt.mk) w b pf)
      return false
    return e.hasFVar
  let (_, m) ← (es.forM fun (e : Expr) => e.forEach' visit).run {}
  es.mapM fun (e : Expr) => do
    let r := e.replace (m[·]?)
    if r.containsFVar hyp then throwError "Unresolved credit"
    return r

def run (g : MVarId) (ctx : Simp.Context) (simprocs : Simp.SimprocsArray) :
    MetaM MVarId := g.withContext do
  let (_, w, _) ← Budget.inScope
  let target ← instantiateMVars (← g.getType)
  if target.hasExprMVar then throwError "Expected a fully specified goal"
  let (x, es) ← withLocalDecl `credit .instImplicit (mkApp (mkConst ``Credit) w) fun x => do
    let (r, _) ← simp target ctx simprocs
    let es := if let some p := r.proof? then #[r.expr, p] else #[r.expr]
    let es ← es.mapM instantiateMVars
    if es.any Expr.hasExprMVar then throwError "Incomplete simplification proof"
    return (x.fvarId!, es)
  match ← settle w x es with
  | #[r] => g.replaceTargetDefEq r
  | #[r,p] => g.replaceTargetEq r p
  | _ => throwError "Wrong settlement size"

end LinearCosts

open Parser.Tactic in
/-- Simplify goal with the lemmas and simprocs tagged `linStar`,
including those from `lin_rule`. Optional `only` (omit the default
set). Optional extra simp arguments like `[foo]`.

As with `‡` this is only in `eventually` scope and **don't** use
inside another simplification. Likewise don't use `‡`, `transfer`
etc. in the simp arguments of `lin_simp`.

Does NOT close goals, just replaces the goal by the simplified one. -/
scoped syntax (name := linSimp) "lin_simp" (&" only")? (simpArgs)? : tactic

@[tactic linSimp] def evalLinSimp : Tactic := fun stx => withMainContext do
  let (thms, procs) ←
    if !stx[1].isNone then pure ({}, {})
    else do
      let some ext ← getSimpExtension? `linStar | throwError "No linStar"
      let some sp ← Simp.getSimprocExtension? `linStar | throwError "No linStar simprocs"
      pure (←ext.getTheorems, ←sp.getSimprocs)
  let ctx ← Simp.mkContext
    { dsimp := false, implicitDefEqProofs := false }
    #[thms] (← getSimpCongrTheorems)
  let args := if stx[2].isNone then stx[2] else stx[2][0]
  let c ← elabSimpArgs args ctx #[procs] false .simp
  replaceMainGoal [← LinearCosts.run (← getMainGoal) c.ctx c.simprocs]

/-- Replace the goal `P` by `Q₁ → ... → Qₙ → P`, using
supplied proofs of each `Qᵢ`. -/
scoped elab "lin_hyps " "[" hs:term,* "]" : tactic => withMainContext do
  let proofs ← hs.getElems.mapM fun h => do
    let p ← Term.elabTermAndSynthesize h none
    if p.hasExprMVar then throwErrorAt h "Expected complete proof"
    return p
  let t ← Move.goalWith (← getMainTarget) proofs
  let m ← mkFreshExprSyntheticOpaqueMVar t
  Budget.assignGoal (← getMainGoal) (mkAppN m proofs)
  replaceMainGoal [m.mvarId!]

open Parser.Tactic in
/-- Run `lin_simp` then `transfer`. Proofs named in brackets (optional)
are first used via `lin_hyps`. Unlike `transfer`, the hypotheses
are **not** introduced in the final goal. -/
scoped syntax "lin_transfer" optConfig (" [" term,* "]")? : tactic

open Parser.Tactic in
macro_rules
  | `(tactic| lin_transfer $cfg:optConfig) =>
    `(tactic| (lin_simp; transfer $cfg:optConfig))
  | `(tactic| lin_transfer $cfg:optConfig [$hs,*]) =>
    `(tactic| (lin_hyps [$hs,*]; lin_simp; transfer $cfg:optConfig))

end

end OAI.AlgebraicGeometry.ZilberPink.Nonstandard
