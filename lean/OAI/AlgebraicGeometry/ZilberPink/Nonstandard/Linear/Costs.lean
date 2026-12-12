module

public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.IndexSet

/-!
# Billing simplifications

The eventual version of paying a simp fee. The tactic has all the
restrictions of `‡`; in particular **don't** put inside other
simplifications! But we can support applying simp theorems inside
`lin_simp` itself when each rewrite needs to pay a fee: run the
simplification first, with a hypothesis that is used at all the
necessary sites, then resolve these uses via `‡`.

-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Nonstandard

open OAI.NumberTheory.Transcendence.Groups Matrix

namespace LinearCosts

open Filter

structure Bill where
  p : World → Prop
  event : ∀ᶠ M in World.good, p M

class Receipt (M : World) (b : Bill) : Prop where
  paid : b.p M

/-- Temporary hypothesis during simplification. -/
class Credit (M : World) : Prop where
  receipts : ∀ b, Receipt M b

/-- Make all receipts available given credit. -/
instance redeem (M : World) (b : Bill) [Credit M] : Receipt M b :=
  Credit.receipts b

end LinearCosts

register_simp_attr linStar

public meta section

open Lean Meta Elab Tactic

namespace LinearCosts

/-- Build the function returning a Bill, from a lemma in the form
`∀ ...params..., ∀ᵂ M, ...`. -/
scoped elab "make_bill% " id:ident : term => do
  let n ← realizeGlobalConstNoOverloadWithInfo id
  let c ← mkConstWithFreshMVarLevels n
  forallTelescope (← inferType c) fun xs t => do
    let p ← Budget.expect t
    mkLambdaFVars xs (← mkAppM ``Bill.mk #[p, mkAppN c xs])

scoped elab "lin_rule_type% " id:ident ppSpace bill:ident : term => do
  let n ← realizeGlobalConstNoOverloadWithInfo id
  let b ← realizeGlobalConstNoOverloadWithInfo bill
  let c ← mkConstWithFreshMVarLevels n
  forallTelescope (← inferType c) fun xs t => do
    let p ← Budget.expect t
    let bf ← mkConstWithFreshMVarLevels b
    let expected ← mkForallFVars xs (mkConst ``Bill)
    unless ← isDefEq (← inferType bf) expected do
      throwError "Unexpected bill type"
    let bill := mkAppN bf xs
    unless ← isDefEq (mkApp (mkConst ``Bill.p) bill) p do
      throwError "Unexpected bill proposition"
    withLocalDecl `M .instImplicit (mkConst ``World) fun w => do
      let out ← mkAppOptM ``Receipt #[w,bill]
      withLocalDecl `r .instImplicit out fun r =>
        mkForallFVars (xs ++ #[w,r]) ((mkApp p w).headBeta)

/-- Discharge generated theorem: introduce parameters until the receipt. -/
scoped elab "lin_from_receipt" : tactic => liftMetaTactic fun g => do
  let mut g := g
  repeat
    unless (← g.getType).isForall do throwError "Missing receipt"
    let (x,g') ← g.intro1
    g := g'
    let done ← g.withContext do
      unless (← x.getType).isAppOf ``Receipt do return false
      let e ← mkAppOptM ``Receipt.paid #[none, none, Expr.fvar x]
      unless ← isDefEq (← inferType e) (← g.getType) do
        throwError "Wrong receipt"
      Budget.assignGoal g e
      return true
    if done then return []

end LinearCosts

end

end OAI.AlgebraicGeometry.ZilberPink.Nonstandard
