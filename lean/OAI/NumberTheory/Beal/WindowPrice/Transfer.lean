module

public import OAI.NumberTheory.Beal.WindowPrice.TestPrice

/-!
# A tactic for transferring price inequalities
-/

namespace OAI.NumberTheory.Beal.WindowPrice.TestPrice

variable {K : Type} [Field K] {b : TestPrice K}
variable {ι : Sort*} {c : ι → TestPrice K}

/-- Helper with a uniform explicit initial telescope. -/
public theorem transferLE (ht : Transfer b c) (f g : TestPrice K → ℝ)
    (hf : Aff f) (hg : Aff g) :
    (∀ i, f (c i) ≤ g (c i)) → f b ≤ g b := ht.le hf hg

public theorem transferEq (ht : Transfer b c) (f g : TestPrice K → ℝ)
    (hf : Aff f) (hg : Aff g) :
    (∀ i, f (c i) = g (c i)) → f b = g b := ht.eq hf hg

open Lean Meta Elab Tactic
meta section

private def rule? (b : FVarId) (e : Expr) : Option Name := do
  if !e.containsFVar b then return ``Aff.const
  let n ← e.getAppFn.constName?
  if n == ``TestPrice.cost then return ``Aff.cost
  if n == ``HAdd.hAdd then return ``Aff.add
  if n == ``HSub.hSub then return ``Aff.sub
  if n == ``Neg.neg then return ``Aff.neg
  if n == ``HMul.hMul then
    let .app _ y := e | none
    return if y.headBeta.containsFVar b then ``Aff.const_mul else ``Aff.mul_const
  if n == ``HDiv.hDiv then return ``Aff.div_const
  if n == ``Finset.sum then return ``Aff.sum
  none

private def step (b : FVarId) (e : Expr) : ℕ → MetaM (Expr × Name)
  | 0 => throwError "pf_affine: too many unfoldings at {e}"
  | k+1 => do
    let e := e.headBeta
    if let some n := rule? b e then return (e,n)
    let e' ← whnfCore e
    if e != e' then return ← step b e' k
    if let some e' ← unfoldDefinition? e then return ← step b e' k
    throwError "pf_affine: unrecognized expression {e}"

private def solveAffine (g : MVarId) : ℕ → MetaM Unit
  | 0 => throwError "pf_affine: expression too deep"
  | k+1 => do
    let (_, g) ← g.intros
    let goals ← g.withContext do
      let target ← whnfCore (← instantiateMVars (← g.getType))
      unless target.isAppOfArity ``Aff 3 do throwError "expected Aff-goal"
      let #[K, inst, f] := target.getAppArgs | throwError "expected Aff-goal"
      let type := mkApp2 (mkConst ``TestPrice) K inst
      let (f', rule) ← withLocalDeclD `oracle type fun b => do
        let (e, rule) ← step b.fvarId! (mkApp f b) 16
        return (← mkLambdaFVars #[b] e, rule)
      let g ← g.change (mkApp target.appFn! f')
      withReducibleAndInstances <| g.applyConst rule
    for h in goals do solveAffine h k

/-- Recognizes affine expressions in prices, with constants, sums,
differences, products or quotients by constants, and finset sums.
Can unfold definitions when necessary. -/
elab "pf_affine" : tactic => liftMetaFinishingTactic fun g => solveAffine g 256

/-- For `h : b.Transfer c`, reduce an affine inequality (or equality) in
prices for oracle `b`, to showing it with each oracle `c i`.

Expressions should involve `b` directly (it is abstracted in the goal).
They are then checked by `pf_affine`.

Example: if `c` is a family indexed by zoom labs, a goal like
`b.cost t ≤ b.cost t' + 3` can be reduced to the corresponding goal for an
arbitrary zoom lab:
```
  pf_transfer h
  intro L
  ...
```
-/
elab "transfer_price " ht:term : tactic => withMainContext do
  let h ← instantiateMVars (← elabTermEnsuringType ht none)
  if h.hasMVar then throwError "expected fully elaborated Transfer proof"
  let hty ← whnf (← inferType h)
  unless hty.isAppOfArity ``Transfer 5 do throwError "expected Transfer"
  let b := hty.getAppArgs[2]!
  let g ← getMainGoal
  let target ← instantiateMVars (← g.getType)
  if target.hasMVar then throwError "metavariables in goal"
  let (lem, lhs, rhs) ← match_expr target with
    | Eq _ a c => pure (``transferEq, a,c)
    | LE.le _ _ a c => pure (``transferLE,a,c)
    | GE.ge _ _ a c => pure (``transferLE,c,a)
    | _ => throwError "expected equality or inequality"
  let abstractSide (e : Expr) : MetaM Expr := do
    let body ← withReducibleAndInstances <| kabstract e b
    let f := mkLambda `oracle .default (← inferType b) body
    check f
    return f

  let t ← mkAppM lem #[h, ← abstractSide lhs, ← abstractSide rhs]
  let [lf,rf,goal] ← g.apply t | throwError "transfer_price: unexpected goals"
  solveAffine lf 256
  solveAffine rf 256
  replaceMainGoal [← goal.betaReduce]

end
end OAI.NumberTheory.Beal.WindowPrice.TestPrice
