/-
The original formalization records similarities to the sources cited below.
Their notices are reproduced here.

Lean.Elab.Tactic.Do.VCGen.SuggestInvariant
Copyright (c) 2025 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastian Graf
-/

module

public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Clauses

/-!
# The eventually tactic

Working in a world M subject to finitely many requests, given
validity proofs. Add such requests to an accumulator metavariable
as needed via term elaborator `‡expr`, specializing an eventual claim.

For instance,

```lean
example (p q : World → Prop) (h : ∀ᶠ w in World.good, p w ∧ q w) :
    ∀ᶠ w in World.good, q w := by
  eventually w =>
  exact (‡h).2
```

Each request must be independent of M and of course cannot involve
variables deeper in the local context. Supply fully elaborated terms for
these requests (particularly, specify all parameters before `∀ᶠ`).

Tips:

* **Restriction:** like other elaboration filling holes, do **not**
  place requests in tactics that roll back the metavariable context
  after elaborating a term and use that term anyway. This includes
  e.g. arguments of `simp` (this can cause kernel type errors), and
  embedded custom discharger tactics of automation. Best: ordinary
  `exact`, `apply`, `rw`, `have`, `obtain`, etc.
* As with some other macros (`fun_prop` etc.), writing `have h := ‡expr`
  first may work better than using it directly nested, e.g. inside
  arguments to automation.
* Scope is tracked in an implementation-detail local variable; avoid
  clearing it or introducing dependencies on it in metavariable-using
  tactics.
* For the standard `∀ᵂ` binder defined later, the tactic will automatically
  introduce the world instance and its Arith argument, and `‡` will
  automatically supply the Arith argument as well. `‡` won't insert
  further implicit arguments unless in an application.
* Best not to revert/cases/induct etc. changing the original pre-world
  local context. The elaborator needs to check that your requested
  premises are determined before getting your world, and tracks this
  by metavariable scope. If needed for an induction, generalize and take
  an argument in fresh variables.
* Best used to prove standalone lemmas, not recommended nested in complex
  elaboration or with recursion.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Nonstandard

namespace Budget

open Filter

structure Stock where
  atPath : List Bool → World → Prop
  holds : ∀ᶠ w in World.good, ∀ path, atPath path w

def empty : Stock :=
  ⟨fun _ _ => True, .of_forall fun _ _ => trivial⟩

def node (p : World → Prop) (h : ∀ᶠ w in World.good, p w) (l r : Stock) : Stock where
  atPath
    | [] => p
    | false :: path => l.atPath path
    | true :: path => r.atPath path
  holds := by
    filter_upwards [h,l.holds,r.holds] with w hw hl hr
    rintro (_|⟨_|_,path⟩)
    · exact hw
    · exact hl path
    · exact hr path

def Here (w : World) (s : Stock) : Prop :=
  ∀ path, s.atPath path w

theorem start (p : World → Prop) (s : Stock)
    (h : ∀ w, Here w s → p w) :
    ∀ᶠ w in World.good, p w :=
  s.holds.mono h

end Budget

scoped syntax:max "‡" term:max : term
scoped syntax "eventually " ident " =>" tacticSeq : tactic

public meta section

open Lean Meta Elab Tactic

namespace Budget

/-!
While running `eventually w => ...` we create a local scope-proof variable
`Here w s` with stock metavariable s. On each request, fill one open leaf
of its tree; then return the scope proof applied to that path. Returning an
application to a path instead of a projection is useful because the term
won't directly mention accumulator metavariables.

These stock metavariables are functions of section variables (closure-passed),
not capturing their context, to avoid moving mvars upon incidental lambda abstraction.
-/

def inScope : MetaM (Expr × Expr × Expr) := do
  for decl in (← getLCtx) do
    if decl.type.isAppOfArity ``Here 2 then
      return (decl.toExpr, decl.type.appFn!.appArg!, decl.type.appArg!)
  throwError "Not in 'eventually' tactic scope"

def peek (s : Expr) : MetaM Expr :=
  withReducible <| whnf s

/-- Find an open leaf, with a short path. -/
partial def first (s : Expr) : MetaM (Expr × List Bool) := do
  let s ← peek s
  if s.isAppOfArity ``node 4 then
    let (l,p) ← first s.appFn!.appArg!
    let (r,q) ← first s.appArg!
    if p.length ≤ q.length then return (l,false :: p)
    else return (r,true :: q)
  else
    return (s,[])

def sameHole (e : Expr) : MetaM Expr := do
  let .mvar m := e.getAppFn | throwError "Not a stock hole:{indentExpr e}"
  let d ← m.getDecl
  let v ← mkFreshExprMVarAt d.lctx d.localInstances d.type .syntheticOpaque
  return mkAppN v e.getAppArgs

def fill (hole rhs : Expr) : MetaM Unit := do
  unless ← withDefault <| withAssignableSyntheticOpaque <| isDefEq hole rhs do
    throwError "Could not accrue finite support: make sure not to change variables from the pre-world scope and to request eventual lemmas that only use parameters available before getting the world.\nHole:{indentExpr hole}\nWould accrue:{indentExpr rhs}"

partial def finish (s : Expr) : MetaM Unit := do
  let s ← peek s
  if s.isAppOfArity ``node 4 then
    finish s.appFn!.appArg!
    finish s.appArg!
  else
    fill s (mkConst ``empty)

partial def expect (ty : Expr) : MetaM Expr := do
  let ty := (← instantiateMVars ty).headBeta.consumeMData
  if ty.isAppOfArity ``Filter.Eventually 3 then
    unless ← isDefEq ty.appArg! (mkConst ``World.good) do
      throwError "Expected an eventual claim in World.good"
    -- For safety ensure world argument is World
    unless ← isDefEq ty.appFn!.appFn!.appArg! (mkConst ``World) do
      throwError "Expected World"
    return ty.appFn!.appArg!
  if let some t ← unfoldDefinition? ty then
    return ← expect t
  throwError "Expected an eventual claim; got:{indentExpr ty}"

/-- Charge an eventual lemma and get its specialization at the current world. -/
def request (h : Expr) : MetaM Expr := do
  let h ← instantiateMVars h
  let p ← expect (← inferType h)
  if h.hasExprMVar || p.hasExprMVar then
    throwError "Expected fully elaborated support request (supply all pre-world parameters)"
  let (f,w,s) ← inScope
  let (v,path) ← first s
  let l ← sameHole v
  let r ← sameHole v
  let rhs := mkApp4 (mkConst ``node) p h l r
  fill v rhs
  -- Ensure expansion assigned stock metavariable
  unless (← peek v).isAppOfArity ``node 4 do
    throwError "Could not update support accumulator"
  mkExpectedTypeHint (mkApp f (toExpr path)) ((mkApp p w).headBeta)

def isArith (p : Expr) : Bool :=
  match p.headBeta.consumeMData with
  | .forallE _ d _ .instImplicit => d.isAppOf `OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Arith
  | _ => false

elab_rules : term
 | `(‡$t) => do
   let h ← Term.elabTermAndSynthesize t none
   let e ← request h
   let ty ← inferType e
   if isArith ty then return mkApp e (← synthInstance ty.headBeta.consumeMData.bindingDomain!)
   return e

def freshStock : MetaM Expr := do
  let mut xs := #[]
  let mut args := #[]
  for d in (← getLCtx) do
    unless d.isImplementationDetail do
      xs := xs.push d.toExpr
      if !(d.isLet) then args := args.push d.toExpr
  let ty ← xs.size.foldRevM (init := mkConst ``Stock) fun i _ body => do
    let d ← xs[i]!.fvarId!.getDecl
    let t := (← instantiateMVars d.type).abstractRange i xs
    if let some val := d.value? then
      let v := (← instantiateMVars val).abstractRange i xs
      return mkLet d.userName t v body
    return mkForall d.userName .default t body
  if ty.hasFVar || ty.hasExprMVar then
    throwError "Expected closed pre-world context (no holes/recursion)"
  let m ← mkFreshExprMVarAt {} #[] ty .syntheticOpaque
  return mkAppN m args

def assignGoal (g : MVarId) (proof : Expr) : MetaM Unit := do
  if ← g.isAssignedOrDelayedAssigned then throwError "Goal already assigned"
  unless ← occursCheck g proof do throwError "Unexpected cyclic goal dependency"
  g.assign proof

elab_rules : tactic
  | `(tactic| eventually $n => $seq) => withMainContext do
    let p ← expect (← getMainTarget)
    let s ← freshStock
    let (h,goal) ← withLocalDecl n.getId .instImplicit (mkConst ``World) fun w => do
      Term.addLocalVarInfo n w
      let ty := (mkApp p w).headBeta
      withLocalDecl (kind := .implDetail) (← mkFreshUserName `support)
          .default (mkApp2 (mkConst ``Here) w s) fun f => do
        let m ← mkFreshExprSyntheticOpaqueMVar ty
        let mut goal := m.mvarId!
        if isArith ty then
          goal := (← goal.intro1P).2
        return (← mkLambdaFVars #[w,f] m, goal)
    assignGoal (← getMainGoal) (mkApp3 (mkConst ``start) p s h)
    replaceMainGoal [goal]
    evalTactic seq
    finish s

end Budget
end
end OAI.AlgebraicGeometry.ZilberPink.Nonstandard
