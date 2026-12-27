module

public import Mathlib.Order.Filter.Basic

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Abig

open Filter

universe u

/-!
A tactic to begin a proof of an eventuality by fixing a "sufficiently large"
argument (can request eventual facts at any later point). See `abegin`.
-/

@[expose] public section

variable {α : Type u} {l : Filter α}

/-- A family of claims simultaneously true eventually. -/
structure Book {α : Type u} (l : Filter α) where
  claim : α → List Bool → Prop
  good : ∀ᶠ x in l, ∀ i, claim x i

def single (p : α → Prop) (e : ∀ᶠ x in l, p x) : Book l :=
  ⟨fun x _ => p x, e.mono fun _ h _ => h⟩

def blank : Book l := single (fun _ => True) (eventually_true l)

def join (a b : Book l) : Book l where
  claim x
    | [] => True
    | false :: i => a.claim x i
    | true :: i => b.claim x i
  good := by
    apply (a.good.and b.good).mono
    intro _ h i
    match i with
    | [] => trivial
    | false :: i => exact h.1 i
    | true :: i => exact h.2 i

structure Valid (b : Book l) (x : α) : Prop where
  get : ∀ i, b.claim x i

theorem prove (p : α → Prop) (b : Book l)
    (main : ∀ x, Valid b x → p x) : ∀ᶠ x in l, p x :=
  b.good.mono fun x h => main x ⟨h⟩

end

open Lean Meta Elab Tactic

meta section
-- A bounded number of requests, each time assigning a book-hole in the
-- outer context to the requested proposition packaged with a proof of
-- eventuality (a subgoal, but back in the outer context).
-- We allocate all slots upfront so that adding a request even within a
-- nested tactic needn't leave new pending metavariables.
structure Domain where
  us : List Level
  α : Expr
  l : Expr

def Domain.app (d : Domain) (n : Name) :=
  mkApp2 (mkConst n d.us) d.α d.l

partial def tree (d : Domain) (a : Array Expr) (i n : Nat) : Expr :=
  if n ≤ 1 then a[i]! else
  let m := n / 2
  mkApp2 (d.app ``join) (tree d a i m) (tree d a (i+m) (n-m))

/--
`abegin x => ...` proves a goal `∀ᶠ x in l, p x`. Opens a block for a pointwise
proof for a "sufficiently large" `x`. Within that block, use `abig` on a subgoal
`q x` to change to proving `∀ᶠ x in l, q x` in the original context (as of
`abegin`). For example:
```
example : ∀ᶠ n : ℕ in atTop, 0 < n*n := by
  abegin n =>
    have hn : 0 < n := by abig; exact eventually_gt_atTop 0
    exact mul_pos hn hn
```
Can increase the number of `abig` uses allowed (16 by default; max 2048), e.g.
`abegin x 100 => ...`.

Caveats:
* Designed for a stable context. Avoid looking back (e.g., rewriting all
  hypotheses, changing hypotheses that predate the `abegin`, reverting `x`).
  Uses hidden local declarations (with dependencies on everything as of
  `abegin`). Can leave them alone.
* `abig` expects a Prop purely in the original context plus `x`, after
  unfolding new let variables. E.g., if you want it to work uniformly in
  some new variable `y`, revert `y` yourself first.
* Uses shared metavariables across different goals. Best to use linearly,
  e.g., like the `have` line above, not under automation, nested tactics
  that generalize proofs, async computation, etc.
-/
syntax (name := abeginTac) "abegin " ident (ppSpace num)? " => " tacticSeq : tactic

def beginStep (g : MVarId) (n : Nat) (xId : Syntax) :
    TacticM (Domain × Array Expr × MVarId) :=
  g.withContext do
    let t ← instantiateMVars (← g.getType)
    unless t.isAppOfArity ``Filter.Eventually 3 do
      throwError "goal should be `Filter.Eventually _ _`"
    let #[α,p,l] := t.getAppArgs | unreachable!
    let d := Domain.mk t.getAppFn.constLevels! α l
    let tbook := d.app ``Book
    let slots ← Array.ofFnM fun _ : Fin n =>
      mkFreshExprMVar (some tbook) .syntheticOpaque
    withLetDecl (← mkFreshUserName `book) tbook (tree d slots 0 n) (kind := .implDetail) fun b =>
    withLocalDeclD xId.getId α fun x => do
      Term.addLocalVarInfo xId x
      let th := mkApp2 (d.app ``Valid) b x
      withLocalDecl (← mkFreshUserName `hbook) .default th (kind := .implDetail) fun h => do
        let main ← mkFreshExprMVar (some (p.beta #[x])) .syntheticOpaque (← g.getTag)
        -- abstract b,x,h in one go to avoid extra delayed assignments
        let value := mkApp2 (d.app ``prove) p (tree d slots 0 n)
        let lam ← mkLambdaFVars #[b,x,h] main
        unless ← g.checkedAssign (mkApp value lam) do
          throwError "failed abegin assignment"
        return (d, slots, main.mvarId!)

@[tactic abeginTac, incremental] public def elabABegin : Tactic := fun stx =>
  focus do
    let tok := stx[3]
    let info ← mkInitialTacticInfo tok
    let (d, slots, main) ← withRef tok do
      let n := if stx[2].getNumArgs == 0 then 16 else stx[2][0].toNat
      if n > 2048 then throwError "too many abegin slots"
      beginStep (← getMainGoal) (max 1 n) stx[1]
    setGoals [main]
    withRef tok do
      withInfoContext (pure ()) info
      closeUsingOrAdmit <| Term.withNarrowedArgTacticReuse 4 evalTactic stx
    for s in slots do
      let g := s.mvarId!
      unless ← g.isAssignedOrDelayedAssigned do
        unless ← g.withContext (g.checkedAssign (d.app ``blank)) do
          throwError "failed finalizing abegin"

partial def freeSlot? (book : Expr) : Option (List Bool × MVarId) :=
  if book.isMVar then some ([], book.mvarId!)
  else if book.isAppOfArity ``join 4 then
    match freeSlot? book.appFn!.appArg! with
    | some (l, s) => some (false :: l, s)
    | none => (freeSlot? book.appArg!).map fun (l, s) => (true :: l, s)
  else none

/-- Request an eventuality in `abegin`. -/
syntax (name := abigTac) "abig" : tactic

@[tactic abigTac] public def elabABig : Tactic := fun _ =>
  liftMetaTactic fun g => g.withContext do
    let lctx ← getLCtx
    let some hb := lctx.findDeclRev? (fun d =>
        if d.type.isAppOfArity ``Valid 4 then some d else none)
      | throwError "not in `abegin`?"
    let #[α,l,b,x] := (← instantiateMVars hb.type).getAppArgs | unreachable!
    unless b.isFVar do throwError "abegin context changed"
    let some book ← b.fvarId!.getValue? | throwError "abegin context changed"
    let d := Domain.mk hb.type.getAppFn.constLevels! α l
    let some (path, slot) := freeSlot? (← instantiateMVars book)
      | throwError "out of slots: increase `abegin` bound (default 16; e.g. `abegin n 80 => ...`), or check context hasn't changed"
    unless (← slot.isAssignable) && !(← slot.isAssignedOrDelayedAssigned) do
      throwError "can't assign abegin slot (depth, context change?)"
    let slotCtx := (← slot.getDecl).lctx
    unless x.isFVar && !slotCtx.containsFVar x do throwError "abegin context changed"
    let t ← instantiateMVars (← g.getType)
    unless ← isProp t do throwError "expected proposition"
    let t' ← zetaDeltaFVars t (lctx.getFVarIds.filter (!slotCtx.contains ·))
    let q := mkLambda (← x.fvarId!.getUserName) .default α (t'.abstract #[x])
    if q.hasExprMVar then throwError "expected proposition without metavariables"
    for f in (collectFVars {} q).fvarIds do
      unless slotCtx.contains f do
        throwError "new variable {mkFVar f} in claim; maybe revert it first"

    let tag ← g.getTag
    let g' ← slot.withContext do
      let ts ← instantiateMVars (← slot.getType)
      unless ts == (← instantiateMVars (d.app ``Book)) do throwError "abegin domain mismatch"
      let t' := mkApp3 (mkConst ``Filter.Eventually d.us) α q l
      let pf ← mkFreshExprMVar (some t') .syntheticOpaque tag
      unless ← slot.checkedAssign (mkApp2 (d.app ``single) q pf) do
        throwError "failed abegin assignment"
      pure pf.mvarId!
    let p := mkApp4 (d.app ``Valid.get) b x hb.toExpr (toExpr path)
    unless ← withDefault <| isDefEq t (← inferType p) do
      throwError "abegin type mismatch"
    unless ← g.checkedAssign (mkApp2 (mkConst ``id [.zero]) t p) do
      throwError "failed abig assignment"
    return [g']

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Abig
