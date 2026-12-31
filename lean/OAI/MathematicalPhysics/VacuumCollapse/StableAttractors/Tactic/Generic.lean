module

public import Mathlib.Order.Filter.Basic

/-!
# Working generically in a filter

```lean
example (hp : ∀ᶠ x in f, p x) (hq : ∀ᶠ x in f, q x) :
    ∀ᶠ x in f, p x ∧ q x := by
  generic x =>
    constructor
    · exact demand% hp
    · have h := demand% hq
      exact h
```

A variant of `filter_upwards` for ergonomic pointwise reasoning throughout
a filter. Lets us request additional eventual hypotheses in the course
of the proof without listing them up front. This is particularly convenient
when many parameters are chosen sufficiently small in some hierarchy.

* Range is an entire tactic block; `demand%` is a term.
* Implemented with a small fixed number of request slots (increase with
  `generic[N]`), each an inaccessible local hypothesis of the form `?r.pred x`,
  where `?r` is a metavariable for a predicate with a proof that it holds eventually.
  A successful request assigns one slot; `generic` discharges them all at once.
* Restrictions: demands must typecheck in the *surrounding* scope (before
  `generic`); usually fine to mention a local `let` for convenience if it depends
  only on that scope. Avoid metavariables in demands (in particular ensure
  implicit args already resolved). Don't `cases` on surrounding parameters, clear hidden slot
  hypotheses, or demand in tactics that manipulate mvar depth or backtrack
  elaborator state but use the elaborated term anyway.
* Nesting fine for distinct filters: uses last available slot for matching filter.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic

open Lean Meta Elab Lean.Elab.Tactic Lean.Meta.Tactic Filter

universe u
variable {α : Type u}

structure Req (f : Filter α) where
  pred : α → Prop
  proof : ∀ᶠ x in f, pred x

variable {f : Filter α}

@[expose] def slot (r : Req f) (x : α) : Prop := r.pred x

def dummy (f : Filter α) : Req f := ⟨fun _ => True, .of_forall fun _ => trivial⟩

@[expose] def pre (r : Req f) (p : α → Prop) : α → Prop := fun x => slot r x → p x

theorem cut (r : Req f) (p : α → Prop)
    (h : Filter.Eventually (pre r p) f) : Filter.Eventually p f := r.proof.mp h

theorem doneAux (p : α → Prop) (h : ∀ x, p x) : Filter.Eventually p f := .of_forall h

meta section

private def dest (e : Expr) : MetaM (List Level × Expr × Expr × Expr) := do
  let some e ← whnfUntil e ``Filter.Eventually | throwError "expected Eventually; got {e}"
  let #[α, p, f] := e.getAppArgs | throwError "expected saturated Eventually"
  return (e.getAppFn.constLevels!, α, f, p)

/--
`generic x => ...` proves `∀ᶠ x in f, ...`. Inside, at the generic point `x`,
`demand% h` extracts `p x` from any proof `h : ∀ᶠ x in f, p x`
already available outside the block.

By default reserves 12 slots; increase/decrease with `generic[N] x => ...`.
-/
scoped elab &"generic" n:(group("[" num "]"))? x:ident " => " body:tacticSeq : tactic =>
  focusAndDone <| withMainContext do
    let g ← popMainGoal
    let (ls, α, f, p) ← dest (← g.getType)
    let c (n : Name) := mkApp2 (mkConst n ls) α f
    let count := n.bind (fun n => n.raw[1].isNatLit?) |>.getD 12
    let rs ← (Array.range count).mapM (fun _ => mkFreshExprSyntheticOpaqueMVar (c ``Req))
    -- Build proof : ∀ x, slot rᵢ x → … → p x (used requests only).
    let proof ← withLocalDeclD x.getId α fun v => do
      Term.addTermInfo' x v (isBinder := true)
      let names ← rs.mapM fun r => do
        return (← mkFreshUserName `h, mkApp2 (c ``slot) r v)
      let fn ← withLocalDeclsDND names (kind := .implDetail) fun hs => do
        let b ← mkFreshExprSyntheticOpaqueMVar (mkApp p v).headBeta (← g.getTag)
        setGoals [b.mvarId!]
        evalTactic body
        for r in rs do
          let m := r.mvarId!
          unless ← m.isAssignedOrDelayedAssigned do
            unless ← withAssignableSyntheticOpaque (isDefEq r (c ``dummy)) do
              throwError "failed to clear unused generic slot"
        -- Wrap with id so mkLambdaFVars adds binders for used slots
        -- with an unambiguous endpoint, even when b itself is a lambda.
        let bv := mkApp2 (mkConst ``id [.zero]) (mkApp p v) b
        mkLambdaFVars hs (← instantiateMVars bv) (usedOnly := true)
      mkLambdaFVars #[v] fn

    -- Under point lambda, collect request closures in binder order.
    -- The rᵢ are in outer context by construction (slots stored there).
    let .lam _ _ goal _ := proof | throwError "expected lambda"
    let mut cur := goal
    let mut used := #[]
    for _ in rs do
      let .lam _ ty next _ := cur | break
      unless ty.isAppOfArity ``slot 4 do throwError "expected slot"
      let r := ty.appFn!.appArg!
      if r.hasLooseBVars then throwError "dependent slot"
      used := used.push r
      cur := next

    -- K_n := p; K_i := pre r_i K_{i+1}.
    let (root, steps) := used.foldr (init := (p, #[])) fun r (q, ks) =>
      (mkApp2 (c ``pre) r q, ks.push (mkApp2 (c ``cut) r q))
    let proof := steps.foldr mkApp (mkApp2 (c ``doneAux) root proof)
    if ← g.isAssignedOrDelayedAssigned then throwError "generic: goal already assigned"
    unless ← g.checkedAssign proof do throwError "failed to assign Eventually proof"

/-- Given eventual proof, request a new slot and return proof specialized at the point. -/
def request (h : Expr) : MetaM Expr := do
  let (ls, α, f, p) ← dest (← inferType h)
  let some (d, m, v) ← (← getLCtx).findDeclRevM? (fun d => do
    unless d.type.isAppOfArity ``slot 4 do return none
    let #[_, f', r, v] := d.type.getAppArgs | return none
    let .mvar m ← instantiateMVars r | return none
    if ← m.isDelayedAssigned then return none
    unless ← withNewMCtxDepth (isDefEq f f') do return none
    return some (d, m, v)) | throwError "no matching free demand slot"
  unless (← m.getDecl).depth == (← getMCtx).depth do
    throwError "cannot request from deeper metavariable depth"
  let rhs := mkApp4 (mkConst ``Req.mk ls) α f p h
  -- ensure assignment valid in m's context
  unless ← withAssignableSyntheticOpaque (isDefEq (mkMVar m) rhs) do
    throwError "demand not available outside generic block"
  mkExpectedTypeHint d.toExpr (mkApp p v).headBeta

/-- See `generic`. -/
scoped elab "demand% " h:term : term => do
  request (← Term.elabTermAndSynthesize h none)
end

variable {p q r : α → Prop}
example (hp : ∀ᶠ x in f, p x) (hq : ∀ᶠ x in f, q x) :
    ∀ᶠ x in f, p x ∧ (r x → q x) := by
  generic x =>
    constructor
    · exact demand% hp
    · have hh : q x := by exact demand% hq
      exact fun _ => hh

example {β : Type*} {g : Filter β}
    (hp : ∀ᶠ x in f, p x) (q : α → β → Prop)
    (hq : ∀ x, ∀ᶠ y in g, q x y) :
    ∀ᶠ x in f, ∀ᶠ y in g, p x ∧ q x y := by
  generic[1] x =>
    generic y =>
      exact ⟨demand% hp, demand% hq x⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic
