module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Rules

/-!
## A calculus for hardware programs

Here, a deterministic computation is certified stable even as
an open piece in an oracle verification (`Ask`).
To program imperatively, we express stability in an ambient
context. The context is an abstract notion of agreement for pairs
of fakes. `Pay Γ c x`: we can have x available for cost ≤ c,
in the sense that passing fakes agreeing according to Γ agree on
x signals (also determinism for tests).

In particular `Pay Γ 0 x` means "available".
Reusable program lemmas read like

```
theorem task (hx : Pay Γ 0 x) (hy : Pay Γ 0 y) :
    Pay Γ cost z := by
  apply Pay.start
  buy hw := hx.compute hy
  buy hj := ... hw ...
  refine .finish (hw.pair hj) ?_
  -- accumulated cost bound
```

Use `buy` (see tactic below) to have a result available,
only paying once for a computation even if its result is
used many times. Or use the purely combinator style
```
  refine Pay.mono (Pay.pi fun i ↦ ...) ?_
```
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public section
namespace BSD.Flat.Dim.Layer

variable {Ω α β γ : Type} [View α] [View β] [View γ]

/-- Information given, modeled via a pairwise agreement relation. -/
structure Info (Ω : Type) where
  agr : Fake Ω → Fake Ω → Prop

def Info.at (x : Ω → α) : Info Ω := ⟨fun f g ↦ f.Same g x⟩

def Info.with (Γ : Info Ω) (x : Ω → α) : Info Ω :=
  ⟨fun f g ↦ Γ.agr f g ∧ f.Same g x⟩

def Info.Extends (Δ Γ : Info Ω) : Prop :=
  ∀ ⦃f g⦄, Δ.agr f g → Γ.agr f g

/-- In context Γ, can compute x stably for cost c. -/
structure Pay (Γ : Info Ω) (c : ℕ) (x : Ω → α) : Prop where
  checks : Checks c (fun f g ↦ Γ.agr f g → f.Same g x) Γ.agr

namespace Pay

variable {Γ Δ : Info Ω} {c d : ℕ} {x : Ω → α} {y : Ω → β}

theorem mono (h : Pay Γ c x) (le : c ≤ d) : Pay Γ d x :=
  ⟨h.checks.mono le⟩

theorem extend (h : Pay Γ c x) (e : Δ.Extends Γ) : Pay Δ c x :=
  ⟨h.checks.weaken fun _ _ k ↦ ⟨fun b ↦ k (e b),fun b ↦ e b⟩⟩

theorem free (h : ∀ f g, Γ.agr f g → f.Same g x) : Pay Γ 0 x :=
  ⟨Checks.free h⟩

theorem input (x : Ω → α) : Pay (.at x) 0 x :=
  free fun _ _ t ↦ t

theorem const (v : α) : Pay Γ 0 (fun _ ↦ v) :=
  free fun _ _ _ s _ ↦ by simp

theorem via (h : Pay Γ c x) (k : ∀ f g : Fake Ω, f.Same g x → f.Same g y) : Pay Γ c y :=
  ⟨h.checks.weaken fun f g r ↦ ⟨fun b ↦ k f g (r b),id⟩⟩

theorem map (h : Pay Γ c x) {u : α → β} (k : Wired u) :
    Pay Γ c (fun ω ↦ u (x ω)) :=
  h.via fun _ _ z ↦ z.map k

theorem congr (h : Pay Γ c x) {x' : Ω → α} (e : ∀ ω, x ω = x' ω) : Pay Γ c x' :=
  funext e ▸ h

theorem pair (h : Pay Γ c x) (k : Pay Γ d y) : Pay Γ (c+d) (fun ω ↦ (x ω, y ω)) :=
  ⟨(h.checks.and k.checks).weaken fun f g ⟨hx,hy⟩ ↦
    ⟨fun b ↦ (f.same_prod g _).mpr ⟨hx b, hy b⟩, fun b ↦ ⟨b,b⟩⟩⟩

variable {t : Ω → α × β}

theorem fst (h : Pay Γ c t) : Pay Γ c (fun ω ↦ (t ω).1) :=
  h.map Wired.id.fst

theorem snd (h : Pay Γ c t) : Pay Γ c (fun ω ↦ (t ω).2) :=
  h.map Wired.id.snd

section
variable {I : Type} {δ : I → Type} [∀ i, View (δ i)]
  {v : Ω → ∀ i, δ i}

theorem app (h : Pay Γ c v) (i : I) : Pay Γ c (fun ω ↦ v ω i) :=
  h.map (Wired.id.app i)

theorem array [Fintype I] {a : I → ℕ} (h : ∀ i, Pay Γ (a i) (fun ω ↦ v ω i)) :
    Pay Γ (∑ i, a i) v :=
  ⟨(Checks.all fun i ↦ (h i).checks).weaken fun f g hx ↦
    ⟨fun b ↦ (f.same_pi g _).mpr fun i ↦ hx i b, fun b _ ↦ b⟩⟩

theorem pi [Fintype I] (h : ∀ i, Pay Γ c (fun ω ↦ v ω i)) :
    Pay Γ (Fintype.card I*c) v := by
  simpa using array h

end

/-- Having paid zero, no tests are needed. -/
theorem same (h : Pay Γ 0 x) {f g} (a : Γ.agr f g) : f.Same g x := by
  obtain ⟨t,c',k⟩ := h.checks
  have pass (f) : t.pass f := by
    intro i
    have := Fintype.card_pos_iff.mpr (show Nonempty t.T from ⟨i⟩)
    exact (this.not_ge c').elim
  exact (k f g (pass f) (pass g)).1 a

theorem all {I : Type} {δ : I → Type} [∀ i, View (δ i)]
    {v : Ω → ∀ i, δ i} (h : ∀ i, Pay Γ 0 (fun ω ↦ v ω i)) :
    Pay Γ 0 v :=
  free fun f g a ↦ (f.same_pi g _).mpr fun i ↦ (h i).same a

theorem both (h : Pay Γ 0 x) (k : Pay Γ 0 y) : Pay Γ 0 (fun ω ↦ (x ω, y ω)) :=
  h.pair k

theorem thenStable (h : Pay Γ c x) (k : Stable d x y) : Pay Γ (c+d) y :=
  ⟨(h.checks.and k).weaken fun _ _ ⟨hx,hy⟩ ↦
    ⟨fun b ↦ hy (hx b), fun b ↦ ⟨b,hx b⟩⟩⟩

theorem honors (h : Pay Γ c x) {u : α → β} (k : Honors d x u) :
    Pay Γ (c+d) (fun ω ↦ u (x ω)) :=
  h.thenStable k.stable

theorem stable (h : Pay (.at x) c y) : Stable c x y :=
  h.checks

theorem bindWith (h : Pay Γ c x) (k : Pay (Γ.with x) d y) :
    Pay Γ (c+d) y :=
  ⟨(h.checks.and k.checks).weaken fun _ _ ⟨hx,hy⟩ ↦
    ⟨fun b ↦ hy ⟨b,hx b⟩, fun b ↦ ⟨b,b,hx b⟩⟩⟩

theorem bind (h : Pay Γ c x)
    (k : ∀ Δ : Info Ω, Δ.Extends Γ → Pay Δ 0 x → Pay Δ d y) :
    Pay Γ (c+d) y :=
  h.bindWith <| k _ (fun _ _ a ↦ a.1) (free fun _ _ a ↦ a.2)

/-- Intermediate goal for accumulating costs on the fly, checking at end. -/
structure Spend (Γ : Info Ω) (ok : ℕ → Prop) (x : Ω → α) : Prop where
  out : ∃ c, Pay Γ c x ∧ ok c

variable {ok : ℕ → Prop}

theorem start (h : Spend Γ (· ≤ c) x) : Pay Γ c x := by
  obtain ⟨_,h,l⟩ := h.out
  exact h.mono l

theorem Spend.buy (h : Pay Γ c x)
    (k : ∀ Δ : Info Ω, Δ.Extends Γ → Pay Δ 0 x → Spend Δ (fun d ↦ ok (c + d)) y) :
    Spend Γ ok y := by
  obtain ⟨d,g,l⟩ := (k (Γ.with x) (fun _ _ a ↦ a.1) (free fun _ _ a ↦ a.2)).out
  exact ⟨_, h.bindWith g, l⟩

theorem Spend.finish (h : Pay Γ c x) (l : ok c) : Spend Γ ok x :=
  ⟨_,h,l⟩

end Pay

end BSD.Flat.Dim.Layer

end

public meta section
open Lean Meta Elab Tactic
namespace BSD.Flat.Dim.Layer

private def latest (lctx : LocalContext) (d : LocalDecl) : Bool :=
  (lctx.findFromUserName? d.userName).any (·.fvarId == d.fvarId)

/-- Introduce the continuation hypothesis and transport available `Pay`
facts to the new context. -/
private def purchaseIntro (g : MVarId) (id : Ident) : TacticM MVarId := do
  let (d,g) ← g.intro (← mkFreshUserName `new)
  let (e,g) ← g.intro (← mkFreshUserName `ext)
  let g ← g.withContext do
    let typ ← instantiateMVars (← e.getType)
    unless typ.isAppOfArity ``Info.Extends 3 do
      throwError "buy: expected continuation with information extension"
    let Γ := typ.appArg!
    let lctx ← getLCtx
    let mut old := #[]
    let mut hyps : Array Hypothesis := #[]
    for ld in lctx do
      unless !ld.isImplementationDetail && latest lctx ld do continue
      let t ← instantiateMVars ld.type
      if t.isAppOfArity ``Pay 6 && t.getAppArgs[3]! == Γ then
        old := old.push ld.fvarId
        let val ← mkAppM ``Pay.extend #[ld.toExpr,.fvar e]
        hyps := hyps.push { userName := ld.userName, type := ← inferType val, value := val }
    let (_,g) ← g.assertHypotheses hyps
    let mut g ← g.tryClearMany (old.push e)
    if let Expr.fvar f := Γ then
      let ld ← f.getDecl
      if !ld.isImplementationDetail && latest lctx ld then
        g ← (← g.tryClear f).rename d ld.userName
    pure g
  let ty ← Core.betaReduce (← instantiateMVars (← g.getType))
  let g ← g.change ty
  let (f,g) ← g.intro id.getId
  g.withContext <| Term.addLocalVarInfo id (.fvar f)
  return g

def refinePurchase (stx : Term) (id : Ident) : TacticM Unit := withMainContext do
  let g ← getMainGoal
  let (v,gs) ← elabTermWithHoles stx (← getMainTarget) `buy
  let .app _ (.mvar k) := v | throwError "buy: expected continuation"
  unless gs.contains k do throwError "buy: expected new goal"
  if ← g.isAssignedOrDelayedAssigned then throwError "buy: goal already assigned"
  let v ← instantiateMVars v
  unless (← g.checkedAssign v) do throwError "buy: invalid assignment"
  let k' ← purchaseIntro k id
  replaceMainGoal ((gs.erase k) ++ [k'])

/-- On a `Pay.Spend` goal, `buy h := expr` is like
`refine .buy expr ?_`, followed by these steps on the continuation goal:

* introduce new context and extension hypothesis
* transport available `Pay Γ ..` facts to new context, reusing variable
  names (including `Γ`, if a variable); try to clear stale hypotheses
* introduce the purchased availability hypothesis as `h`

Fact transport uses syntactic head symbol `Pay` and syntactic context
identity. It applies only to hypotheses with non-shadowed user name.
-/
elab &"buy " id:ident " := " t:term : tactic =>
  do refinePurchase (← `(.buy $t ?_)) id

end BSD.Flat.Dim.Layer
end
end OAI.NumberTheory.BirchSwinnertonDyer
