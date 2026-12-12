module

public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Transfer
public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Saturation

public meta section

namespace OAI.AlgebraicGeometry.ZilberPink.Nonstandard
open Lean Meta Elab Tactic
open Reify

open Lean.Parser.Tactic in
/--
Goal: ∃ x, ∀ i, ..., over ★ type and countable external index type.
If `...` is internal in x (uniformly in i), it suffices to find x for
each finite set of indices.

Internally this uses `Core.saturation`, discharging the definability goal
via `is_internal`. See there for options. With the `manual` keyword also
leaves you that goal (then no options needed).
-/
scoped syntax "saturate" optConfig (&" manual")? : tactic

open Lean.Parser.Tactic in
/--
Prove definability (`Core.Encoded`) of a predicate on a ★ type.
Options `+merge` and `+zeta` as for `transfer`.
-/
scoped syntax "is_internal" optConfig : tactic

namespace Move

def encode (g : MVarId) (cfg : Config) : MetaM Unit := g.withContext do
  g.checkNotAssigned `is_internal
  let (_,w,_) ← Budget.inScope
  let t ← instantiateMVars (← whnfI (← g.getType))
  unless t.isAppOfArity ``Core.Encoded 3 do
    throwError "Expected a Core.Encoded goal"
  let d ← mkAppM ``Core.Box.T #[t.appFn!.appArg!]
  let ((a,p),db) ← Parse.run (← instantiateMVars w)
    { zetaDelta := cfg.zeta, merge := cfg.merge }
    (Parse.withBound `x d fun a => do
      return (a, ← Parse.form (mkApp t.appArg! a.witness)))
  let (γ,r) ← Compile.run db fun γ => return (γ, ← Compile.binderRule γ ``Core.encoded a p)
  let use ← Budget.request r
  Budget.assignGoal g (mkApp use (γ.realize db.world))

def sat (g : MVarId) (cfg : Config) (manual : Bool) : MetaM (List MVarId) :=
  g.withContext do
    let (_,w,_) ← Budget.inScope
    let t ← instantiateMVars (← whnf (← g.getType))
    unless t.isAppOfArity ``Exists 2 do
      throwError "Expected ∃-∀ goal"
    let d := t.appFn!.appArg!
    let b ← expectType d
    let (idx,p) ← withNewMCtxDepth <| withLocalDeclD `x d fun x => do
      let .forallE n idx body _ ← whnf (mkApp t.appArg! x)
        | throwError "Expected ∃-∀ goal"
      if idx.hasAnyFVar (· == x.fvarId!) then
        throwError "Index type depends on the variable to be found"
      let i := mkFVar (← mkFreshFVarId)
      return (idx, lam i idx (lam x d (body.instantiate1 i)) n)
    let hw ← Budget.request (mkConst ``World.saturated)
    let e ← mkAppM ``Core.saturation #[w,hw,b,idx,p]
    let [g₁,g₂] ← g.apply e | throwError "Failed to apply saturation"
    if manual then return [g₁,g₂]
    encode (← g₁.intro1P).2 cfg
    return [g₂]

elab_rules : tactic
  | `(tactic| saturate $cfg:optConfig $[manual%$m]?) => withMainContext do
    replaceMainGoal (← sat (← getMainGoal) (← elabConfig cfg) m.isSome)
  | `(tactic| is_internal $cfg:optConfig) => withMainContext do
    encode (← getMainGoal) (← elabConfig cfg)
    replaceMainGoal []

end Move
end OAI.AlgebraicGeometry.ZilberPink.Nonstandard
