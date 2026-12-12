module

public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Compile
public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Eventually

/-!
# Internal reasoning

Goal ← native goal. Compile the parsed derivation, get a ticket, and
show it to the budgeter. This ensures that any native truth is granted
throughout the context of the internal variables.

The native subproblem is produced explicitly, rather than by simplifying
the internal goal at the standard world.
-/

public meta section

namespace OAI.AlgebraicGeometry.ZilberPink.Nonstandard
open Reify
open Lean Meta Elab Tactic

open Lean.Parser.Tactic in
/--
`transfer` reduces an internal goal to the corresponding native theorem.
Shadows free atoms by their native variables. `transfer [h₁, ...]` includes
the given proofs of internal statements as hypotheses (shadowing).

Options:
* `+zeta`: expand local lets (term heads).
* `+merge`: merge free atoms up to defeq at implicit transparency.
* `+keep`: also retain locals from the original proof scope if needed.
* `+bind`: rather than introducing shadowing variables and hypotheses,
  leave them as explicit binders in the native goal.
-/
scoped syntax "transfer" optConfig (" [" term,* "]")? : tactic

namespace Move

structure Config where
  zeta : Bool := false
  merge : Bool := false
  keep : Bool := false
  bind : Bool := false
  deriving Inhabited

declare_config_elab elabConfig Config

/-- Reuse names when shadowing. -/
def nameLike (e : Expr) (fallback : Name) : MetaM Name := do
  if let .fvar i := e.consumeMData then
    let name := (← i.getDecl).userName
    if ((← getLCtx).findFromUserName? name).any (·.fvarId == i) then return name
  mkFreshUserName fallback

def goalWith (target : Expr) (hs : Array Expr) : MetaM Expr :=
  hs.foldrM (fun h p => do
      let t ← inferType h
      unless ← isProp t do
        throwError "Expected proof:{indentExpr h}"
      return mkForall (← nameLike h `h) .default t p)
    target

/-- Π-close native variables. Inputs free atoms in step order. -/
def nativeGoal (γ : Compile.Env) (p : Expr) : MetaM Expr :=
  γ.steps.foldrM (fun s b => do
      let name ← nameLike s.atom.witness `x
      return mkForall name .default s.atom.ty.nat (b.abstract #[s.atom.nat]))
    p

/-- Apply native theorem to standard variables. -/
def nativeAt (γ : Compile.Env) (h : Expr) : MetaM Expr := do
  let z := mkFVar (← mkFreshFVarId)
  return lam z ((γ.ar.cell std).type std) (mkAppN h (γ.projs z)) `z

/-- Attempt to clear locals from world onwards. -/
def clean (g : MVarId) (w : Expr) : MetaM MVarId := do
  let .fvar i := w | return g
  let xs := (← getLCtx).getFVarIds
  g.tryClearMany (xs.extract (xs.idxOf i))

def move (goal : MVarId) (hs : Array Expr) (cfg : Config) : MetaM MVarId :=
  goal.withContext do
    goal.checkNotAssigned `transfer
    let (_,w,_) ← Budget.inScope
    let target ← goalWith (← goal.getType) hs
    let (p,db) ← Parse.run (← instantiateMVars w)
      { zetaDelta := cfg.zeta, merge := cfg.merge }
      (Parse.form (← instantiateMVars target))
    let (γ,r) ← Compile.run db fun γ => return (γ, ← Compile.ticket γ p)
    let use ← Budget.request r
    let m ← mkFreshExprSyntheticOpaqueMVar (← nativeGoal γ p.nat)
    let pf := mkApp2 use (← nativeAt γ m) (γ.realize db.world)
    Budget.assignGoal goal (mkAppN pf hs)
    let mut g := m.mvarId!
    if !cfg.keep then g ← clean g db.world
    if !cfg.bind then
      (_,g) ← g.introNP (γ.steps.size + hs.size)
    return g

elab_rules : tactic
  | `(tactic| transfer $cfg:optConfig $[[$hs,*]]?) => withMainContext do
    let cfg ← elabConfig cfg
    let mut hyps := #[]
    if let some hs := hs then
      hyps ← hs.getElems.mapM fun h => do
        let e ← Term.elabTermAndSynthesize h none
        if e.hasExprMVar then
          throwErrorAt h "Expected fully elaborated proof term"
        return e
    replaceMainGoal [← move (← getMainGoal) hyps cfg]

end Move
end OAI.AlgebraicGeometry.ZilberPink.Nonstandard
