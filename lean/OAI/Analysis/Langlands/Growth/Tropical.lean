module

public import OAI.Analysis.Langlands.Growth.Front
public import OAI.Analysis.Langlands.Growth.Tropical.Search

/-!
# Tropical tactic

Alternative fast path to `growth` for estimates with lots of positive
monomials and slack. Uses the same frontend, simplex, proof reconstruction,
but a different solver (tropical estimates).
-/

meta section

namespace OAI.Analysis.Langlands.Growth.Tropical

open Lean Meta Simplex

structure Config where
  zetaDelta := true
  delta := true
  instances := false
  matchLeaves := true
  report := false

/-! ### Diagnostics -/

def describe (ids : Std.HashMap Expr Nat) (e : Expr) : MessageData :=
  let n := e.getAppFn.constName?.getD .anonymous
  let last := e.appArg!
  let arg x := if let some i := ids[x]? then m!"#{i}" else "…"
  match n with
  | ``World.atom => m!"⟦{last.appArg!}⟧"
  | ``World.zro => "0"
  | ``World.one => "1"
  | ``World.nat => m!"{last}"
  | ``World.sci =>
    m!"sci {e.appFn!.appFn!.appArg!} {e.appFn!.appArg!} {last}"
  | _ =>
    if e.getAppNumArgs == 2 then m!"{n.getString!} {arg last}"
    else m!"{n.getString!} {arg e.appFn!.appArg!} {arg last}"

def showStuck (n : Nat) (p : Problem) (m : Search.Model) : MessageData := Id.run do
  let mut lines : Array MessageData := #[
    "Dead end (NOT a counterexample).",
    "For each atom: sign known (+ positive / ≥ nonnegative) and LP-model log₂.",
    "Focus on known positive atoms. Exponents not separately tracked show as …."]
  let mut ids : Std.HashMap Expr Nat := {}
  for i in [n:p.atoms.size] do ids := ids.insert p.atoms[i]! (i-n)
  let b := m.tab.vars[n-1]!.val.e
  for i in [n:p.atoms.size] do
    let e := p.atoms[i]!
    unless e.isAppOf ``World.vote do
      let v := m.tab.vars[i-n]!.val.e / b
      lines := lines.push m!"#{i-n} {Search.status m i} {toString v}: {describe ids e}"
  return MessageData.joinSep lines.toList "\n"

def refute (cfg : Config) (ds : Array Name) (facts : Array Expr) : MetaM Expr := do
  let (i, asym) ← Front.process facts { cfg with unfoldDefs := ds, spacing := false }
  if asym then throwError "tropical: asymptotic comparison not supported"
  let (n, p) ← compile i
  let (r, nodes, stats) ← Search.search n p
  let report := if cfg.report then
      m!"\ntropical: {n-1} scalars, {p.rules.size} rules; {repr stats}"
    else ""
  match r with
  | .error m =>
    if cfg.report then throwError "{report}\n{showStuck n p m}"
    else throwError "tropical: stuck (+report for details)"
  | .ok cf =>
    if cfg.report then logInfo report
    Replay.replay p nodes cf

def ground (e : Expr) : MetaM Expr := do
  let e ← instantiateMVars e
  if e.hasExprMVar then throwError "tropical: unresolved metavariable"
  return e

def prove (cfg : Config) (ds : Array Name) (goal : Expr) (args : Array Expr) : MetaM Expr := do
  let g ← ground goal
  let args ← args.mapM ground
  if g.isFalse then refute cfg ds args
  else
    unless ← isProp g do throwError "tropical: expected proposition"
    withLocalDeclD `h (mkNot g) fun h => do
      let pf ← refute cfg ds (#[h] ++ args)
      return mkApp2 (mkConst ``Classical.byContradiction) g (← mkLambdaFVars #[h] pf)

open Lean.Elab Tactic

private declare_config_elab elabTropicalConfig Config

public section

/--
`tropical [h₁,...]` estimates with nonnegative monomials (log LP).
Knows products, powers with numeric exponent, ratios, and very crude
sums. Does *not* know any linear arithmetic or exponential function.
Uses only the given facts. Like `growth`, expects the canonical instances.
-/
syntax (name := tacticTropical)
  &"tropical" optConfig
  (colGt ppSpace "unfold " "[" ident,* "]")?
  (colGt ppSpace "[" term,* "]")? : tactic

elab_rules : tactic
  | `(tactic| tropical $cfg:optConfig $[unfold [$names,*]]? $[[$hs,*]]?) =>
    withMainContext do
      let g ← getMainGoal
      let cfg ← elabTropicalConfig cfg
      let ds ← (names.map (·.getElems) |>.getD #[]).mapM fun id =>
        realizeGlobalConstNoOverloadWithInfo id
      let args ← (hs.map (·.getElems) |>.getD #[]).mapM fun h => elabTerm h none
      let pf ← ground (← prove cfg ds (← g.getType) args)
      g.checkNotAssigned `tropical
      unless (← getMainGoal) == g do throwError "tropical: main goal changed"
      g.assign pf
      replaceMainGoal []

end
end OAI.Analysis.Langlands.Growth.Tropical
end
