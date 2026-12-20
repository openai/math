module
public import OAI.NumberTheory.BSD.RADCOM.C04.Seek.Bounds
public import OAI.NumberTheory.HeckeWeil.Money

/-!
# Variant of `money` adding play parameter bounds
-/

public meta section
namespace OAI.NumberTheory.BSD.RADCOM.Find
open Lean Meta OAI.NumberTheory.HeckeWeil.Money Play.Ready

/-- Add coarse bounds about heads occurring in input. The play hypothesis
supplies the lemmas; in particular use on problems with a single play. -/
def paramHook (h : Expr) : Hook := fun data => do
  let mut needN := false
  let mut needT := false
  let mut facts := #[← mkAppM ``nInput #[h]]
  let mut names : NameSet := {}
  for src in data do
    let .const nm _ := src.expr.getAppFn | continue
    names := names.insert nm
    if nm == ``v then
      let .app _ i := src.expr | continue
      needN := true
      if i.isAppOf ``Fin.succ then
        let .app _ j := i | continue
        facts := facts.push (← mkAppM ``vsInput #[h, j])
      else
        facts := facts.push (← mkAppM ``vInput #[h, i])
    else if nm == ``K || nm == ``cnt then
      let .app _ i := src.expr | continue
      needT := true
      facts := facts.push (← mkAppM (if nm == ``K then ``KInput else ``cntInput) #[h, i])
  if names.contains ``ell then
    needN := true
    facts := facts.push (← mkAppM ``rad #[h])
  for (n,l) in #[(``mass, ``mInput), (``sd, ``σInput), (``lam, ``ΛInput),
      (``q0, ``qInput), (``grids, ``gridsInput)] do
    if names.contains n then
      needT := true
      facts := facts.push (← mkAppM l #[h])
  for (n,l) in #[(``Stage.W, ``wInput), (``Stage.R, ``rInput), (``Stage.C, ``cInput),
      (``Color.degree, ``dInput), (``torStage, ``kInput)] do
    if names.contains n then
      facts := facts.push (← mkAppM l #[h])
  if needT || names.contains ``T then
    needN := true
    facts := facts.push (← mkAppM ``TInput #[h])
  if needN || names.contains ``N then
    facts := facts.push (← mkAppM ``NInput #[h])
  return facts

open Lean.Elab Tactic in
/-- Run `money` with play parameter facts (given a `Play.Ready` hypothesis).
Unfolds the play arithmetic abbreviations, `slack` and `Window`. -/
elab &"pmoney " h:term:max args:moneyArgs : tactic => do
  let he ← withMainContext do
    let e ← instantiateMVars (← elabTerm h none)
    if e.hasMVar then throwError "incomplete Play.Ready argument"
    return e
  evalMoney args {
    hooks := #[paramHook he]
    unfolds := #[``Stage.k, ``Stage.deg, ``Play.radius, ``Play.Λ, ``Play.σ, ``Play.m, ``Play.q,
      ``slack, ``Window]
  }

end OAI.NumberTheory.BSD.RADCOM.Find
