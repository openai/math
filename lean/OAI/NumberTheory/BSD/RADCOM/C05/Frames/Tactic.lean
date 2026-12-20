module

public import OAI.NumberTheory.BSD.RADCOM.C05.Frames.Line

/-!
# Germ trop tactic
-/

open Filter

namespace OAI.NumberTheory.BSD.RADCOM.Frames

open OAI.NumberTheory.RankCircuits.Growth

open Lean Elab Tactic Meta

namespace GTrop

open Lean.Parser.Tactic (simpLemma)

public section

/-- Prove an ordered field or asymptotic claim along a Line, with explicit
argument list. Example `gtrop u [hrough, fun n => exactBound n]`.

* Arguments: proofs or hints, for `trop only`. Proofs universally
  quantified over ℕ become eventual. Eventual inequalities/equalities
  over ℝ along `u.l` lift to the germ field; so do direct real
  inequalities/equalities (proof arguments, syntactic).
* Hints: `u.K` terms, or terms of type ℝ or ℕ → ℝ.
* Goal, facts, hints are simplified as by `simp only [g_pull]`; you can
  add extra simp lemmas via final `with [..]`.
* Config after tactic name as for `trop`, plus `+traceGoal` to display
  the transformed problem. Here the canonDepth default is 0.
-/
syntax (name := gtropTac) "gtrop" Lean.Parser.Tactic.optConfig
  ppSpace term:max (" [" term,* "]")?
  (ppSpace "with " "[" simpLemma,* "]")? : tactic

end

meta section

private structure Config extends toTropConfig : OAI.NumberTheory.RankCircuits.Tropic.Config where
  canonDepth := 0
  traceGoal : Bool := false

private declare_config_elab elabConfig Config

private def finish (e : Expr) : MetaM Expr := do
  let e ← instantiateMVars e
  if e.hasExprMVar then throwError "gtrop got metavariables: {e}"
  return e

private def realCmp (e : Expr) : Bool :=
  match_expr e with
  | Eq k _ _ => k.isConstOf ``Real
  | LE.le k _ _ _ => k.isConstOf ``Real
  | LT.lt k _ _ _ => k.isConstOf ``Real
  | _ => false

private def liftProof (u p h : Expr) : Expr :=
  let ℕ' := mkConst ``Nat
  let f := mkApp (mkConst ``Line.l) u
  let ofAll (q h : Expr) :=
    mkApp4 (mkConst ``Filter.Eventually.of_forall [0]) ℕ' q f h
  let lam (b : Expr) := Expr.lam `n ℕ' b .default
  match p with
  | .forallE _ d b _ =>
    if d.isConstOf ``Nat then ofAll (lam b) h
    else h
  | _ => if realCmp p then ofAll (lam p) (lam h) else h

private def prepArg (u : Expr) (sc : MkSimpContextResult) (traceGoal : Bool)
    (a : Expr) : MetaM Expr := do
  let ty ← finish (← inferType a)
  if ← isProp ty then
    let h := liftProof u ty a
    let p ← inferType h
    let (r,_) ← simp p sc.ctx sc.simprocs
    if traceGoal then logInfo m!"fact: {r.expr}"
    let h ← if let some e := r.proof? then mkEqMP e h else pure h
    mkExpectedTypeHint h r.expr
  else
    let a ←
      if ← isDefEq ty (mkApp (mkConst ``Line.K) u) then pure a
      else if ← isDefEq ty (mkConst ``Real) then pure (mkApp2 (mkConst ``Line.c) u a)
      else if ← isDefEq ty (← mkArrow (mkConst ``Nat) (mkConst ``Real)) then
        pure (mkApp2 (mkConst ``Line.g) u a)
      else throwError "expected scalar hint"
    let (r,_) ← simp a sc.ctx sc.simprocs
    if traceGoal then logInfo m!"hint: {r.expr}"
    return r.expr

@[tactic gtropTac]
public def evalGTrop : Tactic := fun stx => withMainContext do
  let `(tactic| gtrop $cfg:optConfig $u $[[$args,*]]? $[with [$extra,*]]?) := stx
    | throwUnsupportedSyntax
  let cfg ← elabConfig cfg
  let g ← getMainGoal
  let extra := extra.map (·.getElems) |>.getD #[]
  let pull := mkIdent `g_pull
  let sc ← mkSimpContext (← `(tactic| simp (zetaDelta := $(quote cfg.zetaDelta)) only
    [← Line.le_iff, ← Line.lt_iff, ← Line.eq_iff, Filter.eventually_and, $pull:ident, $extra,*]))
    (eraseLocal := false)
  let u ← finish (← elabTermEnsuringType u (mkConst ``Line))
  let args ← (args.map (·.getElems) |>.getD #[]).mapM fun a => do finish (← elabTerm a none)
  let target ← finish (← g.getType)
  let prf ← do
    let args ← args.mapM (m := MetaM) (prepArg u sc cfg.traceGoal)
    let (r,_) ← simp target sc.ctx sc.simprocs
    if cfg.traceGoal then logInfo m!"goal: {r.expr}"
    let h ← OAI.NumberTheory.RankCircuits.Tropic.proveMeta {} cfg.toTropConfig false r.expr
      (some (mkApp (mkConst ``Line.K) u)) args
    if let some e := r.proof? then mkEqMPR e h else pure h
  g.checkNotAssigned `gtrop
  g.assign (← finish prf)
  replaceMainGoal []

end
end GTrop
end OAI.NumberTheory.BSD.RADCOM.Frames
