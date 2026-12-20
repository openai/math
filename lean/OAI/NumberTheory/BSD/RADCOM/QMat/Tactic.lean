module

public import OAI.NumberTheory.BSD.RADCOM.QMat.Tactic.MatSupport
public meta import OAI.NumberTheory.BSD.RADCOM.QMat.Tactic.Reify

/-!
# `qmat`: equations on quaternion matrices

-/

public meta section

namespace OAI.NumberTheory.BSD.RADCOM.QMatTac

open Lean Meta Elab Tactic

private def ppWord (w : Word) : String :=
  String.intercalate " " <| w.map fun x =>
    "v" ++ toString x.atom ++ if x.flip then "*" else ""

private def ppMon (m : Mon) (c : Rat) : String :=
  let syms := m.sc.map fun
    | .atom n => "v" ++ toString n
    | .tr i [] => "tr(1:axis" ++ toString i ++ ")"
    | .tr _ w => "tr(" ++ ppWord w ++ ")"
  String.intercalate " " ([toString c] ++ syms ++ if m.w.isEmpty then [] else [ppWord m.w])

private def ppPoly (p : Poly) :=
  String.intercalate " + " (((p.take 20).map fun (m,c) => ppMon m c) ++
    if p.length > 20 then ["..."] else [])

private def report (ctx : Context) (goal remaining : Poly) : MessageData :=
  let atoms := MessageData.joinSep (ctx.atoms.toList.zipIdx.map fun (a,i) =>
    if let some p := ctx.inverse[i]? then m!"v{i}: inverse({ppPoly p})"
    else m!"v{i}: {a}") "\n"
  m!"qmat: search failed\ntarget difference: {ppPoly goal}\n\
    residual: {ppPoly remaining}\n{atoms}"

private def plusAdjoints (v : Vars) (eqns : Array Equation) : Array Equation :=
  eqns ++ eqns.filterMap fun eqn =>
    if let .mat i j := eqn.shape then
      some ⟨.mat j i, (v.adj i j).zero eqn.zero⟩
    else none

private def solveEq (eqns : Array Equation) (rules : List Rule) (d : Difference) : M Expr := do
  let v ← vars
  let S := v.space d.shape
  if d.nf.p.isNil then
    return ap ``Prf.close #[S, d.lhs, d.rhs, d.nf.h]
  let goal := d.nf.p.poly
  let cert ← search rules d.shape goal (← read).steps
  unless cert.p.isEmpty do throwError (report (← get) goal cert.p)
  let r ← reconstruct v eqns d.shape cert
  unless r.p.poly == goal do throwError "qmat: internal error: wrong search certificate"
  return ap ``Prf.finish #[S, d.lhs, d.rhs, d.nf.p.e, d.nf.h, r.h]

private partial def solve (eqns : Array Equation) (rules : List Rule) (target : Expr) :
    M Expr := withIncRecDepth do
  Core.checkSystem "qmat"
  match_expr ← whnf target with
  | True => return mkConst ``True.intro
  | And l r => return ap ``And.intro #[l,r, ← solve eqns rules l, ← solve eqns rules r]
  | _ => solveEq eqns rules (← readEq target)

private partial def addHints (eqns : Array Equation) (h : Expr) :
    M (Array Equation) := withIncRecDepth do
  Core.checkSystem "qmat"
  match_expr ← instantiateMVars (← inferType h) with
  | True => return eqns
  | And l r =>
    let eqns ← addHints eqns (ap ``And.left #[l,r,h])
    addHints eqns (ap ``And.right #[l,r,h])
  | _ => return eqns.push (← readHint h)

private def solveCore (target : Expr) (hints : Array Expr) : M Expr := do
  let eqns ← hints.foldlM addHints #[]
  let eqns := plusAdjoints (← vars) eqns
  let rules := eqns.toList.zipIdx.map fun (e,i) =>
    ({ id := i, p := e.zero.p.poly, shape := e.shape } : Rule)
  let rules := rules.mergeSort (fun a b => a.p.length ≤ b.p.length)
  solve eqns rules target

/-- Given a QMat equality (or real equality) and hints, construct a proof.
Requires canonical operations, as for the `qmat` tactic. -/
def prove (target : Expr) (hints : Array Expr := #[]) (cfg : Config := {}) : MetaM Expr :=
  withNewMCtxDepth do
    let target ← instantiateMVars target
    let hints ← hints.mapM instantiateMVars
    let p ← ((solveCore target hints) cfg).run' {}
    return ShareCommon.shareCommon' (← instantiateMVars p)

declare_config_elab elabConfig Config

syntax (name := tac) &"qmat" optConfig (" [" term,* "]")? : tactic

@[tactic tac] def evalQMat : Tactic := fun stx => do
  let `(tactic| qmat $cfg:optConfig $[[$hs,*]]?) := stx | throwUnsupportedSyntax
  let hintTerms := hs.map (·.getElems) |>.getD #[]
  closeMainGoalUsing ``tac fun goal _ => do
    let config ← elabConfig cfg
    let saved := (← getMCtx).mvarCounter
    let hints ← hintTerms.mapM fun h => elabTerm h none
    for h in hints do
      unless (← filterOldMVars (← getMVars h) saved).isEmpty do
        throwError "qmat: uninstantiated metavariables in hint{indentExpr h}"
    prove goal hints config
