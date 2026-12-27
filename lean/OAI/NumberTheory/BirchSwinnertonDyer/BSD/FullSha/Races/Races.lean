module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Races.StageEval
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Races.KRaces

/-!
The `races` tactic for asymptotic inequalities in FullSha.

A typical goal is `∀ᶠ s in k.life, s.L + 3 ≤ s.P`. The tactic bounds
the difference of the two sides by tracking powers of `s.P` and log
factors. It works best when there is a strict gap in growth rates.

If comparing the exponents requires `k.u` to be sufficiently large,
enclose the stage argument in `abegin k =>` at `huge`. The examples
at the end of this module show both direct use on eventual goals and
pointwise use with hints.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.FullSha.Races

public section
namespace I

lemma of_nonpos (x y : ℝ) (h : x-y ≤ 0) : x ≤ y :=
  sub_nonpos.mp h

lemma of_neg (x y : ℝ) (h : x-y < 0) : x < y :=
  sub_neg.mp h

end I
end

open Lean Meta Elab Tactic

public meta section

private def solve (goal : Claim) (hints : Array (Claim × Expr)) : StageM Expr := do
  if goal.cmp == .eq then throwError "expected inequality (≤ or <)"
  for (c,pf) in hints do Eval.accept c pf
  let x := goal.x
  let y := goal.y
  let a ← Eval.parse (subR x y)
  if goal.cmp == .le then
    if let some h := a.np? then return goal.out (call ``I.of_nonpos #[x,y,h])
  else
    if let some h := a.neg? then return goal.out (call ``I.of_neg #[x,y,h])
  throwError "race failed to show difference {if goal.cmp == .le then "≤" else "<"} 0\n\
    Try `set_option trace.OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Races.races true` for details."

/-- Bundle the gates as a tree and project to fill in requests. -/
private partial def bundle (p : Pt) (a : Array (Expr × MVarId)) (i n : Nat) :
    Expr × (Expr → MetaM Unit) :=
  if n ≤ 1 then
    let (x,m) := a[i]!
    (x,assignProof m)
  else
    let t := n/2
    let (x,f) := bundle p a i t
    let (y,g) := bundle p a (i+t) (n-t)
    (call ``Mag.Gate.both #[p.k,x,y], fun h => do
      f (call ``Mag.Gate.left #[p.k,p.s,x,y,h])
      g (call ``Mag.Gate.right #[p.k,p.s,x,y,h]))

private def gates (st : StageState) (pf : Expr) : TacticM Unit := do
  let table : Std.HashMap MVarId Expr :=
    st.requests.fold (init := ∅) fun t gate m => t.insert m gate
  let used := ((← instantiateMVars pf).collectMVars {}).result
  let a := used.filterMap fun m => table[m]?.map (fun gate => (gate,m))
  unless a.isEmpty do
    let p := st.pt
    let (gate,fill) := bundle p a 0 a.size
    let h ← request p.s.fvarId! (p.ok gate) (call ``Mag.Gate.valid #[p.k,gate])
    fill h

private def stageFrame : MetaM (Pt × Frame) := do
  let f? ← findFrame? fun α l _ =>
    α.isAppOfArity ``Stage 1 && l == call ``Knob.life #[α.appArg!]
  let some f := f? | throwError "expected `abegin` at Stage"
  let α ← instantiateMVars (← f.x.getType)
  unless α.isAppOfArity ``Stage 1 && !α.hasExprMVar do
    throwError "expected Stage type without metavariables"
  return (⟨α.appArg!,mkFVar f.x⟩,f)

private def elabHint (t : TSyntax `term) : TacticM (Claim × Expr) := withRef t do
  let pf ← instantiateMVars (← elabTerm t none)
  if pf.hasExprMVar then throwError "expected hint without metavariables"
  return (← claimOf (← inferType pf),pf)

private def pointwise (terms : Array (TSyntax `term)) : TacticM Unit := do
  let (pt,f) ← stageFrame
  let goal ← claimOf (← getMainTarget)
  let hints ← terms.mapM elabHint
  let init : StageState := { pt, cutoff := f.cutoff }
  let ((pf,st),sc) ← ((solve goal hints).run init).run (← scalarState pt.k)
  gates st pf
  finish pf sc

/--
`races` tries stage asymptotic inequalities (≤ or <). Use inside
`abegin`, at a pointwise goal; can also introduce eventual binders.
`races [h,...]` for hints (inequalities bounding subexpressions).

Hints are processed in order. For instance, to bound `x` using
`hy : y ≤ s.P` and `hx : x ≤ y + 3`, write `races [hy, hx]` so that
the bound on `y` is available when processing `hx`. Hints are matched
syntactically after casting to `ℝ`. A strict inequality supplied as a
hint is used as a weak inequality.
-/
syntax (name := racesTac) &"races" (" [" term,* "]")? : tactic

@[tactic racesTac] def elabRaces : Tactic := fun stx =>
  withMainContext do
    let `(tactic| races $[[$ts,*]]?) := stx | throwUnsupportedSyntax
    let goal ← instantiateMVars (← getMainTarget)
    if goal.isAppOfArity ``Filter.Eventually 3 then
      withoutRecover do
        evalTactic (← `(tactic| abegin s 2 => races $[[$ts,*]]?))
    else pointwise (ts.map (·.getElems) |>.getD #[])

end
end BSD.FullSha.Races

/-! Examples. -/

open BSD.FullSha Filter

example (k : Knob) : ∀ᶠ s in k.life, s.L + 3 ≤ s.P := by
  races

example (g : ℝ) (hg : 0 < g) :
    ∀ᶠ k in huge, ∀ᶠ s in k.life,
      2 * s.P ^ (-3*k.a) * s.L + Real.log s.P * s.P ^ (-(0.1/g)) ≤
        s.P ^ (-k.a) := by
  races

example (k : Knob) :
    ∀ᶠ s in k.life, ∀ x : ℝ, x ≤ s.P → x + 1 < s.P ^ 2 := by
  abegin s =>
    intro x hx
    races [hx]

example (k : Knob) :
    ∀ᶠ s in k.life, s.θ / s.P < 2*s.P^(-0.4 : ℝ) - s.P^(-400 : ℝ) := by
  races

example (k : Knob) : ∀ᶠ s in k.life, s.dy (k.u^3 - 1) < s.base := by
  races

example (k : Knob) (a b : ℝ) :
    ∀ᶠ s in k.life, max (s.P^a) (s.P^b) < max (s.P^(a+1)) (s.P^(b+1)) := by
  races

example (g : ℕ) (hg : 0 < g) :
    ∀ᶠ k in huge, ∀ᶠ s in k.life, ∀ x y : ℝ,
      x ≤ y * s.P^(0.6 - 0.1/(g:ℝ)) → y ≤ s.P^(10*k.a) →
      x+y ≤ s.P^(0.6 - 100*k.a) := by
  abegin k =>
    abegin s =>
      intro x y hx hy
      races [hy, hx]

end OAI.NumberTheory.BirchSwinnertonDyer
