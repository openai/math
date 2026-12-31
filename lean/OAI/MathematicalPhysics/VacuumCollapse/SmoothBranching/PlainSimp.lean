module

public meta import Lean.Elab.Tactic.Simp

/-!
# Simp on expressions with nested sums

A small tactic used for the longer tensor calculations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PlainSimp

set_option autoImplicit false

public meta section

open Lean Meta Elab Tactic

/-- Run `simp` without custom congruence lemmas. This helps performance e.g.
with nested sums. (In a region with no simplification, trying a congruence
lemma and then falling back to ordinary traversal can give exponential behavior.)

Syntax: `plain simp only [...]`, also accepts ordinary `simp` options such as locations.
Not `simp?` or `tactic.simp.trace`. -/
scoped syntax (name := plainSimp) &"plain " Lean.Parser.Tactic.simp : tactic

@[tactic plainSimp] def evalPlainSimp : Tactic := fun stx => withMainContext do
  let s := stx[1]
  withTacticInfoContext s do
    let r ← mkSimpContext s false
    let c := r.ctx
    let base ← Simp.mkContext c.config c.simpTheorems {} c.userConfig
    let ctx := base.setZetaDeltaSet c.zetaDeltaSet c.initUsedZetaDelta
    let stats ← r.dischargeWrapper.with fun dis => withLoopChecking { r with ctx } do
      simpLocation ctx r.simprocs dis (expandOptLocation s[5])
    withRef s do warnUnusedSimpArgs r.simpArgs stats.usedTheorems
    Simp.reportDiag stats.diag

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PlainSimp
