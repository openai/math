module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.LinearCombination

/-!
# Taking logs in estimates
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict

open Real

namespace PowerLog

theorem log_inj {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : log x = log y → x = y :=
  fun h ↦ Real.log_injOn_pos hx hy h

end PowerLog

open Lean Parser.Tactic

scoped macro "powerlog_goal" : tactic =>
  `(tactic| (
    first
    | refine (log_le_log_iff ?_ ?_).mp ?_
    | refine (log_lt_log_iff ?_ ?_).mp ?_
    | refine PowerLog.log_inj ?_ ?_ ?_
    with_reducible_and_instances positivity
    with_reducible_and_instances positivity))

scoped macro "powerlog_hyp" h:ident : tactic =>
  `(tactic| first
    | have $h := congrArg Real.log $h
    | first
      | have $h := log_le_log ?_ $h
      | have $h := log_lt_log ?_ $h
      swap
      with_reducible_and_instances positivity)

scoped macro "powerlog_expand" loc:(location)? : tactic =>
  `(tactic| simp (failIfUnchanged := false) (disch := with_reducible_and_instances positivity)
    only [log_mul, log_div, log_pow, log_rpow, log_zpow,
      log_inv, log_sqrt, log_exp, log_one,
      Nat.cast_pow, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one,
      Int.cast_natCast, Int.cast_neg, Int.cast_ofNat]
    $[$loc:location]?)

/-- Apply `Real.log` in inequalities/equalities of positive reals, then expand
products/quotients/powers/exp and common casts. Often followed by `linear_combination`.
Usage: `powerlog h₁ h₂ ⊢`, `powerlog h₁`, `powerlog`. For hypotheses this
also keeps the original, shadowed, for `positivity`. Expansion of logs can
silently fail on subexpressions whose positivity could not be established by
`positivity`; check the resulting state. -/
scoped macro "powerlog" hs:(ppSpace colGt ident)* tg:(" ⊢")? : tactic => do
  if hs.isEmpty then
    `(tactic| (powerlog_goal; powerlog_expand))
  else
    let steps ← hs.mapM fun h => `(tactic| powerlog_hyp $h)
    let finish ← if tg.isSome then
        `(tactic| powerlog_expand at $hs* ⊢)
      else
        `(tactic| powerlog_expand at $hs*)
    let steps ← steps.foldrM (fun s tail => `(tactic| ($s; $tail))) finish
    if tg.isSome then
      `(tactic| (powerlog_goal; $steps))
    else
      return steps

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict
