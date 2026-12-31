module

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Params
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcScale

/-!
# Running D along generic Trial sequences

For the API (including extraction of usual statements), see First.RunAPI.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First

set_option autoImplicit false

open Filter

/-- A sequence of trials such that any usual property holds eventually on it. -/
class Run where
  curr : ℋ Trial
  ap {P : [Trial] → Prop} : UsuallyT P → Ev (fun [Cur] => @P curr)

attribute [instance_reducible] Run.curr
attribute [local instance] Run.curr

theorem per_pos [Trial] : 0 < per := Nat.succ_pos _

theorem period_pos [Trial] : 0 < period :=
  mul_pos (Nat.cast_pos.mpr per_pos) (Real.log_pos (by norm_num))

theorem one_lt_freq [Trial] : 1 < freq :=
  Real.one_lt_exp_iff.mpr (Real.rpow_pos_of_pos period_pos _)

theorem le_log_freq_fun (f : Trial → ℝ) :
    UsuallyT (fun [t : Trial] => f {t with p := 0} ≤ Real.log freq) := by
  simp only [UsuallyT, Trial.tails, eventually_bind, eventually_map, freq, Real.log_exp]
  refine Eventually.of_forall fun d => Eventually.of_forall fun c =>
    Eventually.of_forall fun a => Eventually.of_forall fun j =>
    Eventually.of_forall fun b => ?_
  have h : Tendsto (fun n : ℕ => ((n+1 : ℕ) : ℝ) * Real.log 2) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).atTop_mul_const
      (Real.log_pos (by norm_num))
  exact ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/3)).comp h).eventually
    (eventually_ge_atTop (f ⟨d, c, a, j, b, 0⟩))

/-- Along a run, even log frequency dominates any function of all previous parameters. -/
theorem log_freq_big [Run] (f : Trial → ℝ) :
    Ev (f {Run.curr with p := 0} ≤ Real.log freq) :=
  Run.ap (P := fun [t : Trial] => f {t with p := 0} ≤ Real.log freq) (le_log_freq_fun f)

theorem freq_large [Run] (c : ℝ) : Ev (c ≤ freq) :=
  (log_freq_big fun _ => c).mono fun h =>
    h.trans (Real.log_le_self (zero_lt_one.trans one_lt_freq).le)

/-- The power scale at vacuum frequency. -/
def N [Run] : Scale :=
  ⟨freq, one_lt_freq, freq_large⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First
