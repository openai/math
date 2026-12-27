module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Entire
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.HasLead
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEuler
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Euler.Analytic

/-! Order at 1. -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open Filter Set Complex
open scoped ComplexOrder Topology

variable (E : EC ℚ)


theorem entireL_ne_two : E.entireL 2 ≠ 0 := by
  rw [E.entireL_eq_L (by norm_num)]
  exact E.eulerCompatible.good.L_ne_zero (by norm_num)

@[expose] noncomputable def analyticRank : ℕ := (analyticOrderAt E.entireL 1).toNat

@[expose] noncomputable def leadingCoeff : ℂ :=
  iteratedDeriv E.analyticRank E.entireL 1 / E.analyticRank.factorial

theorem analyticOrderAt_one : analyticOrderAt E.entireL 1 = E.analyticRank := by
  refine (_root_.ENat.natCast_toNat fun h => ?_).symm
  exact E.entireL_ne_two
    (AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (g := fun _ => 0)
      (fun _ _ => E.entireL_differentiable.analyticAt _) (fun _ _ => analyticAt_const)
      isPreconnected_univ trivial (analyticOrderAt_eq_top.mp h) trivial)

theorem analyticRank_eq_zero : E.analyticRank = 0 ↔ E.entireL 1 ≠ 0 := by
  rw [← Nat.cast_eq_zero (R := ℕ∞), ← analyticOrderAt_one]
  simpa [E.entireL_differentiable.analyticAt] using
    (analyticOrderAt_eq_zero (f := E.entireL) (z₀ := 1))

theorem analyticAt_entireL_shift (z : ℂ) :
    AnalyticAt ℂ (fun z => E.entireL (1+z)) z :=
  (E.entireL_differentiable.analyticAt _).comp (analyticAt_const.fun_add analyticAt_id)

theorem leadingCoeff_ne : E.leadingCoeff ≠ 0 :=
  div_ne_zero ((analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero
    (E.entireL_differentiable.analyticAt _)).mp E.analyticOrderAt_one).2 (by positivity)

theorem hasLead_of_nonzero (h : ∀ z : ℂ, 1 < z.re → E.entireL z ≠ 0) :
    HasLead (fun z => E.entireL (1+z)) E.analyticRank E.leadingCoeff ∧
      0 < E.leadingCoeff := by
  have hl : HasLead (fun z => E.entireL (1+z)) E.analyticRank E.leadingCoeff := by
    refine HasLead.nat_iff.mpr ⟨_,fun _ _ => E.analyticAt_entireL_shift _,fun _ _ => rfl,
      fun z hz => h _ (by simpa),?_, by simp [iteratedDeriv_comp_const_add, leadingCoeff]⟩
    rw [analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (E.analyticAt_entireL_shift _)]
    simpa only [iteratedDeriv_comp_const_add, add_zero] using
      (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero
        (E.entireL_differentiable.analyticAt _)).mp E.analyticOrderAt_one
  refine ⟨hl,hl.pos (fun x hx => ?_)⟩
  rw [entireL_eq_L _ (by simp; linarith), AV.L, add_sub_cancel_left]
  exact E.eulerCompatible.good.L_pos E.eulerCompatible.isReal (by linarith)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
