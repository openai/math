module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Zero
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Order
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Green.Proof
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Gradient
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Period
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Arithmetic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Kol.Odd

/-!
# Tangent value in rank one
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.L

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star

private theorem diagonal :
    HasDerivAt (fun z => (E 1).entireL z * (E 7).entireL z)
      ((area : ℂ) / (2 * Real.sqrt 7) * H G) 1 ∧
    (E 1).entireL 1 * (E 7).entireL 1 = 0 := by
  obtain ⟨_,_,hh,hg,hval⟩ := Green.exists_duet
  apply Lift.crossing _ _ conductor_one _ f_deck an_twist _ _ area_pos hh hg hval
  rintro n ⟨m,rfl⟩
  exact an_one_vanish _ (by omega)

/-- Vanishing and the derived product formula. -/
private theorem tangent :
    (E 7).entireL 1 = 0 ∧
    deriv (E 7).entireL 1 = (E 7).period * H G / 2 := by
  obtain ⟨hd,hz⟩ := diagonal
  have hn : (E 1).entireL 1 ≠ 0 := by
    rw [value_exact]
    exact div_ne_zero (Complex.ofReal_ne_zero.mpr (E 1).period_pos.ne') (by norm_num)
  have hv := (mul_eq_zero.mp hz).resolve_left hn
  refine ⟨hv, mul_left_cancel₀ hn ?_⟩
  have e := (((E 1).entireL_differentiable 1).hasDerivAt.mul
    ((E 7).entireL_differentiable 1).hasDerivAt).unique hd
  rw [hv, mul_zero, zero_add] at e
  rw [e, value_exact, area, period, Prim.period_eq sf7, ← Prim.half_period]
  push_cast
  ring

public theorem aligned :
    (E 7).rank = 1 ∧
    (E 7).analyticRank = 1 ∧
    (E 7).leadingCoeff = (E 7).B ∧
    0 < (E 7).B := by
  rw [B_seven (fun p hp => (Kol.odd p hp).2)]
  have hp := half_pos (mul_pos (E 7).period_pos H_G_pos)
  obtain ⟨hz,hd⟩ := tangent
  have h : (E 7).analyticRank = 1 := by
    have nd : deriv (E 7).entireL 1 ≠ 0 := by
      rw [hd]
      exact_mod_cast hp.ne'
    have h : analyticOrderAt (E 7).entireL 1 = ((1:ℕ) : ℕ∞) := by
      rw [analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero
        ((E 7).entireL_differentiable.analyticAt _)]
      simpa [hz, Nat.lt_one_iff] using nd
    rw [Common.EC.analyticRank, h]
    rfl
  refine ⟨rank_seven, h, ?_, hp⟩
  simp [Common.EC.leadingCoeff, h, hd]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.L
