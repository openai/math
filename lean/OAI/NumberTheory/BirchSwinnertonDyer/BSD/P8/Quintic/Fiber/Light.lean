module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber.Ceiling
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Curves
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Local
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Tamagawa
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Kills
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Scale
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Conductor.Character.Local
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Opening.CaseField

/-!
# Period and Tamagawa for F₁ over H

H is totally real of discriminant 11⁴, and unramified away from 11
(which is good). Thus geometric component groups stay trivial;
the period scales by the totally real formula.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber

open Common P6.Three89 BSDSpec.Conductor NumberField

private abbrev q : Nat.Primes := ⟨11, by decide⟩

private lemma cyclic_real [NumberField H] [Places H] :
    IsTotallyReal H ∧ (discr H).natAbs = 11^4 ∧ F1.toAV.GoodRam H := by
  revert ‹NumberField H› ‹Places H›
  rw [show H = K q 5 from Opening.base_eq.symm]
  intro _ _
  obtain ⟨χ⟩ := Character.nonempty q 5 (by decide)
  refine ⟨χ.totalReal, χ.discr_natAbs, fun v => ?_⟩
  by_cases hv : v.p = q
  · left
    rw [v.below_rat, hv]
    exact good (-4) q (by decide) (by decide)
  · exact .inr (χ.unramified v hv)

public theorem period_tamagawa [NumberField H] [Places H] :
    (cabin F1.toAV).period = F1.toAV.period ^ 5 / 121 ∧
    ∀ v, (cabin F1.toAV).tamagawa v = 1 := by
  obtain ⟨ht,hd,hg⟩ := cyclic_real
  refine ⟨?_, fun v => ((kills (-4)).bc hg v).tamagawa_eq_one⟩
  have h : Real.sqrt |(discr H : ℝ)| = 121 := by
    rw [Real.sqrt_eq_iff_eq_sq (abs_nonneg _) (by positivity)]
    rw [show (121 : ℝ)^2 = 14641 by norm_num]
    simpa using congrArg (Nat.cast : ℕ → ℝ) hd
  have hp := F1.toAV.period_bc_totallyReal H hg
  rw [h, F1.dim_eq_one, pow_one, finrank_H] at hp
  rw [eq_div_iff (by norm_num), mul_comm]
  exact hp

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber
