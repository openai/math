module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Totals
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Counts.Counts
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Clear
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.TaylorMellin
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Sha calculations

Comparison of the elementary Mellin bounds to the arithmetic
factors. Uses the odd-square constraint.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89
open Common Split Real

private lemma scale :
    A E < 3.2 ∧ (25 < A F0 ∧ A F0 < 25.2) ∧ A F1 < 13 := by
  have hp : 0 < 2*π := by positivity
  simp only [A, root, conductorE, conductorF0, conductorF1,
    div_lt_iff₀ hp, lt_div_iff₀ hp]
  push_cast
  have p := pi_gt_d4
  have q := pi_lt_d4
  rw [sqrt_lt' (by positivity), sqrt_lt' (by positivity), sqrt_lt' (by positivity),
    lt_sqrt (by positivity)]
  constructor
  · nlinarith
  constructor
  · constructor <;> nlinarith
  · nlinarith

theorem shaE : Nat.card E.Sha = 1 := by
  apply E.clear_sha cleared.1.2 _ (via_quotient.2.trans (expand generatesE.card))
  apply E.norm_leadingCoeff_bound.trans
  calc
    _ < (4:ℝ)*3.2^2 / (2^2 * 2) := by
      rw [via_quotient.1,rankE]
      have := Apos E
      have := scale.1
      have := add_one_le_exp 1
      gcongr; linarith
    _ < _ := by linarith [lowerE]

theorem shaF0 : Nat.card F0.Sha = 1 := by
  apply F0.clear_sha cleared.2.1.2 _ (calibration.1.2.trans (expand generatesF0.card))
  have hs : 1.4 < √2 := by rw [lt_sqrt (by norm_num)]; norm_num
  have hl : 2.5 < F0.period * F0.regulator := by
    rw [periodF0,regF0,mul_one]
    nlinarith [periodF1]
  have ht := F0.norm_leadingCoeff_additive_three (by rw [conductorF0]; decide)
    (calibration.1.1.trans rankF0)
  rw [Counts.ap3_F0] at ht
  push_cast at ht
  have he : -1/8 < -3/A F0 := (lt_div_iff₀ (Apos F0)).mpr (by linarith [scale.2.1.1])
  linarith [scale.2.1.2,add_one_le_exp (-3 / A F0)]

theorem shaF1 : Nat.card F1.Sha = 1 := by
  apply F1.clear_sha cleared.2.2.2 _ (calibration.2.2.trans (expand torsionF1))
  apply (F1.norm_leadingCoeff_additive (by rw [conductorF1]; decide)).trans
  rw [regF1]
  nlinarith [scale.2.2,periodF1,heightF1.1]

/-- Also, as for CM23, no rational hom across the quotient in either
direction (checked componentwise). -/
theorem different_rank (X : EC ℚ) (h : X = E ∨ X = F0) :
    (∀ f : X.Hom F1.toAV, f = 0) ∧ (∀ f : F1.Hom X.toAV, f = 0) := by
  have d : X.rank ≠ F1.rank := by rcases h with rfl|rfl <;> simp [rankE,rankF0,rankF1]
  exact ⟨X.hom_zero F1 (.inl d), F1.hom_zero X (.inl d.symm)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89
