module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.HeightPair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Period
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.SelmerSha
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.PeriodAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Special

/-!
# BSD arithmetic constant
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

namespace AV

variable {K : Type} [Field K] [NumberField K] [Places K] (A : AV K)

def B : ℝ :=
  (A.period * A.regulator * Nat.card A.Sha) /
    ((A.torsCount : ℝ) * A.dual.torsCount) *
    ((∏ᶠ v, A.tamagawa v : ℕ) : ℝ)

private theorem inputs :
    0 < A.period ∧ (∀ v, 0 < A.tamagawa v) := by
  exact ⟨A.period_pos, A.tamagawa_pos⟩

theorem totTamagawa_pos : 0 < ∏ᶠ v, A.tamagawa v :=
  Nat.succ_le_iff.mp <| one_le_finprod fun v => (inputs A).2 v

theorem B_pos [Finite A.Sha] : 0 < A.B :=
  mul_pos (div_pos
    (mul_pos (mul_pos (inputs A).1 A.regulator_pos) (Nat.cast_pos.mpr Nat.card_pos))
    (mul_pos (Nat.cast_pos.mpr A.torsCount_pos) (Nat.cast_pos.mpr A.dual.torsCount_pos)))
    (Nat.cast_pos.mpr A.totTamagawa_pos)

theorem B_ne_zero [Finite A.Sha] : A.B ≠ 0 := A.B_pos.ne'

end AV

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
