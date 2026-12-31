module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Rotor.PreludeRotor

/-! Negative Tate powers in coefficient movements. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Rotor

variable (K : Type) [Group K] (p : ℕ) [Fact p.Prime] (J : Type) [DecidableEq J]

def negTate (n : ℕ) : Rotor K p J where
  X z := (tate K p J n).X z⁻¹
  P g := (tate K p J n).P g⁻¹
  rate := -n

variable {K p J} (n : ℕ)

@[simp] theorem negTate_U (g : K) : (negTate K p J n).U g = 1 := by
  change (tate K p J n).X (1⁻¹, g⁻¹) = _
  rw [inv_one]
  exact tate_U ..

variable [TopologicalSpace K]

theorem lesser_negTate (q : LieQuotient K) : (negTate K p J n).Lesser q :=
  fun _ _ _ => by simp

open TimeGroup

variable [Fintype J]

omit [TopologicalSpace K] [Fintype J] in
theorem twist_negTate : (negTate K p J n).twist n = trivial K p J := by
  unfold twist negTate tate
  congr
  · funext z
    simp [twist, trivial, smul_smul, scale_ne_zero]
  · funext g
    simp [twist, trivial, smul_smul, ← mul_pow]
  · exact neg_add_cancel _

theorem sound_negTate : (negTate K p J n).Sound where
  X_continuous := by
    simp only [negTate, tate, twist, trivial, scale_inv]
    exact ((continuous_scale.inv₀ scale_ne_zero).pow _).smul continuous_const
  X_one := by simp [negTate, tate, twist, trivial]
  X_mul _ _ := by
    simp [negTate, tate, twist, trivial, scale_mul, mul_pow, smul_smul, mul_comm]
  X_time z := by
    rw [negTate_U]
    simp [negTate, tate, twist, trivial, Real.exp_neg, Real.exp_nat_mul, scale]
  P_continuous := (sound_tate n).P_continuous.comp continuous_inv
  P_one := by simp [negTate, tate, twist, trivial]
  P_mul _ _ := by
    simp [negTate, tate, twist, trivial, mul_pow, smul_smul, mul_comm]

end OAI.NumberTheory.Langlands.BlochKato.TP.Rotor
