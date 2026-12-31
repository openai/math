module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Regatta.Quay
public import OAI.NumberTheory.Langlands.BlochKato.TP.Band.Mass
import Mathlib.Tactic.Module

/-!
# Passive price and loss arithmetic

Price uniform (avoids logarithm of modulus).
The exponent is generous and uniform. This file also arranges
the widening to pay an arbitrary fee on the auxiliary ray.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open Real (log)

/-- Static cap cost constant. -/
def floatFee : ℝ := 2 ^ 20

/-- Scales in the passive argument. -/
structure Fare where
  m : ℝ
  T : ℝ
  H : ℝ
  base : 2 ≤ m
  level : 1 ≤ T
  big : 2 ≤ H

namespace Fare
variable (p : Fare)

/-- Ground fee allowed. -/
def fee := floatFee / p.m^2

/-- Adapter fee. -/
def δ := (120*p.T^2) * p.fee

/-- Overall price per unit volume. -/
def price := 32 / p.H

/-- Output loss. -/
def loss := (p.H^32 * p.T / p.m)^2

theorem mpos : 0 < p.m := by linarith [p.base]
theorem Hpos : 0 < p.H := by linarith [p.big]
theorem Tpos : 0 < p.T := by linarith [p.level]
theorem log_nonneg : 0 ≤ log p.m := Real.log_nonneg (by linarith [p.base])
theorem fee_pos : 0 < p.fee := div_pos (pow_pos (by norm_num) _) (pow_pos p.mpos _)
theorem δ_pos : 0 < p.δ := mul_pos (by nlinarith [p.level]) p.fee_pos

def regatta : Regatta := ⟨p.H,p.δ,p.big,p.δ_pos⟩

/-- Deepest comparisons use this extra depth. -/
def S := p.regatta.S p.regatta.stop

theorem S_large : 16 ≤ p.S := p.regatta.strong _
theorem S_pos : 0 < p.S := p.regatta.S_pos _

def swell := p.regatta.swell 0

theorem loss_le : 1000*p.swell ≤ p.loss := by
  have a : 1000 * (24 * 512^2) * 120 * floatFee ≤ p.H^62 :=
    le_trans (by unfold floatFee; norm_num) (pow_le_pow_left₀ (by norm_num) p.big 62)
  simp only [loss, swell, regatta, Regatta.swell, Regatta.S, δ, fee]
  calc
    _ = 1000 * (24 * 512^2) * 120 * floatFee * (p.H*p.T/p.m)^2 := by ring
    _ ≤ _ * _ := mul_le_mul_of_nonneg_right a (sq_nonneg _)
    _ = _ := by ring

theorem price_pos : 0 < p.price := div_pos (by norm_num) p.Hpos

variable {U : Type} [AddCommGroup U] [PartialOrder U] [Module ℝ U]
  [IsOrderedAddMonoid U] [PosSMulMono ℝ U]

/-- Both slope and fee return within the discount window,
with arbitrary auxiliary increases. -/
theorem return_wider (d : U) (L : U) {g : U} (hg : 0 ≤ g) (u t : ℝ) :
    ∃ v : ℝ, 0 ≤ v ∧
      d + u • g + (L + t • g) ≤ d + L + v • g ∧
      p.swell • (L + t • g) ≤ p.swell • L + v • g := by

  refine ⟨max 0 (max (u + t) (p.swell*t)), le_max_left .., ?_, ?_⟩
  · rw [show d + u • g + (L + t • g) =
        d + L + (u + t) • g by module]
    exact add_le_add le_rfl
      (smul_le_smul_of_nonneg_right (le_max_of_le_right (le_max_left ..)) hg)
  · rw [smul_add,smul_smul]
    exact add_le_add le_rfl
      (smul_le_smul_of_nonneg_right (le_max_of_le_right (le_max_right ..)) hg)

end Fare

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
