module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gear
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Vane
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Shift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Symbol.Symbol
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.EulerQ
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.CoeffDefs

/-!
# Calibration for power interpolation

Absolute value version of the arch formula. The L-value is at n+1 in
classical numbering; Euler omissions for the reflected value remain
visible as a product.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open P4 P6.Patch
open Nat (Primes)

def Calibrated (E : EC ℚ) (y : E.cofShape → ℤ) (n : ℕ) (S : Finset Primes)
    (a : E.cofShape → ℂ) : Prop :=
  ‖E.brace (fun i => (y i : ℂ)) a‖ * (2 * Real.pi) ^ (2 * n + 1) =
    ‖E.euler.L n‖ * (∏ q ∈ S, |(E.pFactor q (- (n : ℤ)) : ℝ)|) *
      (E.conductor : ℝ) ^ n * (n - 1).factorial * n.factorial

variable {E : EC ℚ} {y : E.cofShape → ℤ} {p : Primes} {n : ℕ}
    {S : Finset Primes}

lemma Calibrated.neg {a : E.cofShape → ℂ} (h : E.Calibrated y n S a) :
    E.Calibrated y n S (-a) := by
  unfold Calibrated
  rw [← neg_one_smul ℂ a, brace_smul_right, neg_one_mul, norm_neg]
  exact h

lemma gear_eq_shift (E : EC ℚ) {χ : Γ →* ℤ_[p]}
    (hc : ∀ g, χ g = ((cyc ℚ p g).val)^n) :
    E.gear p χ = (E.cof.shift n).act p := by
  apply MonoidHom.ext; intro g
  erw [gear_apply, Coeff.shift_act, hc]
  rfl

lemma gear_eq_shiftQ (E : EC ℚ) {χ : Γ →* ℚ_[p]}
    (hc : ∀ g, χ g = ((cyc ℚ p g).val : ℚ_[p])^n) :
    E.gear p χ = (E.cof.shift n).actQ p := by
  apply MonoidHom.ext; intro g
  erw [gear_apply, Coeff.actQ_apply, Coeff.shift_act, hc]
  ext
  simp

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
