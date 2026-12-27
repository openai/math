module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Seed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BKTate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Factors
import OAI.NumberTheory.BirchSwinnertonDyer.Frobenius

/-!
# Local character data
-/

public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

namespace Common

variable {p ℓ : Nat.Primes} (hne : ℓ ≠ p)
include hne

lemma tateChar_inertia {g : GalAbs ℚ_[p]} (hg : g ∈ localInertia ℚ_[p]) (n : ℤ) :
    tateChar ℚ_[p] ℓ ℚ_[ℓ] n g = 1 := by
  have hc := cyc_inertia (ratPlace p) hne.symm ⟨g,hg,rfl⟩
  have hc' : cyc ℚ_[p] ℓ g = 1 := (cyc_loc _ _ _).symm.trans hc
  rw [tateChar_apply, hc', one_zpow, Units.val_one, map_one]

lemma tateChar_frob (n : ℤ) :
    tateChar ℚ_[p] ℓ ℚ_[ℓ] n (localFrob ℚ_[p]) = (p : ℚ_[ℓ]) ^ n := by
  have hp : (p : ℚ_[ℓ]) ≠ 0 := by exact_mod_cast p.prop.ne_zero
  have hc : (cyc ℚ_[p] ℓ (localFrob ℚ_[p]) : ℤ_[ℓ]) = p :=
    (congrArg Units.val (cyc_loc (ratPlace p) ℓ (localFrob ℚ_[p])).symm).trans
      (cyc_arithFrob (ratPlace p) hne.symm)
  induction n using Int.induction_on with
  | zero => rw [tateChar_zero, zpow_zero]
  | succ i ih =>
    rw [tateChar_add, ih, tateChar_one, hc, map_natCast, zpow_add_one₀ hp]
  | pred i ih =>
    apply mul_right_cancel₀ hp
    rw [← zpow_add_one₀ hp, sub_add_cancel, ← ih]
    nth_rw 2 [← sub_add_cancel (- (i:ℤ)) 1]
    rw [tateChar_add, tateChar_one, hc, map_natCast]

end Common

namespace P6.SampleSeed

open Module Common

/-- A local format for a line. -/
structure Signed (Y : SampleSeed) (p : Nat.Primes) (χ : GalAbs ℚ_[p] →ₜ* ℤ) : Prop where
  dim (ℓ : Nat.Primes) : finrank ℚ_[ℓ] (Y.coeff.atPrime p ℓ).V = 1
  act (ℓ : Nat.Primes) (g : GalAbs ℚ_[p]) (x) :
    (Y.coeff.atPrime p ℓ).V.ρ g x =
      (tateChar ℚ_[p] ℓ ℚ_[ℓ] 1 g * (χ g : ℚ_[ℓ])) • x

open Polynomial in
lemma charpoly_scalar {k M : Type*} [Field k] [CharZero k]
    [AddCommGroup M] [Module k M] [Module.Finite k M]
    (h : finrank k M = 1) (a : k) :
    (a • (1 : End k M)).charpoly = X - C a := by
  apply Polynomial.funext
  intro x
  rw [LinearMap.eval_charpoly, Algebra.algebraMap_eq_smul_one, ← sub_smul,
    LinearMap.det_smul, map_one, h, pow_one, mul_one, eval_sub, eval_C, eval_X]

end P6.SampleSeed
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
