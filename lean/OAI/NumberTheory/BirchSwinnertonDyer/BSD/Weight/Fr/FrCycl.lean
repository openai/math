module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Fr
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cycl
import OAI.NumberTheory.BirchSwinnertonDyer.Frobenius

/-!
Arithmetic Frobenius gives cyclotomic value `q`.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common BSD.Plate

namespace BSD.Weight.Fr

variable (f : Fr) {ℓ : ℕ} [Fact ℓ.Prime]

theorem cycl_z (h : ℓ ≠ f.p) : (cycl ℤ_[ℓ] f.g).val = f.q := by
  have h' : f.v.p ≠ (⟨ℓ, Fact.out⟩ : Nat.Primes) := fun e => h (congrArg Subtype.val e.symm)
  rw [cycl_padicInt, g, map_pow, Units.val_pow_eq_pow_val, cyc_arithFrob _ h', ← Nat.cast_pow,
    f.q_eq]

theorem cycl_q (h : ℓ ≠ f.p) : (cycl ℚ_[ℓ] f.g).val = f.q := by
  rw [← map_cycl (algebraMap ℤ_[ℓ] ℚ_[ℓ]), f.cycl_z h, map_natCast]

theorem cycl_m (h : ℓ ≠ f.p) (n : ℕ) : (cycl (ZMod (ℓ^n)) f.g).val = f.q := by
  rw [← map_cycl (PadicInt.toZModPow (p := ℓ) n), f.cycl_z h, map_natCast]

end BSD.Weight.Fr

end OAI.NumberTheory.BirchSwinnertonDyer
