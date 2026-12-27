module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CycloDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Conj

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

@[simp] theorem cycMod_qbarConj (n : ℕ) [NeZero n] : cycMod ℚ n qbarConj = -1 := by
  cases n with
  | zero => exact False.elim (NeZero.ne 0 rfl)
  | succ n =>
    obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure ℚ) (n+1)
    apply Units.ext
    change _ = -1
    rw [cycMod_unique _ hζ, ZMod.val_neg_one]
    have inj : Function.Injective qbarComplex := qbarComplex.injective
    apply inj
    rw [qbarComplex_qbarConj, map_pow]
    have h := hζ.map_of_injective inj
    rw [← Complex.inv_eq_conj (h.norm'_eq_one (Nat.succ_ne_zero n))]
    apply inv_eq_of_mul_eq_one_left
    rw [← pow_succ, h.pow_eq_one]

@[simp] theorem cyc_qbarConj (p : Nat.Primes) : cyc ℚ p qbarConj = -1 := by
  apply Units.ext
  apply PadicInt.ext_of_toZModPow.mp
  intro i
  simp [cyc_toZModPow]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
