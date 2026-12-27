module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Family
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Mint
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Cant.Peak


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim

open Nat (Primes)
open Brand

/-- Primitive determinant, branch by branch and without denominator loss. -/
theorem exists_unit_ledger (p : Primes) (hp : p.val ≠ 2) (τ : Branch p) :
    ∃ y D b z h,
      (Star.E 1).Ledger {⟨2, Nat.prime_two⟩, p} τ y D b z h ∧ IsUnit b ∧ IsUnit h := by
  exact Cant.peak hp τ

/-- Horizontal primitivity for the reference curve. -/
theorem mint : (Star.E 1).Mint := by
  have : ∀ᶠ p : Primes in Filter.cofinite, p ≠ ⟨2, Nat.prime_two⟩ :=
    Filter.eventually_cofinite_ne _
  filter_upwards [this] with p hp τ
  obtain ⟨y, D, b, z, h, H, hb, hh⟩ := exists_unit_ledger p (fun e => hp (Subtype.ext e)) τ
  exact ⟨_, y, D, b, z, h, H, (associated_one_iff_isUnit.mpr (hb.map _)).trans
    (associated_one_iff_isUnit.mpr hh).symm⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim
