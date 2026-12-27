module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Primes
public import Mathlib.NumberTheory.Padics.PadicNumbers

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

/-- A rational scalar matching prescribed norms at all finite places. -/
theorem exists_rat_prescribe_norm (x : ∀ p : Nat.Primes, ℚ_[p]ˣ)
    (h : Set.Finite {p : Nat.Primes | ‖(x p : ℚ_[p])‖ ≠ 1}) :
    ∃ a : ℚˣ, ∀ p : Nat.Primes, ‖algebraMap ℚ ℚ_[p] a‖ = ‖(x p : ℚ_[p])‖ := by
  let n (p : Nat.Primes) := (x p : ℚ_[p]).valuation
  refine ⟨Units.mk0 (∏ p ∈ h.toFinset, (p.val : ℚ) ^ n p) ?_, ?_⟩
  · refine Finset.prod_ne_zero_iff.mpr (fun p _ => zpow_ne_zero _ ?_)
    exact_mod_cast p.property.ne_zero
  intro p
  have e : ‖(p.val : ℚ_[p])‖ ^ n p = ‖(x p : ℚ_[p])‖ := by
    rw [Padic.norm_p, Padic.norm_eq_zpow_neg_valuation (x p).ne_zero, zpow_neg, inv_zpow]
  simp only [Units.val_mk0,map_prod,map_zpow₀,map_natCast,norm_prod,norm_zpow]
  refine (Finset.prod_eq_single p ?_ ?_).trans e
  · intro q _ hq
    have cp : p.val.Coprime q.val := p.property.coprime_iff_not_dvd.mpr
      (by rw [Nat.prime_dvd_prime_iff_eq p.property q.property]; exact fun t => hq (Subtype.ext t.symm))
    rw [Padic.norm_natCast_eq_one_iff.mpr cp, one_zpow]
  · intro hp
    rw [e]
    simpa using hp

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
