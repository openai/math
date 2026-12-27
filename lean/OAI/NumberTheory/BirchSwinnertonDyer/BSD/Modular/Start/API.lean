module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Start.Visible
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.LocalRep
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Seed.Visibility

/-! # Seed theorems -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Start

open Auto Filter UpperHalfPlane CongruenceSubgroup

variable {p : Nat.Primes} (X : Start p)

theorem weight_two {ρ : GRep Gℚ ℤ_[p]} (h : X.Restore ρ)
    (D : Finset Nat.Primes) {N : ℕ} [NeZero N] {f : ℍ → ℂ} {a : ℕ → ℤ}
    (hf : IsCuspForm (Gamma0 N) 2 f)
    (ha : QSeries 1 f (fun n => (a n : ℂ)))
    (a1 : a 1 = 1)
    (hat : ∀ᶠ q : Nat.Primes in cofinite,
      (a q : ℤ_[p]) = ρ.tr (Frob q) ∧
      ∀ n, a (q*n) + (q.val : ℤ) * (if q.val ∣ n then a (n/q) else 0) = a q * a n)
    (hau : ∀ q ∈ D, a q ≠ 0 ∧ ∀ n, a (q*n) = a q * a n) :
    ∃ K : Level, (∀ q ∈ D, iw q ≤ K q) ∧ X.Visible K ρ := by
  exact Seed.weight_two X h D hf ha a1 hat hau

theorem octahedral (h : p.val = 3) :
    ∃ ρ, X.Restore ρ ∧
      (∀ q ≠ p, ∀ i ∈ Iq q, X.r.loc q i = 1 → ρ.loc q i = 1) ∧
      ∃ K : Level,
        (∀ q ≠ p, X.r.UnramAt q → K q = ⊤) ∧
        (∀ q ≠ p, (X.r.loc q).Tame → LocalLevel.ball q 1 ≤ K q) ∧
        X.Visible K ρ := by
  exact Seed.octa X h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Start
