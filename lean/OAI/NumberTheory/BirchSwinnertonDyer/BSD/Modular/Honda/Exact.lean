module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Honda.Arithmetic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Honda.ExactProof

/-! # Upgrade Honda congruences -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Honda

open UpperHalfPlane CongruenceSubgroup

/-- Divisibility of coefficients of a would-be Hecke relation implies the relation. -/
theorem precise {p : Nat.Primes} {N : ℕ} [NeZero N] {f : ℍ → ℂ} {a d : ℕ → ℂ}
    (h : ¬ p.val ∣ N) (hf : IsCuspForm (Gamma N) 2 f) (ha : QSeries 1 f a)
    (c : ℂ) (hd : ∀ n, d n =
      a (p*n) + p.val * (if p.val ∣ n then a (n/p) else 0) - c * a n)
    (hl : ∀ r n : ℕ, d (p.val^r*n) / p.val^r ∈ loc p) :
    ∀ n, d n = 0 := by
  exact preciseProof h hf ha c hd hl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Honda
