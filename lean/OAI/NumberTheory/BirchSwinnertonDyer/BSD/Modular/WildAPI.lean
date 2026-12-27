module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.CoeffDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Operators
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Wild.WildImpl

/-! # Matching the wild conductor contribution -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular

open Common Auto Filter UpperHalfPlane CongruenceSubgroup
open scoped ModularForm

theorem wild_match (E : EC ℚ) (q : Nat.Primes)
    {N : ℕ} [NeZero N] {f : ℍ → ℂ} {a : ℕ → ℂ}
    (hf : IsCuspForm (Gamma0 N) 2 f) (ha : QSeries 1 f a) (h1 : a 1 = 1)
    (hrec : ∀ᶠ l : Nat.Primes in cofinite, ∀ n : ℕ,
      a (l * n) = (E.ap l : ℂ) * a n -
        (if l.val ∣ n then l.val * a (n/l) else 0))
    (hl : 2 < N.factorization q →
      ∑ i : ZMod q, f ∣[(2:ℤ)] GQ.lower (i.val * ((N / q : ℕ) : ℚ)) = 0) :
    max 2 (N.factorization q : ℝ) = 2 + E.swan q := by
  exact Wild.wild_match E q hf ha h1 hrec hl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular
