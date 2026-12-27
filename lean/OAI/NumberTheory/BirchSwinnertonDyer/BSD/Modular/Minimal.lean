module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Strong

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Match

/-!
# Level minimality

The converse minimality accompanying strong modularity.
The proof uses the very same matching argument: instead of feeding in
a form coming from weak modularity we start with any form.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular

open Common Filter UpperHalfPlane CongruenceSubgroup

/-- Any nonzero cusp form of positive level with E's Hecke recurrences at almost all primes
has level divisible by E's conductor. -/
public theorem conductor_dvd {N : ℕ} {f : ℍ → ℂ} {u : ℕ → ℂ} (E : EC ℚ)
    (hN : 0 < N) (hf : IsCuspForm (Gamma0 N) 2 f) (hu : QSeries 1 f u) (hne : u ≠ 0)
    (hrec : ∀ᶠ q : Nat.Primes in cofinite, ∀ n : ℕ,
      u (q * n) = (E.ap q : ℂ) * u n - (if (q : ℕ) ∣ n then (q : ℕ) * u (n/q) else 0)) :
    E.conductor ∣ N := by
  exact conductor_dvd_aux E hN hf hu hne hrec

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular
