module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.StatementsRecoveryTarget

/-!
# The finite trace test
-/

set_option autoImplicit false

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery

noncomputable def width (g N : ℕ) : ℝ :=
  let d := (2 : ℝ) ^ (8 * g ^ 2 + 1)
  (d * (Real.log (d * N) + 2)) ^ 2

/-- Traces at the indicated primes determine, and are determined by,
the isogeny class over ℚ. Here T and U are abelian varieties with data
as in `Target`. -/
def PrimeTest : Prop :=
  ∀ (T U : Target) (g N : ℕ), T.g ≤ g → U.g ≤ g →
    T.Bound N → U.Bound N →
    (T.A.Isogenous U.A ↔
      ∀ p : ℕ, p.Prime → ¬ p ∣ N → p ≠ 2 →
        p ≤ width g N → T.t p 1 = U.t p 1)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery
