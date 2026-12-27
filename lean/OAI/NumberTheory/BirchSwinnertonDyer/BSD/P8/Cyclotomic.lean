module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Length.Claim
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Theorem

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Length.Quay


public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8

open Common P6 Patch Brand Length
open Nat (Primes)
open scoped PowerSeries.WithPiTopology

/-- Given the determinant result on a curve (for any internal
Kato cocycle), we can upgrade to the claim by also using it
on all isogenous curves. -/
theorem carry {E : EC ℚ} {p : Primes} {S : Finset Primes} {τ : Branch p}
    {y b z} (h : E.Kato S τ y b z) (hb : Backed h) : Claim h := by
  exact claim_of_credit h hb (quay h fun _ {_ _ _} h' _ => h'.determinant)

/-- For any elliptic curve/Q, prime p and cyclotomic branch:

* there are eligible supports and vane vectors (primitive homology,
  complex conjugation eigenvalue matching the sign);
* for every such choice there are Kato cocycles (characterized
  intrinsically using explicit reciprocity);
* they are unique modulo the real boundary after inverting p
  (and accounting for the denominator);
* **each** satisfies both the integral determinant and length assertions
  (see `Claim`).

No two-primary exclusion on determinants; for lengths, height-one
localizations away from two. -/
theorem cyclotomic_main (E : EC ℚ) (p : Primes) (τ : Branch p) :
    (∃ S, E.Eligible p S) ∧
    (∃ y, E.Vane (sign τ) y) ∧
    (∀ S y, E.Eligible p S → E.Vane (sign τ) y → ∃ b z, E.Kato S τ y b z) ∧
    (∀ S y a z b w, E.Kato S τ y a z → E.Kato S τ y b w →
      ∃ c : ℤ_[p], c ≠ 0 ∧ ∃ r : Λ p,
        algebraMap _ (Λ p) (c * b) • z =
          algebraMap _ (Λ p) (c * a) • w + r • E.mast y τ) ∧
    (∀ S y b z (h : E.Kato S τ y b z), Claim h) := by
  refine ⟨E.exists_eligible p, E.exists_vane (sign_cases τ),
    fun _ _ => EC.exists_kato, fun _ _ _ _ _ _ => EC.Kato.unique, ?_⟩
  intro S y b z h
  exact carry h (fun _ => h.determinant)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8
