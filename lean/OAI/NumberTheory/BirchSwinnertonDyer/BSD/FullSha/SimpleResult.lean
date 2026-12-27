module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Surface
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.SelmerSha
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.SimpleResultImpl

/-!
# The obstruction for almost all ℓ

In the absolutely simple setup, for all but finitely many primes ℓ,
we can rule out some ℓ-power order in Sha.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha
open Filter

theorem simple_result (X : Surface) :
    ∀ᶠ ℓ : Nat.Primes in cofinite, ∃ n : ℕ, ¬ ∃ x : X.A.Sha, addOrderOf x = ℓ.val ^ n := by
  exact simple_result_impl X

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha
