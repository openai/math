module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FaltingsShort

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Faltings.Orbit

/-!
# Residual Faltings

See also `GS.large_faltings` for the analogous result in characteristic zero.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Filter

namespace BSD.Common.GS

/-- Semisimplicity (in projector form) and the endomorphism theorem for
the Galois action on p-torsion, for all sufficiently large p. -/
theorem residual_faltings {K : Type} [Field K] [NumberField K] (A : GS K) [A.IsAV] :
    ∀ᶠ p : Nat.Primes in cofinite,
      (∀ H : Submodule (ZMod p) (A.Short p), (∀ σ x, x ∈ H → A.ρₙ p σ x ∈ H) →
        ∃ e : End A, (∀ x, e.short p x ∈ H) ∧ (∀ x ∈ H, e.short p x = x)) ∧
      (∀ f : Module.End (ZMod p) (A.Short p), (∀ σ x, f (A.ρₙ p σ x) = A.ρₙ p σ (f x)) →
        ∃ e : End A, e.short p = f) := by
  exact Faltings.residual A

end BSD.Common.GS

end OAI.NumberTheory.BirchSwinnertonDyer
