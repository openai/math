module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.TateCoeff
public import Mathlib.RepresentationTheory.Semisimple

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Faltings.Lift

/-!
# Faltings: the characteristic zero result for large primes

See also `GS.residual_faltings` for the characteristic p result.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter

namespace BSD.Common.GS

variable {K : Type} [Field K] [NumberField K] (A : GS K) [A.IsAV]

/-- The complexified action is faithful at every prime. -/
theorem actVpC_injective (p : Nat.Primes) [Algebra ℚ_[p] ℂ] :
    Function.Injective (A.actVpC p) := by
  exact Faltings.faithful A p

/-- Semisimplicity and the endomorphism theorem in characteristic zero for large primes. -/
theorem large_faltings :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ [Algebra ℚ_[p] ℂ],
      Representation.IsSemisimpleRepresentation (A.ρVC p) ∧
      ∀ f : Module.End ℂ (A.VpC p), (∀ σ x, f (A.ρVC p σ x) = A.ρVC p σ (f x)) →
        ∃ e, A.actVpC p e = f := by
  exact Faltings.large A

end BSD.Common.GS

end OAI.NumberTheory.BirchSwinnertonDyer
