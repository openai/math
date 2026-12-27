module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Direct
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Est.BandProof


set_option autoImplicit false

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace

open scoped Abelian
open Sums

section
variable {ℓ : Nat.Primes} {Γ E : Type} [Algebra ℚ_[ℓ] ℂ]
  [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space Γ]
  [Field E] [NumberField E] {T : Template ℓ Γ E}

theorem Run.concentration (r : Run (standard ℚ) T) :
    Concentrates r.d T.weight T.Z := by
  exact Est.concentration r

theorem Run.rate (r : Run (standard ℚ) T) : Rate r.d T.weight 0 0 T.Z := by
  exact Est.rate r
end

theorem matrixGoal : MatrixGoal canonical := by
  intro ℓ Γ E _ _ _ _ _ _ _ _ T
  rw [canonical_rat]
  exact fun r => ⟨r.mild, r.concentration, r.rate⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace
