module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Model
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Length.Tuned

/-!
Existence of relative models.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch

open Nat (Primes)

theorem exists_model {p : Primes} {R ι : Type} [CommRing R] [Algebra ℤ_[p] R]
    [TopologicalSpace R] [Tight R] [Fintype ι] [DecidableEq ι]
    {S : Finset Primes} {ρ : RepMat Γ ι R} (hp : p ∈ S) (h : Ready S ρ) :
    ∃ D, Model S ρ D := by
  exact Length.Tuning.existence h hp

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch
