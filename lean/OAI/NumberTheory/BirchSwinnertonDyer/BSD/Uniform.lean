module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Monodromy
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.MonodromyImpl

/-!
# Uniform monodromy and wild ramification kernel

Consequences of ℓ-independence of inertia fixed dimension over every
open subgroup.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open Common
variable {F : Type} [NontriviallyNormedField F] [LocalFld F]

variable (V : ∀ ℓ : Nat.Primes, CRep ℚ_[ℓ.val] (GalAbs F))
    [∀ ℓ, FiniteDimensional ℚ_[ℓ.val] (V ℓ)] [∀ ℓ, T2Space (V ℓ)]
    [∀ ℓ, ContinuousSMul ℚ_[ℓ.val] (V ℓ)]
    (h : ∀ S : Subgroup (GalAbs F), IsOpen (S : Set (GalAbs F)) →
      ∀ ℓ ℓ' : Nat.Primes, (ℓ.val : LocalRes F) ≠ 0 → (ℓ'.val : LocalRes F) ≠ 0 →
        Module.finrank ℚ_[ℓ.val]
          ((V ℓ).ρ.pull (S ⊓ localInertia F).subtype).invariants =
        Module.finrank ℚ_[ℓ'.val]
          ((V ℓ').ρ.pull (S ⊓ localInertia F).subtype).invariants)

include h

theorem uniform_monodromy :
    ∃ S : Subgroup (GalAbs F), IsOpen (S : Set (GalAbs F)) ∧ S.Normal ∧
      ∀ ℓ : Nat.Primes, (ℓ.val : LocalRes F) ≠ 0 →
        ∀ g ∈ S ⊓ localInertia F, IsNilpotent ((V ℓ).ρ g - 1) := by
  exact uniform_monodromy' V h

theorem wild_independent {ℓ ℓ' : Nat.Primes}
    (p : (ℓ.val : LocalRes F) ≠ 0) (q : (ℓ'.val : LocalRes F) ≠ 0)
    {g} (w : g ∈ localWild F) : (V ℓ).ρ g = 1 ↔ (V ℓ').ρ g = 1 := by
  exact wild_independent' V h p q w

end OAI.NumberTheory.BirchSwinnertonDyer.BSD
