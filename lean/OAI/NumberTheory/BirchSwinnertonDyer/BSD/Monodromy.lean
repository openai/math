module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RamificationLocal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Rep
public import OAI.NumberTheory.BirchSwinnertonDyer.Representation.Equiv
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.MonodromyImpl

/-!
# Local monodromy and uniform ramification

Used to bound highest breaks independently of ℓ.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Common

variable {F : Type} [NontriviallyNormedField F] [LocalFld F]

section

variable {ℓ : Nat.Primes} (V : CRep ℚ_[ℓ.val] (GalAbs F))
    [FiniteDimensional ℚ_[ℓ.val] V] [T2Space V] [ContinuousSMul ℚ_[ℓ.val] V]
    (hℓ : (ℓ.val : LocalRes F) ≠ 0)

include hℓ

/-- If an upper group in positive depth acts by unipotent operators
it actually acts trivially. -/
theorem positiveUpper_le_ker {r : ℝ} (hr : 0 < r)
    (h : ∀ g ∈ localUpper F r, IsNilpotent (V.ρ g - 1)) :
    localUpper F r ≤ V.ρ.ker := by
  exact positiveUpper_le_ker' V hℓ hr h

/-- After a finite extension, inertia is unipotent and its invariants
are cut out by one operator conjugated to its q-th power by Frobenius. -/
theorem potential_monodromy :
    ∃ S : Subgroup (GalAbs F), IsOpen (S : Set (GalAbs F)) ∧ S.Normal ∧
      ∀ (E : Type) [NontriviallyNormedField E] [LocalFld E]
        [NormedAlgebra F E] [FiniteDimensional F E]
        (i : AlgebraicClosure F →ₐ[F] AlgebraicClosure E),
        (GalAbs.restrict i).toMonoidHom.range ≤ S →
        let ρ := V.ρ.pull (GalAbs.restrict i).toMonoidHom
        (∀ g ∈ localInertia E, IsNilpotent (ρ g - 1)) ∧
        ∃ τ ∈ localInertia E,
          LinearMap.ker (ρ τ - 1) = (ρ.pull (localInertia E).subtype).invariants ∧
          ρ (localFrob E) * ρ τ = (ρ τ) ^ Nat.card (LocalRes E) * ρ (localFrob E) := by
  exact potential_monodromy' V hℓ

end

/-- Uniform bound from independence of inertia fixed dimension after
arbitrary finite extension. -/
theorem uniform_upper (V : ∀ ℓ : Nat.Primes, CRep ℚ_[ℓ.val] (GalAbs F))
    [∀ ℓ, FiniteDimensional ℚ_[ℓ.val] (V ℓ)] [∀ ℓ, T2Space (V ℓ)]
    [∀ ℓ, ContinuousSMul ℚ_[ℓ.val] (V ℓ)]
    (h : ∀ S : Subgroup (GalAbs F), IsOpen (S : Set (GalAbs F)) →
      ∀ ℓ ℓ' : Nat.Primes, (ℓ.val : LocalRes F) ≠ 0 → (ℓ'.val : LocalRes F) ≠ 0 →
        Module.finrank ℚ_[ℓ.val]
          ((V ℓ).ρ.pull (S ⊓ localInertia F).subtype).invariants =
        Module.finrank ℚ_[ℓ'.val]
          ((V ℓ').ρ.pull (S ⊓ localInertia F).subtype).invariants) :
    ∃ r : ℝ, ∀ ℓ : Nat.Primes, (ℓ.val : LocalRes F) ≠ 0 → localUpper F r ≤ (V ℓ).ρ.ker := by
  exact uniform_upper' V h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD
