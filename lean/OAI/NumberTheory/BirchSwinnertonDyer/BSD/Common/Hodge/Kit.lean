module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Air
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BKTate

/-!
# Elliptic local systems: the compatibility package

A convenient interface describing the local behaviour of elliptic Tate
representations concurrently over all coefficient primes ℓ. The
crystalline WD realization needed here uses just the potentially
*crystalline* part (`Air`); it has dimension two in the potentially good
case, one in the potentially toric case.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge

open CategoryTheory Module Topology Filter

variable (p : Nat.Primes)

/-- Line with integral (i.e., sign) character. -/
abbrev signLine (χ : Gp p →ₜ* ℤ) (ℓ : Nat.Primes) : CRep ℚ_[ℓ] (Gp p) :=
  CRep.line
    { toFun := fun g => (χ g : ℚ_[ℓ])
      map_one' := by simp
      map_mul' := by intros; simp
      continuous_toFun := by fun_prop }

lemma signLine_ρ (χ : Gp p →ₜ* ℤ) (ℓ : Nat.Primes) (g) (x : ℚ_[ℓ]) :
    (signLine p χ ℓ).ρ g x = (χ g : ℚ_[ℓ]) * x := rfl

variable (V : ∀ ℓ : Nat.Primes, CRep ℚ_[ℓ] (Gp p))

/-- Potentially toric case. -/
structure ToricCase (χ : Gp p →ₜ* ℤ) : Prop where
  dim : finrank (Snow p) (Air p (V p)) = 1
  seq (ℓ : Nat.Primes) :
    ∃ (i : (signLine p χ ℓ).tateTwist ℓ 1 ⟶ V ℓ) (f : V ℓ ⟶ signLine p χ ℓ),
      Function.Injective i.hom ∧ Function.Exact i.hom f.hom ∧ Function.Surjective f.hom ∧
      (ℓ ≠ p → ∀ x, (∀ᶠ g : localInertia ℚ_[p] in 𝓝 1, (V ℓ).ρ g x = x) → f.hom x = 0)

variable [∀ ℓ : Nat.Primes, Module.Finite ℚ_[ℓ] (V ℓ)]

/-- Potentially good case. -/
structure PGCase : Prop where
  pcris : IsPCris p (V p)
  smooth (ℓ : Nat.Primes) (hne : ℓ ≠ p) :
    ∀ᶠ g : localInertia ℚ_[p] in 𝓝 1, (V ℓ).ρ g = 1
  det (w : WeilP p) :
    LinearMap.det (Air.weil p (V p) w) = (p : Snow p)^w.deg
  trace (w : WeilP p) :
    ∃ a : ℚ, LinearMap.trace _ _ (Air.weil p (V p) w) = (a : Snow p) ∧
      (∀ ℓ, ℓ ≠ p → LinearMap.trace _ _ ((V ℓ).ρ w.gal) = (a : ℚ_[ℓ])) ∧
      (0 < w.deg → (∃ b : ℤ, (b : ℚ) = a) ∧ a^2 ≤ 4 * (p : ℚ)^w.deg)

/-- Local compatibility package used for elliptic curves. -/
structure EllKit : Prop where
  dim (ℓ : Nat.Primes) : finrank ℚ_[ℓ] (V ℓ) = 2
  det (ℓ : Nat.Primes) (g : Gp p) :
    LinearMap.det ((V ℓ).ρ g) = tateChar ℚ_[p] ℓ ℚ_[ℓ] 1 g
  cases : PGCase p V ∨ ∃ χ, ToricCase p V χ

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge
