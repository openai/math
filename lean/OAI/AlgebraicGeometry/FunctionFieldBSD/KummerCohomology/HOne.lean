module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.Strong
public import OAI.NumberTheory.Transcendence.Deep.Et.Adic

/-!
# H¹ fixed vanishing for smooth projective varieties
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Mu

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Function

open OAI.NumberTheory.Transcendence.PeriodRelations OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces Filter

/-- Vanishing of the fixed part in H¹ with ℤ_l and ℤ_l(1) coefficients. -/
class HOne : Prop where
  fixed {k : Type} [Field k] [IsAlgClosed k] [FFAlg k]
      (p : ℕ) [Fact p.Prime] [CharP k p]
      (X : SchFT k) [Smooth X.π] [IsProjective X.π]
      {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0) :
    ∀ᶠ n in highly, ∀ x : Et.cohomZ X.X ℓ 1,
      Et.pullZ ℓ 1 (motion p X n) x = x → x = 0
  fixed_mu {k : Type} [Field k] [IsAlgClosed k] [FFAlg k]
      (p : ℕ) [Fact p.Prime] [CharP k p]
      (X : SchFT k) [Smooth X.π] [IsProjective X.π]
      {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0) :
    ∀ᶠ n in highly, ∀ x : HZ ℓ X.X 1,
      pullZ ℓ 1 (motion p X n) x = x → x = 0

end OAI.AlgebraicGeometry.FunctionFieldBSD.Mu
