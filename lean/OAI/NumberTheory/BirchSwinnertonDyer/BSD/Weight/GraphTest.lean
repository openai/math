module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.GraphTrack
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Act

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight
open Plate CategoryTheory

public section

variable {B D : QP K}

/-- Fixed-point identity for all coats over D and lifts of the step on B. -/
@[expose] def ScalarTest (ℓ q : ℕ) [Fact ℓ.Prime]
    {σ : K →+* K} (sB : Step B.space σ) {I : Type} [Fintype I]
    (b : I → B.space.pt (.id K)) (d : D ⟶ B) : Prop :=
  ∀ ⦃E : QP K⦄ (v : E ⟶ D), IsCoat ℓ v → ∀ (t : Step E.space σ),
    t.Over sB (v ≫ d).hom →
    q * χ ℓ E t = ∑ i, (Nat.card {e : E.space.pt (.id K) //
      d.hom.app _ (v.hom.app _ e) = b i ∧ t.run e = e} : ℚ_[ℓ])

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight
