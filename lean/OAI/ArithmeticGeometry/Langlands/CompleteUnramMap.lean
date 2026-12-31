module

public import OAI.ArithmeticGeometry.Langlands.CompleteUnram
public import OAI.NumberTheory.Langlands.PeriodRings

/-!
# Completed unramified periods: map API
-/

@[expose] public section

set_option autoImplicit false

namespace OAI.ArithmeticGeometry.Langlands

open NumberTheory.Langlands

/-- For embedding the completed unramified field into BCris. -/
class CompleteUnramMap [PeriodRings] : Prop where
  exists_hom (p : ℕ) [Fact p.Prime] :
    ∃ i : completeUnram p →ₐ[ℚ_[p]] BCris p,
      (∀ g : Gp p, ∀ x, i (g • x) = g • i x) ∧
      (∀ g : Gp p, periodUnram.IsFrob g → ∀ x, BCris.phi p (i x) = i (g • x)) ∧
      (∀ x, algebraMap _ (BdR p) (i x) ∈ (algebraMap (BdRPlus p) _).range)

end OAI.ArithmeticGeometry.Langlands
