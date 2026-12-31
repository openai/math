module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Bin
public import OAI.NumberTheory.Langlands.PlacesFrobenius
public import OAI.NumberTheory.Langlands.Place.Weight
public import OAI.NumberTheory.Langlands.GField.Restrict

/-!
# The elementary crossing and PNT inputs
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First
open Filter Digit

/-- Backward crossing at unramified primes. -/
def Flashes (o : OrdFrame) (T : PlaceTower) : Prop :=
  ∀ ⦃F n⦄ (h : F ≤ T.K n), ∀ᶠ p in cofinite, ∀ v : AbovePrime (T.K n) p,
    ∀ (g : F.G) (x y a b : ℝ), y-x ≤ logP p → 0 ≤ a → a ≤ b →
      ∀ H, H < (b-a)*Real.exp x*(logP p / p.val) →
        Sees o (through T h v) (.colored x y {g} a)
          (.colored (x-logP p) (y-logP p) {g * (GField.res h (v.val.arFrob ℚ))⁻¹} b) H

/-- A finite witness for fixed-field Chebotarev, on interior intervals. -/
def Rich (T : PlaceTower) : Prop :=
  ∀ ⦃F n⦄ (h : F ≤ T.K n), ∀ ⦃α β : ℝ⦄, α < β →
    ∀ ⦃r : ℝ⦄, r < (β - α) / F.d →
    ∀ᶠ x in atTop, ∀ g : F.G, ∃ s : Finset (FinPlace (T.K n)),
      (∀ v ∈ s, x+α ≤ logP v.p ∧ logP v.p ≤ x+β ∧ GField.res h (v.arFrob ℚ) = g) ∧
      r ≤ ∑ v ∈ s, v.toPlace.weight * (logP v.p / v.p.val)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
