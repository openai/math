module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery.Flood
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery.Unpeel.PeelImpl

/-!
# Peeling from a campaign
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery

open Stars Raw P2 P4 _root_.CategoryTheory CategoryTheory Limits SharedCat FM

open scoped NNReal
open Block.Menu
variable {C : Context} {B : Block C} {D : Sheet C} {F : Level} {M : FAb} {S : Horizon}
    {v : Place ℚ} {see : Sees (.glob S) F}

def Holds (v : Place ℚ) (z : Readings B D M see) {p} (s : Short (.glob S) p) (t : ℝ≥0) : Prop :=
  ∀ ⦃i j⦄, i ≠ j → ∀ γ, Regular (grow (B.le_widen D v (pair i j t)) (z i j γ s))

lemma peel (size : 4 ≤ B.J.card) (ρ : F.G → (M ⟶ M))
    (one : ρ 1 = 𝟙 M) (mul : ∀ γ η, ρ η ≫ ρ γ = ρ (η * γ))
    (z : Readings B D M see) (acc : Accord ρ z)
    (c : Campaign B D F v) (s : Short (.glob S) c.large)
    (w : Holds v z (s.of_le c.nest) c.h) (w' : Holds v z s c.k) :
    ∃ r : F.G → Thread D M,
      (∀ γ η, r (η*γ) = r γ + dye (ρ γ) (r η)) ∧
      ∃ u : ∀ i : B.J, Val D (B.vertex (n:=.laur v) i) M,
        (∀ i, Deep (-(c.h:ℝ)) (u i)) ∧
        ∀ ⦃i j⦄ (ij : i ≠ j) γ, send (Node.toLaur S v) (z i j γ c.beat.short) =
          tap _ (r γ) + (coeff (ρ γ) (step (tip ij) (u j)) - step (ltoe ..) (u i)) := by
  exact Unpeel.solution size ρ one mul z acc c s w w'

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery
