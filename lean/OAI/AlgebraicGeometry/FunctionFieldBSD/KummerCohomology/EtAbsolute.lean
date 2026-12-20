module

public import OAI.NumberTheory.Transcendence.Deep.Et.Adic
public import OAI.NumberTheory.Transcendence.Deep.Et.SchPairDescent

/-!
# Wrappers for untwisted pullback on schemes
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Mu

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Function

variable {X Y Z : Scheme.{0}} (ℓ : ℕ) [Fact ℓ.Prime] (i : ℤ)

lemma etZ_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    Et.pullZ ℓ i (f ≫ g) = Et.pullZ ℓ i f ∘ₗ Et.pullZ ℓ i g := by simp

lemma etQ_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    Et.pullQ ℓ i (f ≫ g) = Et.pullQ ℓ i f ∘ₗ Et.pullQ ℓ i g := by simp

variable (p : ℕ) [Fact p.Prime] (h : (p : Γ(X, ⊤)) = 0) (n : ℕ)

lemma etTower_absolute :
    Et.pullTower ℓ i (X.iterateFrobenius p h n) = .id _ := by
  ext m x
  change Et.pullH _ _ i x = x
  rw [Et.pullH_iterateFrobenius]
  rfl

lemma etZ_absolute :
    Et.pullZ ℓ i (X.iterateFrobenius p h n) = LinearMap.id := by
  rw [Et.pullZ, etTower_absolute, Deep.ATower.Hom.id_lim]

lemma etQ_absolute :
    Et.pullQ ℓ i (X.iterateFrobenius p h n) = LinearMap.id := by
  rw [Et.pullQ, etTower_absolute, Deep.ATower.Hom.id_rat]

end OAI.AlgebraicGeometry.FunctionFieldBSD.Mu
