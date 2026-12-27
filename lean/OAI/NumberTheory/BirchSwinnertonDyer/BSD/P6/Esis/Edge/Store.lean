module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge.BettiHinge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge.Coin

/-!
# Abstract admissible forms
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge

open CategoryTheory BSD.Common BSD.Plate
open scoped BSD.Common.Analytic Real
open Sing

/-- System of admissible forms, modeling maps from a Tate realization into
cohomology. Off-diagonal operators allowed in the lifting condition. -/
structure Store where
  ok (X : QP ℚ) (n : ℕ) : Submodule ℚ (X.scene here).Form
  good : ∀ {X n α}, α ∈ ok X n → ∀ x, (X.scene here).Good α x
  analytic : ∀ {X n α}, α ∈ ok X n →
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
      {f : E → X.pt here} {x : E}, (Salon E).HolAt (X.scene here) f x →
        DifferentiableAt (F := Blade E) ℂ ((Salon E).pull (X.scene here).toStage f α : E → Blade E) x
  mul : ∀ {X i j α β}, α ∈ ok X i → β ∈ ok X j → α*β ∈ ok X (i+j)
  one : ∀ X, 1 ∈ ok X 0
  pull : ∀ {X Y} (f : X ⟶ Y) {n α}, α ∈ ok Y n → aPull f α ∈ ok X n
  unit : ∀ X u, dlog X u ∈ ok X 1
  lift : ∀ {X U : QP ℚ} (i : U ⟶ X)
      {G : Type} [Group G] [Fintype G] (χ : G →* ℤˣ)
      (p : G → (X ⟶ X)) (q : G → (U ⟶ U)),
    BettiHinge i χ p q →
    ∀ {n α}, α ∈ ok U n → ∃ β ∈ ok X n, aPull i β = tilt χ (fun g => aPull (q g) α)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge
