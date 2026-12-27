module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Category
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Linear.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CountCat.Proof.Abelian

/-! Idempotent completeness and splitting for counting categories. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

namespace BSD.P2.CountCat

theorem abelian_laws (σ : Count.Scale) :
    HasFiniteProducts (CountCat σ) ∧ HasKernels (CountCat σ) ∧ HasCokernels (CountCat σ) ∧
    IsNormalMonoCategory (CountCat σ) ∧ IsNormalEpiCategory (CountCat σ) := by
  exact Proof.abelian_laws σ

instance (σ : Count.Scale) : Abelian (CountCat σ) where
  has_finite_products := (abelian_laws σ).1
  has_kernels := (abelian_laws σ).2.1
  has_cokernels := (abelian_laws σ).2.2.1
  toIsNormalMonoCategory := (abelian_laws σ).2.2.2.1
  toIsNormalEpiCategory := (abelian_laws σ).2.2.2.2

theorem linear_rat (σ : Count.Scale) : Nonempty (Linear ℚ (CountCat σ)) := by
  exact Proof.linear_rat σ

instance (σ : Count.Scale) : Linear ℚ (CountCat σ) :=
  Classical.choice (linear_rat σ)

theorem split {σ : Count.Scale} {X Y : CountCat σ} (f : X ⟶ Y) :
    ∃ g, f ≫ g ≫ f = f := by
  exact Proof.split f

end BSD.P2.CountCat

end OAI.NumberTheory.BirchSwinnertonDyer
