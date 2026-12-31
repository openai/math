module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.RAdic
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.EtaleLaws
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Concrete

/-! # Rational étale cohomology as an `HTheory` -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.RAdic

open CategoryTheory NumberTheory.Langlands.AG Space

/-- A system of Chern classes. For our purposes its value only matters on schemes. -/
abbrev Chern (K : Type) [Field K] (ℓ : ℕ) [Fact ℓ.Prime] :=
  ∀ X : Over (spec K), Pic X.left →+ alg etale ℓ X.left 2

variable {K : Type} [Field K] {ℓ : ℕ} [Fact ℓ.Prime]

@[instance_reducible]
def theory (c : Chern K ℓ) : HTheory K ℚ_[ℓ] where
  H X := alg etale ℓ X.left
  pull f := pull etale ℓ f.left
  pull_id _ := pull_id etale ℓ
  pull_comp _ _ := pull_comp etale ℓ _ _
  c := c

/-- Interface to diagonal theory.
Closure by any choice of compatible primitive roots to normalize the first Chern class. -/
class ExistsLaws : Prop where
  laws {K : Type} [Field K] [IsAlgClosed K] {ℓ : ℕ} [Fact ℓ.Prime]
      (h : (ℓ : K) ≠ 0) :
    ∃ c : Chern K ℓ, (theory c).EtaleLaws

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.RAdic
