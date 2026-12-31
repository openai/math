module

public import OAI.AlgebraicGeometry.Langlands.Betti.Z.API
public import OAI.AlgebraicGeometry.Langlands.Betti.Bt
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Chern
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.TheoryScale

/-!
# Étale input to the seal construction
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Betti.Bt

open EtaleTheory HTheory CategoryTheory NumberTheory.Langlands.AG Space

variable [Concrete] {ℓ : ℕ} [Fact ℓ.Prime] [Algebra ℚ_[ℓ] ℂ]

abbrev adic (w : Mu.Wheel (spec ℂ) ℓ) :=
  (RAdic.theory (RAdic.chern w)).baseChange ℂ

/-- Contact of étale with Betti. -/
structure Contact {w : Mu.Wheel (spec ℂ) ℓ} (η : Z.Map (adic w) theory) : Prop where
  natural : Z.Natural η
  anti {X Y} (hx : SP X) (hy : SP Y) {f} (e : AntiOver X Y f)
      {i} (x : (adic w).H Y i) :
    η hx i (((RAdic.pull etale ℓ f).baseChange ℂ) i x) = antiPull f e i (η hy i x)
  proj (hp : SP (proj ℂ 2)) : η hp 2 ≠ 0

end OAI.AlgebraicGeometry.Langlands.Betti.Bt
