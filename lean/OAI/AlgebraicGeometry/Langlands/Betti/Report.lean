module

public import OAI.AlgebraicGeometry.Langlands.Betti.Bt
public import OAI.AlgebraicGeometry.Langlands.Betti.Form.Decomposition
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Cohomology

/-!
# Comparison with algebraic de Rham
-/

@[expose] public section
namespace OAI.AlgebraicGeometry.Langlands.Betti
open EtaleTheory HTheory CategoryTheory NumberTheory.Langlands.AG Space

/-- Hodge decomposition (in the smooth form model) on smooth proper
varieties, and comparison with algebraic de Rham. -/
structure Report : Prop where
  finite {X} (hx : SP X) (i : ℕ) : Module.Finite ℂ (Bt X i)
  decomposition {X} (hx : SP X) : Form.Decomposition (An X)
  comparison : ∃ f : ∀ ⦃X : Over (spec ℂ)⦄, SP X → (DR.alg X).Hom (Bt X),
    (∀ ⦃X⦄ (hx : SP X) (i), Function.Bijective (f hx i)) ∧
    (∀ ⦃X⦄ (hx : SP X) (i p x), f hx i x ∈ Bt.fil X i p ↔ x ∈ DR.Fil X i p) ∧
    ∀ ⦃X Y⦄ (hx : SP X) (hy : SP Y) (g : X ⟶ Y) (i x),
      f hx i (DR.pullAlg g i x) = Bt.pull g i (f hy i x)

end OAI.AlgebraicGeometry.Langlands.Betti
