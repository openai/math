module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Cohomology
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Frob
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Upper.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Upper weights: statement
-/

@[expose] public section

set_option autoImplicit false

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory NumberTheory.Langlands.AG Space Opposite

/-- Upper weights on a proper fiber, for geometric Frobenius. In a cartesian square

    P ----> X
    |       |
    v       v
    Ω ----> Y

over a q-rational point, `g` on P is the base change automorphism induced
by geometric Frobenius x ↦ x^(1/q) on Ω, q = p^n. -/
class UpperWeights [Cohomology] : Prop where
  bound {Ω : Type} [Field Ω] [IsAlgClosed Ω]
      (ℓ : ℕ) [Fact ℓ.Prime] [NeZero (ℓ : Ω)] (ι : ℚ_[ℓ] →+* ℂ)
      {p : ℕ} [Fact p.Prime] [CharP Ω p] {n : ℕ} (hn : 0 < n)
      {X Y P : Space ℤ} [IsScheme Y]
      {f : X ⟶ Y} (hf : Proper f) {y : spec Ω ⟶ Y} (hy : GFFixed p n y)
      {a : P ⟶ X} {b : P ⟶ spec Ω} (sq : IsPullback a b f y)
      (g : P ⟶ P) (ha : g ≫ a = a) (hb : g ≫ b = b ≫ spGF Ω p n) (i : ℕ) :
      FiniteDimensional ℚ_[ℓ] ((H ℓ i).obj (op P)) ∧
      ∀ z ∈ Upper.spectrum ι (((H ℓ i).map g.op).hom),
        ‖z‖ ≤ ((p : ℝ)^n) ^ ((i : ℝ) / 2)

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
