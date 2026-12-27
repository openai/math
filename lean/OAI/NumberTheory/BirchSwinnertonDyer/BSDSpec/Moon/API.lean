module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.Definitions
public import Mathlib.FieldTheory.IntermediateField.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.Log.Log
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.Log.Moment

/-!
# Euler products over closed points: the formal analytic argument

Shrinking, independence, and the contribution of the top factor.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory

namespace BSDSpec.Moon

variable {X B : Scheme.{0}} [FiniteTypeZ X] [FiniteTypeZ B]

lemma dim_open [IrreducibleSpace X] [Nonempty B]
    (j : B ⟶ X) [IsOpenImmersion j] :
    dim B = dim X := by
  exact Log.dim_open j

lemma shrink_orders [IrreducibleSpace X] [Nonempty B]
    (j : B ⟶ X) [IsOpenImmersion j] {Λ : Factors X} {w : ℕ}
    (h : Tame Λ ((w : ℝ)/2)) (m : ℂ → ℕ) :
    HasOrders (Λ ∘ CP.map j) w m ↔ HasOrders Λ w m := by
  exact Log.shrink_orders j h m

theorem independence : Independence := by
  exact Log.independence

variable {d : ℕ} {g : X ⟶ B} {Λ : Factors X} {M : ℕ → Factors B} {w : ℕ}

/-- Only the top factor matters for the poles. -/
theorem Pushes.orders (h : Pushes d g Λ M)
    (hd : dim X = d + dim B)
    (hΛ : Tame Λ ((w : ℝ)/2))
    (hlo : Lower w d M)
    (htop : Tame (M (2*d)) (↑(w+2*d : ℕ) / 2))
    {m : ℂ → ℕ} (hm : HasOrders (M (2*d)) (w+2*d) m) :
    HasOrders Λ w m := by
  exact Log.orders h hd hΛ hlo htop hm

/-- Top polynomials descend to E. -/
theorem Pushes.top_moment (h : Pushes d g Λ M)
    (hlo : Lower w d M) {E : IntermediateField ℚ ℂ}
    (hE : ∀ x : CP X, ∀ n : ℕ, ((Λ x).map (· ^ n)).sum ∈ E)
    (y : CP B)
    (hy : ∀ z ∈ M (2*d) y, ∀ σ : ℂ →+* ℂ,
      ‖σ z‖ = (y.q : ℝ) ^ ((↑(w+2*d : ℕ) : ℝ) / 2))
    (n : ℕ) :
    ((M (2*d) y).map (· ^ n)).sum ∈ E := by
  exact Log.top_moment h hlo hE y hy n

end BSDSpec.Moon

end OAI.NumberTheory.BirchSwinnertonDyer
