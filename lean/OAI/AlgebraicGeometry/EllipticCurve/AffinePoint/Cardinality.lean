module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point

/-!
# Counting nonsingular points of a Weierstrass curve

Over a finite field, each abscissa gives at most two nonsingular points.
Including the point at infinity gives a bound of $2q + 1$ over a field
with $q$ elements. The bound holds in every characteristic, even when
the discriminant is zero.
-/

public section

namespace OAI.AlgebraicGeometry.EllipticCurve.AffinePoint

open WeierstrassCurve WeierstrassCurve.Affine

variable {K : Type*} [Field K] [Finite K] (W : Affine K)

instance : Finite W.Point :=
  Finite.of_injective (β := Option {xy : K × K // W.Nonsingular xy.1 xy.2})
    _ (nonsingularPointEquiv W).injective

/-- An elementary upper bound from the quadratic equation for each ordinate. -/
theorem card_le_two_mul_add_one : Nat.card W.Point ≤ 2 * Nat.card K + 1 := by
  classical
  let pts := {xy : K × K // W.Nonsingular xy.1 xy.2}
  rw [Nat.card_congr (nonsingularPointEquiv _)]
  change Nat.card (Option pts) ≤ _
  let y₀ (x : K) := Classical.epsilon (W.Equation x)
  let f : pts → Bool × K := fun ⟨(x, y), _⟩ ↦ (decide (y = y₀ x), x)
  have hy (x y : K) (h : W.Equation x y) (hne : y ≠ y₀ x) :
      y = W.negY x (y₀ x) := by
    by_contra! h'
    exact hne (Y_eq_of_Y_ne h (Classical.epsilon_spec ⟨y, h⟩) rfl h')
  have inj : Function.Injective f := by
    rintro ⟨⟨x,y⟩,h⟩ ⟨⟨x',y'⟩,h'⟩ he
    simp only [f, Prod.mk.injEq, decide_eq_decide] at he
    obtain ⟨he, rfl⟩ := he
    have : y = y' := by
      by_cases hy' : y' = y₀ x
      · exact (he.mpr hy').trans hy'.symm
      · exact (hy x y h.1 (mt he.mp hy')).trans (hy x y' h'.1 hy').symm
    subst y'
    rfl
  let := Fintype.ofFinite K
  simpa [Nat.card_eq_fintype_card] using Nat.card_le_card_of_injective f inj

end OAI.AlgebraicGeometry.EllipticCurve.AffinePoint

end
