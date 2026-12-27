module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed.Geometry
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed.Grove.Factors

/-!
# Changing tests and boxes
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed

open BSD BSD.Common.Hodge BSD.P3

variable {p : Nat.Primes} {I : Type} [Fintype I] {n : I → ℕ}
  {B C : I → Ball (Cp p)} {b d : ℝ}

/-- The product of unit balls tests the coefficient norm. -/
theorem testLat_unit : testLat n (fun _ => Ball.unit) b = ballLat p n b := by
  exact Grove.unit_box

/-- A Lipschitz estimate for loosening/changing balls, also across orientations.
In particular there is no penalty if the target balls are chordally contained. -/
theorem testLat_fee
    (h : d + ∑ i, (n i : ℝ) * ((B i).depth - contact p (B i) (C i)) ≤ b) :
    testLat n B b ≤ testLat n C d := by
  exact Grove.fee_box h

theorem ballLat_le_testLat : ballLat p n b ≤ testLat n B b := by
  rw [← testLat_unit]
  refine testLat_fee (add_le_of_nonpos_right (Finset.sum_nonpos fun i _ => ?_))
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (sub_nonpos.mpr (contact_nonneg _ _))

/-- Raising degrees by linear factors. The same map works for all tests. -/
theorem raise_poly {m : I → ℕ} (h : n ≤ m) (c : I → Center (Cp p)) :
    ∃ f : ArrayPoly p n →ₗ[Cp p] ArrayPoly p m, ∀ B b x,
      f x ∈ testLat m B (b + ∑ i, ((m i : ℝ) - ↑(n i)) * gain (c i) (B i)) ↔
      x ∈ testLat n B b := by
  exact Grove.raise_box h c

/-- Coefficient-slicing in variables which need not be tested beyond unit balls. -/
theorem pad_poly (p : Nat.Primes) (n : I → ℕ) {J : Type} [Fintype J] (a : J → I)
    (ha : Function.Injective a) :
    ∃ (σ : Type) (_ : Fintype σ)
      (f : ArrayPoly p n ≃ₗ[Cp p] (σ → ArrayPoly p (n ∘ a))),
      Nat.card (Box n) = Nat.card σ * Nat.card (Box (n ∘ a)) ∧
      ∀ B : I → Ball (Cp p), {i | B i ≠ .unit} ⊆ Set.range a →
        ∀ b x, x ∈ testLat n B b ↔ ∀ k, f x k ∈ testLat (n ∘ a) (B ∘ a) b := by
  exact Grove.pad_box p n a ha

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed
