module

public import OAI.AlgebraicGeometry.ZilberPink.Jet.Power.Indices

/-!
# Token costs
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jet

open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Grid
open Nonstandard Period Matrix
open scoped Matrix.Norms.Elementwise
namespace PowerFrame
open Availability

lemma bead : ∀ᵂ M, ∀ {X e} (v : Z X e) (j : (IxOf X e)),
    |zReal (asVec ℤ (IxOf X e) v j)| ≤ ☆‖v‖ := by
  eventually M =>
  intro X e v j
  change |((asVec ℤ (IxOf X e) v j) : ★ℝ)| ≤ _
  lin_transfer
  exact norm_le_pi_norm v j

lemma price : ∀ᵂ M, ∀ {k : ★ ℝ}, Huge k →
    ∀ {X e} (v : Z X e),
      Poly k ☆‖v‖ ↔ ∀ j, Holds (Poly k) (zReal (asVec ℤ (IxOf X e) v j)) := by
  eventually M =>
  intro k hk X e v
  refine ⟨fun h j => h.of_le (‡bead v j), fun h => ?_⟩
  have a : ☆‖v‖ ≤ 0 ∨ ∃ j : (IxOf X e), ☆‖v‖ ≤ |zReal (asVec ℤ (IxOf X e) v j)| := by
    change _ ∨ ∃ j : IxOf X e, _ ≤ |((asVec ℤ (IxOf X e) v j) : ★ℝ)|
    lin_transfer
    cases isEmpty_or_nonempty (X.tensorSystem e).X.n.α
    · left
      exact (pi_norm_le_iff_of_nonneg le_rfl).mpr (isEmptyElim)
    · obtain ⟨j,b⟩ := Finite.exists_max (fun j => ‖v j‖)
      right
      exact ⟨j,(pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr b⟩
  rcases a with l|⟨j,b⟩
  · exact (Poly.zero hk).of_le l
  · exact Poly.of_le (h j) b

lemma allowance : ∀ᵂ M, ∀ {X : InternalSystem}, LimitedSize X →
    ∀ {r}, Standard r → ∀ (c a : ℕ),
    ∃ B, a ≤ B ∧ ∀ (m : ℕ) (d), d ≤ r * m → Paid X c d (B*m) := by
  eventually M =>
  intro X hx r hr c a
  obtain ⟨u,hu⟩ := ‡LimitedSize.bud hx
  obtain ⟨v,rfl⟩ := hr
  refine ⟨max a (max u c * v), le_max_left .., ?_⟩
  intro m d hd
  unfold Paid
  push_cast
  transfer [hu,hd]
  rw [← hu]
  constructor <;>
    refine le_trans ?_ (Nat.mul_le_mul_right _ (le_max_right ..)) <;>
    rw [mul_assoc] <;> exact Nat.mul_le_mul (by omega) hd

lemma paid_some : ∀ᵂ M, ∀ {X : InternalSystem}, LimitedSize X →
    ∀ {e}, FinStock e → ∀ (c a : ℕ),
      ∃ B, a ≤ B ∧ Paid X c ☆(Period.cost e + 1) B := by
  eventually M =>
  intro X hx e he c a
  obtain ⟨B,h,p⟩ := ‡allowance hx (he.add standard_one) c a
  refine ⟨B,h, ?_⟩
  have h' := (p 1 ☆(Period.cost e + 1) (by
    rw [Nat.cast_one,mul_one]
    transfer; exact Nat.succ_le_succ (cost_le_stock e)))
  simpa only [mul_one] using h'

end PowerFrame
end OAI.AlgebraicGeometry.ZilberPink.Jet
