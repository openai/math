module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.Flags
public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.Matrix
public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Standard
import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.StandardInt

/-!
# Standard range labellings
-/

public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open Nonstandard OAI.NumberTheory.Transcendence.PeriodBounds FlagInterpolation

lemma scale_iff : ∀ᵂ M, ∀ (I : Type) [FrameIx I] (d : I → ℤ)
    (w : iVec ℤ I) (m : ℕ), (fun i => (d i : ★ℤ)) = asVec ℤ I w →
    (InScale m d ↔ ☆(InScale ⬡((m : ★ℕ)) w)) := by
  eventually M =>
  intro I _ d w m e
  have t : ∀ a, (-(m:ℤ) ≤ d a ∧ d a ≤ m) ↔
      (-((m : ★ℕ) : ★ℤ) ≤ asVec ℤ I w a ∧ asVec ℤ I w a ≤ ((m : ★ℕ) : ★ℤ)) := by
    intro a
    rw [← e,coeNZ, map_natCast]
    dsimp only
    conv_rhs => rw [← Int.cast_natCast, ← Int.cast_neg, Int.cast_le, Int.cast_le]
  rw [InScale, forall_congr' t, (toIx I).symm.surjective.forall]
  lin_transfer
  rfl

lemma exists_dots : ∀ᵂ M, ∀ (I : Type) [FrameIx I]
    (w : iVec ℤ I) {m}, Standard m → ☆(InScale m w) →
    ∃ d : I → ℤ, (fun i => (d i : ★ℤ)) = asVec ℤ I w := by
  eventually M =>
  rintro I _ w _ ⟨m,rfl⟩ e
  have h (a) : ∃ n : ℤ, asVec ℤ I w a = n := by
    have e' : |asVec ℤ I w a| ≤ ((m : ★ℕ) : ★ℤ) := by
      lin_transfer [e]
      exact fun h => abs_le.mpr (h _)
    rw [coeNZ,map_natCast] at e'
    exact standard_int_of_abs_le e'
  choose d h using h
  exact ⟨d, (funext h).symm⟩

end OAI.AlgebraicGeometry.ZilberPink.Availability
