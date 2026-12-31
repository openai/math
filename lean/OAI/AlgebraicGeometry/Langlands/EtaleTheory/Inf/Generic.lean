module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period.BaseDense
public import Mathlib.RingTheory.Valuation.ValuationSubring

/-! # Localization on the generic fiber -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf

open NumberTheory.Langlands
open Period (Inte)

variable (p : ℕ) [Fact p.Prime]

abbrev integers : ValuationSubring (QpBar p) where
  toSubring := unitBall _
  mem_or_inv_mem' x := (le_total ‖x‖ 1).imp id fun h ↦ by
    change ‖x⁻¹‖ ≤ 1
    rw [norm_inv]; exact inv_le_one_of_one_le₀ h

lemma integers_local : IsLocalRing (Inte p) :=
  inferInstanceAs (IsLocalRing (integers p))

lemma generic_away : IsLocalization.Away (p : Inte p) (QpBar p) := by
  apply IsLocalization.Away.mk
  · rw [map_natCast,isUnit_iff_ne_zero]
    exact Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  · intro s
    rw [map_natCast]
    have h : ‖(p : QpBar p)‖ < 1 := by
      rw [← map_natCast (algebraMap ℚ_[p] (QpBar p)),norm_algebraMap']
      exact Padic.norm_p_lt_one
    obtain ⟨n,g⟩ := exists_pow_lt_of_lt_one (show 0 < 1 / (‖s‖ + 1) from by positivity) h
    refine ⟨n,⟨s * p^n,?_⟩,rfl⟩
    rw [mem_unitBall,norm_mul,norm_pow]
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)).trans
      (((lt_div_iff₀' (by positivity)).mp g).le)
  · rintro a b e
    exact ⟨0, by rw [show a = b from Subtype.ext e]⟩

lemma generic_lift {Ω : Type} [Field Ω] [CharZero Ω] (x : Inte p →+* Ω) :
    ∃ f : QpBar p →+* Ω, ∀ a : Inte p, f a.val = x a := by
  have := generic_away p
  have h : IsUnit (x p) := by
    rw [map_natCast,isUnit_iff_ne_zero]
    exact Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  exact ⟨_,IsLocalization.Away.lift_eq _ h⟩

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf

