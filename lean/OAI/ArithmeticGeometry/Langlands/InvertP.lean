module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.Localization.Away.Basic

/-! # Inverting the prime in the ring of p-adic integers -/

public section

namespace OAI.ArithmeticGeometry.Langlands
open Filter Topology

theorem padicIsLocalization (p : ℕ) [Fact p.Prime] :
    IsLocalization.Away (p : ℤ_[p]) ℚ_[p] := by
  apply IsLocalization.Away.mk
  · rw [map_natCast]
    exact isUnit_iff_ne_zero.mpr (NeZero.ne _)
  · intro x
    rw [map_natCast]
    have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ‖x‖ hp
    have hx : ‖x * (p : ℚ_[p]) ^ n‖ ≤ 1 := by
      rw [norm_mul, norm_pow, Padic.norm_p, inv_pow, ← div_eq_mul_inv]
      exact (div_le_one (pow_pos (zero_lt_one.trans hp) _)).mpr hn.le
    exact ⟨n, ⟨_, hx⟩, rfl⟩
  · intro a b h
    exact ⟨0, by rw [Subtype.ext h]⟩

end OAI.ArithmeticGeometry.Langlands
