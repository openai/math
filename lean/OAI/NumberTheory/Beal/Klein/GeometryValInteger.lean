module
public import OAI.NumberTheory.Beal.Klein.GeometryVal
public import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Valuation.LocalSubring

/-!
## Integrality tests

Part of the finite exclusion of (3,4,7).
-/

public section
noncomputable section

namespace OAI.NumberTheory.Beal.Klein.Geo
set_option autoImplicit false
open scoped Classical

lemma exists_val {p : ℕ} (hp : p.Prime) :
    ∃ V : ValuationSubring ℝ, V.valuation (p:ℝ) < 1 := by
  let R := (⊥ : Subring ℝ)
  have hI : Ideal.span {(p:R)} ≠ ⊤ := by
    intro he
    obtain ⟨a, ha⟩ := isUnit_iff_exists_inv.mp (Ideal.span_singleton_eq_top.mp he)
    obtain ⟨n, hn⟩ := Subring.mem_bot.mp a.2
    have hs : (p:ℝ)*(n:ℝ) = 1 := by
      rw [hn]
      have h := congrArg R.subtype ha
      rw [map_mul, map_natCast, map_one] at h
      exact h
    exact (Nat.prime_iff_prime_int.mp hp).not_isUnit
      (isUnit_iff_exists_inv.mpr ⟨n, by exact_mod_cast hs⟩)
  obtain ⟨V, _, h⟩ := Ideal.image_subset_nonunits_valuationSubring _ hI
  exact ⟨V, V.mem_nonunits_iff.mp (h ⟨(p:R), Ideal.subset_span rfl, map_natCast ..⟩)⟩

variable (V : ValuationSubring ℝ)
local notation "ν" => V.valuation

lemma unit_of_coprime {p n : ℤ} (hv : ν (p:ℝ) < 1) (hc : IsCoprime p n) : ν (n:ℝ) = 1 := by
  obtain ⟨a,b,hab⟩ := hc
  refine le_antisymm (valCast V n) ?_
  by_contra! hn
  have ha : ν ((a:ℝ)*(p:ℝ)) < 1 := by
    rw [map_mul]
    exact (mul_le_of_le_one_left' (valCast V a)).trans_lt hv
  have hb : ν ((b:ℝ)*(n:ℝ)) < 1 := by
    rw [map_mul]
    exact (mul_le_of_le_one_left' (valCast V b)).trans_lt hn
  have h := (V.valuation.map_add ..).trans_lt (max_lt ha hb)
  rw [← Int.cast_mul, ← Int.cast_mul, ← Int.cast_add, hab, Int.cast_one, map_one] at h
  exact lt_irrefl _ h

lemma dvd_of_small {p : ℕ} (hp : p.Prime) (hv : ν (p:ℝ) < 1)
    {n : ℤ} (hn : ν (n:ℝ) < 1) : (p:ℤ) ∣ n := by
  by_contra h
  exact hn.ne (unit_of_coprime V (by simpa using hv)
    ((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr h))

lemma val_prime {p q : ℕ} (hp : p.Prime) (hv : ν (p:ℝ) < 1)
    (hq : q.Prime) (hne : p ≠ q) : ν (q:ℝ) = 1 := by
  by_contra h
  have hn : ν (q:ℝ) < 1 :=
    lt_of_le_of_ne (by simp) h
  have hd := dvd_of_small V hp hv (n := (q:ℤ)) (by simpa using hn)
  exact hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp (by exact_mod_cast hd))

lemma denom_step {p : ℕ} (hp : p.Prime) {d : ℤ} (h : (p:ℤ)*d ≠ 0) :
    d.natAbs < ((p:ℤ)*d).natAbs := by
  rw [Int.natAbs_mul, Int.natAbs_natCast]
  simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt
    (Int.natAbs_pos.mpr (right_ne_zero_of_mul h))

/-- Rational x is integral if p*x reduces to zero at valuations above p, for every p. -/
lemma isZ {x : ℝ}
    (hq : ∃ d : ℤ, d ≠ 0 ∧ IsZ ((d:ℝ) * x))
    (hv : ∀ p : ℕ, p.Prime → ∀ W : ValuationSubring ℝ, W.valuation (p:ℝ) < 1 →
      W.valuation ((p:ℝ) * x) < 1) : IsZ x := by
  obtain ⟨d, ⟨hd, n, hn⟩, hmin⟩ :=
    (measure Int.natAbs).wf.has_min {d | d ≠ 0 ∧ IsZ ((d:ℝ) * x)} hq
  by_cases h1 : d.natAbs = 1
  · rcases Int.natAbs_eq_iff.mp h1 with rfl | rfl
    · exact ⟨n, by simpa using hn⟩
    · exact ⟨-n, by simpa using congrArg Neg.neg hn⟩
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd h1
  obtain ⟨e,rfl⟩ := Int.natCast_dvd.mpr hpd
  obtain ⟨W,hW⟩ := exists_val hp
  obtain ⟨m,rfl⟩ : (p:ℤ) ∣ n := dvd_of_small W hp hW (by
    rw [← hn, Int.cast_mul, Int.cast_natCast, mul_comm (p:ℝ), mul_assoc, map_mul]
    exact (mul_le_of_le_one_left' (valCast W e)).trans_lt (hv p hp W hW))
  rw [Int.cast_mul, Int.cast_mul, Int.cast_natCast, mul_assoc] at hn
  have hp0 : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  exact False.elim (hmin e ⟨right_ne_zero_of_mul hd, m, mul_left_cancel₀ hp0 hn⟩
    (denom_step hp hd))

lemma val_le_of_z {x : ℝ} (hx : IsZ x) : ν x ≤ 1 := by
  obtain ⟨n,rfl⟩ := hx
  exact valCast V n

end OAI.NumberTheory.Beal.Klein.Geo
