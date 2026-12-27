module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Two.Square
public import Mathlib.RingTheory.Valuation.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Basic.Real.Basic

/-!
# Binary local characters in two-descent

* `Sq.parity` at a valuation with values in multiplicative integers with zero.
  If the valuation is onto, the parity kernel consists of unit classes.
* `Sq.parity_triple`: if $xyz$ is a nonzero square and differences $x-y, x-z$ are
  units, then $x$ has even valuation. Applies to the three linear factors evaluated
  at any point with $Y$-coordinate nonzero on a curve $Y^2=(X-a)(X-b)(X-c)$.
  E.g., take one root isolated from the other two modulo the maximal ideal.
  Proof: if $x$ is not a unit, then the two other factor values have the same valuation
  (both units if $x$ is small, and both with the same valuation as $x$ if $x$ is large).
  So $x$ alone gives the parity of $xyz$.
* `Sq.sign` at the reals.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Two.Sq

open WithZero

variable {K : Type} [Field K] (v : Valuation K ℤᵐ⁰)

/-- The valuation modulo two on square classes. -/
def parity : Sq K →+ ZMod 2 :=
  lift {
    toFun := fun u => ↑(WithZero.log (v u.toMul))
    map_zero' := by simp
    map_add' := fun x y => by
      simp [WithZero.log_mul]
  } (fun _ => ZModModule.char_nsmul_eq_zero _ _)

lemma parity_sc (x : K) : parity v (sc x) = ↑(log (v x)) := by
  obtain rfl | hx := eq_or_ne x 0
  · simp
  rw [parity, lift_sc _ _ hx]
  rfl

lemma parity_eq_zero (hv : Function.Surjective v) (ξ : Sq K) :
    parity v ξ = 0 ↔ ∃ x, v x = 1 ∧ sc x = ξ := by
  constructor
  · obtain ⟨x, hx, rfl⟩ := ξ.exists_rep
    rw [parity_sc, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_ofNat]
    rintro ⟨n, hn⟩
    obtain ⟨t, ht⟩ := hv (exp n)
    have hy : t ^ 2 ≠ 0 := pow_ne_zero _ (by
      rintro rfl; simpa using ht.symm)
    refine ⟨x / t ^ 2, ?_, ?_⟩
    · rw [map_div₀, map_pow, ht, pow_two, ← exp_add, ← two_mul, ← hn,
        exp_log ((map_ne_zero v).mpr hx), div_self]
      exact (map_ne_zero v).mpr hx
    · rw [sc_div hx hy, sc_sq, add_zero]
  · rintro ⟨x, hx, rfl⟩
    rw [parity_sc, hx, log_one, Int.cast_zero]

lemma parity_map {L : Type} [Field L] (w : Valuation L ℤᵐ⁰)
    (i : K →+* L) (hi : ∀ x, w (i x) = v x) (ξ : Sq K) :
    parity w (map i ξ) = parity v ξ := by
  obtain ⟨x, _, rfl⟩ := ξ.exists_rep
  rw [map_sc, parity_sc, parity_sc, hi]

lemma parity_triple {x y z : K}
    (h : IsSquare (x * y * z)) (hne : x * y * z ≠ 0)
    (h₁ : v (x - y) = 1) (h₂ : v (x - z) = 1) : parity v (sc x) = 0 := by
  by_cases h0 : v x = 1
  · rw [parity_sc, h0, log_one, Int.cast_zero]
  have aux (a : K) (ha : v (x - a) = 1) : v a = max (v x) 1 := by
    simpa only [v.map_neg, ← sub_eq_add_neg, sub_sub_cancel, ha] using v.map_add_of_distinct_val
      (show v x ≠ v (-(x - a)) from by rw [v.map_neg, ha]; exact h0)
  rw [← sc_eq_zero, sc_mul (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne),
    sc_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hne)) (right_ne_zero_of_mul
      (left_ne_zero_of_mul hne))] at h
  apply_fun parity v at h
  rw [map_add, map_add, parity_sc _ y, parity_sc _ z, aux _ h₁, aux _ h₂,
    add_assoc, CharTwo.add_self_eq_zero, add_zero, map_zero] at h
  exact h

/-- The sign bit on real square classes. -/
def sign : Sq ℝ →+ ZMod 2 :=
  lift {
    toFun := fun u => if u.toMul.val < 0 then 1 else 0
    map_zero' := by simp
    map_add' := fun x y => by
      obtain hx | hx := x.toMul.ne_zero.lt_or_gt <;>
        obtain hy | hy := y.toMul.ne_zero.lt_or_gt <;>
        simp [mul_neg_iff, hx, hx.not_gt, hy, hy.not_gt, CharTwo.add_self_eq_zero]
  } (fun _ => ZModModule.char_nsmul_eq_zero _ _)

lemma sign_sc (x : ℝ) : sign (sc x) = if x < 0 then 1 else 0 := by
  obtain rfl | hx := eq_or_ne x 0
  · simp
  rw [sign, lift_sc _ _ hx]
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Two.Sq
