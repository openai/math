module

public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.Adjoin.FG

/-!
# Loop rings: the interface for controlled analytic realizations

For Zilber–Pink §G8, §L8. `Loop` expresses some properties of rings
of (controlled) analytic germs, with `rank f` the ideal of functions
vanishing at least as much at zero as `f` (internal order of vanishing).
This rank forces any nonzero function in a finite-type differential
subalgebra to have nonzero (external) Taylor series — by Noetherianity!

Includes the needed Taylor series API adapted/modified from
OAI.NumberTheory.Transcendence.PeriodRelations.Rounds.Key,
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open Function PowerSeries

variable {K R L : Type*} [Field K] [CommRing R] [Algebra K R] [Field L]

variable (K R L) in
structure Loop where
  /-- The independent variable. -/
  s : R
  /-- Derivative. -/
  D : Derivation K R R
  /-- Evaluation at zero. -/
  ev : R →+* L
  D_s : D s = 1
  ev_s : ev s = 0
  dvd {f} : ev f = 0 → s ∣ f
  isUnit {f} : ev f = 1 → IsUnit f
  rank : R → Ideal R
  mem_rank (f) : f ∈ rank f
  rank_step {f} : f ≠ 0 → ev f = 0 → rank f ≤ rank (D f) ∧ D f ∉ rank f

namespace Loop

attribute [simp] D_s ev_s

variable (d : Loop K R L)

def σ : K →+* L := d.ev.comp (algebraMap K R)

lemma ev_base (a : K) : d.ev (algebraMap K R a) = d.σ a := rfl

lemma unit_base {f : R} {a : K} (h : d.ev f = d.σ a) (ha : a ≠ 0) : IsUnit f := by
  have : d.ev (f * algebraMap K R a⁻¹) = 1 := by
    rw [map_mul, ev_base, h, ← map_mul, mul_inv_cancel₀ ha, map_one]
  exact isUnit_of_mul_isUnit_left (d.isUnit this)

lemma s_ne_zero : d.s ≠ 0 := by
  intro h
  have := congrArg d.ev d.D_s
  simp [h] at this

def series : R →+ L⟦X⟧ where
  toFun f := PowerSeries.mk fun n => d.ev (d.D^[n] f) / n.factorial
  map_zero' := by ext; simp
  map_add' := by intro x y; ext; simp [add_div]

lemma coeff_series (n : ℕ) (f) :
    coeff n (d.series f) = d.ev (d.D^[n] f) / n.factorial := by simp [series]

lemma const_series (f) :
    constantCoeff (d.series f) = d.ev f := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_series]; simp

variable [CharZero L]

lemma deriv_series (f) :
    derivative (R := L) (d.series f) = d.series (d.D f) := by
  ext n
  rw [coeff_derivative, coeff_series, coeff_series, iterate_succ_apply, Nat.factorial_succ]
  push_cast
  have h : (n : L) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [mul_comm (_ + _) (n.factorial : L), ← div_div, div_mul_cancel₀ _ h]

lemma coeff_succ_eq {x y : PowerSeries L} {n : ℕ}
    (h : coeff n (derivative (R := L) x) = coeff n (derivative (R := L) y)) :
    coeff (n+1) x = coeff (n+1) y :=
  mul_right_cancel₀ (show (n : L) + 1 ≠ 0 by exact_mod_cast Nat.succ_ne_zero n)
    (by rw [coeff_derivative, coeff_derivative] at h; exact h)

lemma series_mul (a b) : d.series (a*b) = d.series a * d.series b := by
  ext n
  induction n generalizing a b with
  | zero =>
    rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply,
      map_mul constantCoeff, const_series, const_series, const_series, map_mul]
  | succ n ih =>
    apply coeff_succ_eq
    rw [deriv_series, Derivation.leibniz, Derivation.leibniz, deriv_series, deriv_series]
    simp only [map_add, smul_eq_mul, ih]

def ts : R →+* L⟦X⟧ where
  __ := d.series
  map_mul' := d.series_mul
  map_one' := by
    change d.series 1 = _
    apply derivative.ext
    · simp [deriv_series]
    · simp [const_series]

lemma ts_D (f) : d.ts (d.D f) = derivative (R := L) (d.ts f) := (d.deriv_series f).symm
lemma const_ts (f) : constantCoeff (d.ts f) = d.ev f := d.const_series f

lemma ts_base (a : K) : d.ts (algebraMap K R a) = C (d.σ a) := by
  apply derivative.ext
  · rw [← ts_D]; simp
  · rw [const_ts, ev_base]; simp

@[simp]
lemma ts_s : d.ts d.s = X := by
  apply derivative.ext
  · rw [← ts_D]; simp
  · rw [const_ts]; simp

end Loop

end OAI.AlgebraicGeometry.ZilberPink.Availability
