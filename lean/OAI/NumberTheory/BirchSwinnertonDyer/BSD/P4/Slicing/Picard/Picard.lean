module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.DiskSeries.Bound
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Implicit power series roots, by fixed-point iteration

Given a polynomial p with power series coefficients, suppose its
constant and linear coefficients both have vanishing constant term.
Iteration at zero converges coefficientwise (eventually constant)
to the unique fixed point with zero constant term. For analytic bounds
on this fixed point, we use an invariant ball for series majorants.

This formulation works coefficientwise in families. We use it to obtain
implicit-function estimates uniform across places.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Polynomial hiding constantCoeff
open scoped PowerSeries

namespace BSD.P4.Slicing

namespace Picard

variable {R : Type*} [CommRing R]

open PowerSeries (constantCoeff)
local notation "T" => PowerSeries.X

variable (p : Polynomial R⟦X⟧)

def step : ℕ → R⟦X⟧
  | 0 => 0
  | n+1 => p.eval (step n)

/-- Candidate formula for the fixed point series. -/
def solve : R⟦X⟧ :=
  PowerSeries.mk (fun n => PowerSeries.coeff n (step p n))

/-- Hypothesis for coefficient contraction. -/
def Contracting : Prop := constantCoeff (p.coeff 0) = 0 ∧ constantCoeff (p.coeff 1) = 0

lemma solve_zero : constantCoeff (solve p) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, solve, PowerSeries.coeff_mk, step, map_zero]


lemma const_eval {x} (hx : constantCoeff x = 0) :
    constantCoeff (p.eval x) = constantCoeff (p.coeff 0) := by
  rw [← eval₂_at_apply, hx, ← eval_map, ← coeff_zero_eq_eval_zero, coeff_map]

namespace Contracting

variable {p}

lemma step_zero (h : Contracting p) (n) : constantCoeff (step p n) = 0 := by
  induction n with
  | zero => rw [step, map_zero]
  | succ _ ih => rw [step, const_eval _ ih]; exact h.1

lemma contract (h : Contracting p) {x y : R⟦X⟧} (hx : constantCoeff x = 0)
    (hy : constantCoeff y = 0) {n : ℕ} (e : T ^ n ∣ x - y) :
    T ^ (n+1) ∣ p.eval x - p.eval y := by
  obtain ⟨c, hc⟩ := p.exists_mul_sq_add_linear_part_eq_eval_add y (x-y)
  rw [add_sub_cancel] at hc
  rw [← hc, add_sub_cancel_right,
    show _ + _ = (c * (x-y) + (derivative p).eval y) * (x-y) from by ring, pow_succ']
  refine mul_dvd_mul (PowerSeries.X_dvd_iff.mpr ?_) e
  rw [map_add, map_mul, map_sub, hx, hy, const_eval _ hy]
  simp [coeff_derivative, h.2]


lemma step_stable (h : Contracting p) {m n : ℕ} (le : m ≤ n) :
    T ^ (m+1) ∣ step p m - step p n := by
  induction m generalizing n with
  | zero =>
    rw [Nat.zero_add, pow_one, PowerSeries.X_dvd_iff, map_sub, h.step_zero, h.step_zero, sub_self]
  | succ m ih =>
    obtain _|n := n
    · omega
    rw [step, step]
    exact h.contract (h.step_zero _) (h.step_zero _) (ih (by omega))

lemma solve_coeff (h : Contracting p) {m n : ℕ} (le : m ≤ n) :
    PowerSeries.coeff m (solve p) = PowerSeries.coeff m (step p n) := by
  rw [solve, PowerSeries.coeff_mk, ← sub_eq_zero, ← map_sub]
  exact PowerSeries.X_pow_dvd_iff.mp (h.step_stable le) m (by omega)

lemma eval_solve (h : Contracting p) : p.eval (solve p) = solve p := by
  ext n
  have d : T^n ∣ solve p - step p n := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro m hm
    rw [map_sub, h.solve_coeff hm.le, sub_self]
  rw [h.solve_coeff (show n ≤ n+1 by omega), step, ← sub_eq_zero, ← map_sub]
  exact PowerSeries.X_pow_dvd_iff.mp
    (h.contract (solve_zero _) (h.step_zero _) d) n (by omega)

lemma eq_solve (h : Contracting p) {x : R⟦X⟧}
    (hx : constantCoeff x = 0) (he : p.eval x = x) : x = solve p := by
  have d (n : ℕ) : T^n ∣ x - solve p := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← he, ← h.eval_solve]
      exact h.contract hx (solve_zero _) ih

  ext n
  rw [← sub_eq_zero, ← map_sub]
  exact PowerSeries.X_pow_dvd_iff.mp (d (n+1)) n (by omega)

end Contracting

variable {S : Type*} [CommRing S] (f : R →+* S)

lemma constantCoeff_map (x : R⟦X⟧) :
    constantCoeff (PowerSeries.map f x) = f (constantCoeff x) := by
  simp only [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map]

lemma Contracting.map {p : Polynomial R⟦X⟧} (h : Contracting p) :
    Contracting (p.map (PowerSeries.map f)) := by
  simp [Contracting, constantCoeff_map, h.1, h.2]

lemma map_step (n) : PowerSeries.map f (step p n) = step (p.map (PowerSeries.map f)) n := by
  induction n with
  | zero => simp [step]
  | succ _ ih => rw [step, ← eval₂_at_apply, ← eval_map, ih, step]

lemma map_solve : PowerSeries.map f (solve p) = solve (p.map (PowerSeries.map f)) := by
  ext n
  rw [PowerSeries.coeff_map, solve, solve, PowerSeries.coeff_mk,
    PowerSeries.coeff_mk, ← PowerSeries.coeff_map, map_step]


/-- Fixed-point polynomial normalized at an approximate root r. -/
def adjust (p : R[X]) (r b : R) : R[X] :=
  X - C b * taylor r p

lemma map_adjust (p : R[X]) (r b : R) :
    (adjust p r b).map f = adjust (p.map f) (f r) (f b) := by
  simp [adjust]

/-- Conditions on the approximate root r and inverse derivative b. -/
def Ok (r b : R⟦X⟧) : Prop :=
  constantCoeff (p.eval r) = 0 ∧
  constantCoeff b * constantCoeff ((derivative p).eval r) = 1

namespace Ok

variable {p} {r b : R⟦X⟧}

lemma contracting (h : Ok p r b) : Contracting (adjust p r b) := by
  simp only [Contracting, adjust, coeff_sub, coeff_C_mul, taylor_coeff_zero,
    taylor_coeff_one, map_sub, _root_.map_mul, h.1, h.2]
  simp

lemma root_iff (h : Ok p r b) (x : R⟦X⟧) :
    p.eval (x + r) = 0 ↔ (adjust p r b).eval x = x := by
  have u : IsUnit b :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_exists_inv.mpr ⟨_, h.2⟩)
  rw [adjust, eval_sub, eval_X, eval_mul, eval_C, taylor_eval, sub_eq_self, u.mul_right_eq_zero]

lemma root (h : Ok p r b) : p.eval (solve (adjust p r b) + r) = 0 :=
  (h.root_iff _).mpr h.contracting.eval_solve


lemma eq_root (h : Ok p r b) {x : R⟦X⟧} (hx : p.eval x = 0)
    (e : constantCoeff x = constantCoeff r) : x = solve (adjust p r b) + r := by
  rw [← sub_eq_iff_eq_add]
  apply h.contracting.eq_solve
  · rw [map_sub, e, sub_self]
  · rwa [← h.root_iff, sub_add_cancel]

end Ok


open DiskSeries

variable {K : Type*} [NormedField K]

lemma shrink {x : K⟦X⟧} {c : ℝ} (hc : 1 ≤ c)
    (h : Bound x c⁻¹ c) (hx : constantCoeff x = 0) :
    Bound x (c^5)⁻¹ (c^3)⁻¹ := by
  have cp : 0 < c := zero_lt_one.trans_le hc
  rw [show (c^5)⁻¹ = (c^4)⁻¹ * c⁻¹ by field_simp,
    show (c^3)⁻¹ = ((c^4)⁻¹)^1 * c by field_simp]
  refine h.smul_radius_pow (by positivity) (by positivity)
    (inv_le_one_of_one_le₀ (one_le_pow₀ hc)) ?_
  intro i hi
  obtain rfl : i = 0 := by omega
  rwa [PowerSeries.coeff_zero_eq_constantCoeff]


/-- At good nonarchimedean places (cost 1), there is no radius loss. -/
lemma Contracting.bound {p : Polynomial K⟦X⟧} (h : Contracting p)
    {c : ℝ} (hc : 1 ≤ c)
    (arch : ¬ IsUltrametricDist K → (p.natDegree : ℝ) + 1 ≤ c)
    (coeff : ∀ j ≤ p.natDegree, Bound (p.coeff j) c⁻¹ c) :
    Bound (solve p) (c^5)⁻¹ (c^2)⁻¹ := by
  have cp : 0 < c := zero_lt_one.trans_le hc
  suffices iter : ∀ n, Bound (step p n) (c^5)⁻¹ (c^2)⁻¹ by
    intro n
    rw [size_congr (g := step p n) (fun _ hi => h.solve_coeff hi)]
    exact iter n n
  intro n
  induction n with
  | zero => rw [step]; exact bound_zero.of_le (by positivity)
  | succ n ih =>
    have term (j) (hj : j ∈ Finset.range (p.natDegree + 1)) :
        Bound (p.coeff j * step p n ^ j) (c^5)⁻¹ (c^3)⁻¹ := by
      have Cj := coeff j (by simpa using hj)
      have small : (c ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hc)
      by_cases le : j ≤ 1
      · have hz : constantCoeff (p.coeff j) = 0 := by
          rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
          · exact h.1
          · exact h.2
        exact ((shrink hc Cj hz).mul (ih.pow _)).of_le
          (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) small))

      · have r : (c^5)⁻¹ ≤ c⁻¹ :=
          (inv_le_inv₀ (by positivity) cp).mpr (le_self_pow₀ hc (by decide))
        refine ((Cj.mono r).mul (ih.pow _)).of_le ?_
        calc
          _ ≤ c * ((c^2)⁻¹)^2 := mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one (by positivity) small (by omega)) cp.le
          _ = _ := by field_simp
    rw [step, eval_eq_sum_range]
    by_cases hu : IsUltrametricDist K
    · refine (bound_ultra_sum (by positivity) term).of_le ?_
      exact (inv_le_inv₀ (by positivity) (by positivity)).mpr (pow_le_pow_right₀ hc (by decide))
    · refine (bound_sum (a := fun _ => (c^3)⁻¹) term).of_le ?_
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      calc
        _ ≤ c * (c^3)⁻¹ := mul_le_mul_of_nonneg_right (arch hu) (by positivity)
        _ = _ := by field_simp

end Picard
end BSD.P4.Slicing

end OAI.NumberTheory.BirchSwinnertonDyer
