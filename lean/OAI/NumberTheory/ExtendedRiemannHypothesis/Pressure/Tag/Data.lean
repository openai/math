module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.RingTheory.PowerSeries.Exp

/-!
# Local comparison parameters

In the chapter "Frobenius and the pressure of a product", the phase argument
has a marker variable. We implement its accounting with an actual element of the
priced field at the desired valuation. In addition to the root `pi`, we adjoin
a root `s` with valuation `-(p-1) / p²`. The phases used will all have exponents with
zero constant term in the rows. Thus the exponential weight is well-defined over `K`
as a formal series **in the rows alone**, with no formal marker.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

/-- Parameters held fixed in a local comparison.

`R` is the coefficient ring of the Bose system; `K` the priced field. Images of
`φ` will be assumed integral for all prices considered.
The constant `c` relates the thermal parameter `c/t` to profile scale `t`.

We leave charges/prices themselves out of the datum, to obtain estimates uniform
over all admissible prices. -/
structure LocalData (R K : Type) (p : ℕ) [CommRing R] [Field K] where
  c : ℝ
  pos : 0 < c
  φ : R →+* K
  pi : K
  pi_spec : pi ^ (p - 1) = -(p : K)
  s : K
  s_spec : s ^ (p ^ 2) = (p : K)⁻¹ ^ (p - 1)

namespace LocalData

variable {R K : Type} [CommRing R] [Field K] {p : ℕ} (D : LocalData R K p)

/-- Unit of lowering `β_p` (in rescaled coordinates). -/
def beta : ℝ := D.c * (((p : ℝ) - 1) / (p : ℝ) ^ 2) * Real.log p

theorem beta_pos [Fact p.Prime] : 0 < D.beta := by
  have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  exact mul_pos (mul_pos D.pos (div_pos (sub_pos.mpr hp) (pow_pos (lt_trans zero_lt_one hp) _)))
    (Real.log_pos hp)

/-- Unmarked exponential coefficient `c_j`. -/
def coeff (j : ℕ) : K := D.pi ^ j / j.factorial

section
variable [CharZero K]

/-- Formal series `exp(π S^n X)`. -/
def exp (n : ℕ) : PowerSeries K :=
  PowerSeries.rescale (D.pi * D.s ^ n) (PowerSeries.exp K)

theorem coeff_exp (n j : ℕ) :
    PowerSeries.coeff j (D.exp n) = D.coeff j * (D.s ^ n) ^ j := by
  simp only [exp, coeff, PowerSeries.coeff_rescale, PowerSeries.coeff_exp, mul_pow, map_div₀,
    map_one, map_natCast]
  ring

variable [Fact p.Prime]

theorem pi_ne_zero : D.pi ≠ 0 := by
  intro h
  have hp : p.Prime := Fact.out
  have h' := D.pi_spec
  rw [h, zero_pow (Nat.sub_pos_of_lt hp.one_lt).ne'] at h'
  exact (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hp.ne_zero)) h'.symm

theorem coeff_ne_zero (j : ℕ) : D.coeff j ≠ 0 :=
  div_ne_zero (pow_ne_zero _ D.pi_ne_zero) (Nat.cast_ne_zero.mpr j.factorial_ne_zero)

theorem s_ne_zero : D.s ≠ 0 := by
  intro h
  have hp : p.Prime := Fact.out
  have h' := D.s_spec
  rw [h, zero_pow (pow_ne_zero _ hp.ne_zero)] at h'
  exact pow_ne_zero _ (inv_ne_zero (Nat.cast_ne_zero.mpr hp.ne_zero)) h'.symm

end

end LocalData

end OAI.NumberTheory.ExtendedRiemannHypothesis
