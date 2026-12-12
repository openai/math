module

public import OAI.NumberTheory.EffectiveVojta.Obstruction.TransportPadding
public import OAI.NumberTheory.EffectiveVojta.Obstruction.HermiteCost
public import OAI.NumberTheory.ABC.Transport.ExpansionSchedule
import OAI.NumberTheory.Transcendence.Arith.Scl

/-!
# Bounds along the geometric sequence of box scales

At scale `u` the allowance `costBound` is `(u/H)^(1/10000)`. On the interval
from `span P 387` to `20 * H / K` it is small enough for Hermite
interpolation and large enough for congruence correction. Its increase
in a single expansion step covers the square of its current value.
This bounds the sum of all previous transport costs.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open OAI.NumberTheory.ABC.Transport Expansion Real

variable (P : ProbeParameters)

/-- Reach a target on the geometric grid. -/
theorem cross {u x : ℝ} (hu : 0 < u) (hx : u ≤ x) :
    ∃ v, (∃ t : ℕ, v = level P.s u t) ∧ x ≤ v ∧ v ≤ 2 * x := by
  -- Use the geometric grid from the ABC network construction.
  let r := 1 + 1 / (8 * (P.s : ℝ))
  have hr : 1 < r ∧ r ≤ 2 := by scl unfold [r] only [P.s_lo]
  obtain ⟨t, h, h'⟩ := exists_nat_pow_near ((one_le_div hu).mpr hx) hr.1
  refine ⟨_, ⟨t+1, rfl⟩, ((div_lt_iff₀ hu).mp h').le, ?_⟩
  change r ^ _ * _ ≤ _
  rw [pow_succ', mul_assoc]
  have hr0 : 0 ≤ r := zero_le_one.trans hr.1.le
  exact mul_le_mul hr.2 ((le_div_iff₀ hu).mp h) (by positivity) (by norm_num)

def Range (u : ℝ) : Prop :=
  span P 387 ≤ u ∧ u ≤ 20 * P.H / P.K

def costBound (u : ℝ) : ℝ :=
  exp (log (u / P.H) / 10000)

lemma costBound_pos (u : ℝ) : 0 < costBound P u := exp_pos _

namespace Range

variable {P} {u : ℝ} (h : Range P u)
include h

lemma pos : 0 < u := (span_pos P _).trans_le h.1

lemma large : (P.s : ℝ)^4 ≤ u := by
  scl unfold [span] only [scale_bounds P, h.1]

lemma upper : u ≤ P.H := by
  scl only [scale_bounds P, digit_lower_bound P, h.2]

lemma offsets : exp (3 * P.X) ≤ exp (u / 4) := by
  scl unfold [span] only [scale_bounds P, h.1]

lemma le_costBound : exp (-P.X / 20) ≤ costBound P u := by
  scl unfold [span, costBound] only [scale_bounds P, h.1]

lemma admissible : InterpolationScale P (costBound P u) := by
  constructor
  · scl only [scale_bounds P, h.le_costBound]
  · scl unfold [costBound] only [scale_bounds P, digit_lower_bound P, h.pos, h.2]

lemma shift : exp (2 * u) ≤ exp (costBound P u ^ 100 * P.H) := by
  scl unfold [costBound] only [scale_bounds P, h.pos, h.admissible.2]

lemma strip_le : strip P.s u ≤ delta P := by
  scl unfold [strip, delta, span] only [scale_bounds P, h.1]

lemma budget :
    wordLength P.s *
      (strip P.s u + (delta P + costBound P u ^ 4 + delta P) + strip P.s u)
      + strip P.s u ≤ costBound P u ^ 2 := by
  have : 0 < strip P.s u := exp_pos _
  scl unfold [delta] only [scale_bounds P, length_bound P, h.le_costBound, h.admissible.2,
    h.strip_le, this]

lemma growth :
    costBound P u + costBound P u ^ 2 ≤ costBound P ((1 + 1 / (8 * P.s)) * u) := by
  let r := 1 + 1 / (8 * (P.s : ℝ))
  have hr : 0 < r := by unfold r; positivity
  have hlog : costBound P u ≤ log r / 10000 := by
    have key : 1 / (8 * (P.s : ℝ)) / r ≤ log r := by
      rw [show 1 / (8 * (P.s : ℝ)) = r - 1 from (add_sub_cancel_left _ _).symm,
        sub_div, div_self hr.ne', one_div]
      exact one_sub_inv_le_log_of_pos hr
    scl unfold [r] only [scale_bounds P, h.admissible.2, key]
  have eq : costBound P (r * u) = exp (log r / 10000) * costBound P u := by
    rw [costBound, mul_div_assoc, log_mul hr.ne' (div_pos h.pos (H_pos P)).ne',
      add_div, exp_add, costBound]
  rw [eq, sq, ← one_add_mul]
  exact mul_le_mul_of_nonneg_right
    (by linarith only [add_one_le_exp (log r / 10000), hlog])
    (costBound_pos P u).le

end Range

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
