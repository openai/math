module

public import OAI.NumberTheory.Langlands.CAT0Basic
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Ptolemy from two applications of comparison

As in Paper 7 we use the two-fraction inequality with ratios `uv` and `u/v`.
Optimize the bound on the cross term with two ordinary discriminants.
-/

namespace OAI.NumberTheory.Langlands.CAT0

private lemma quad {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ u : ℝ, 0 < u → 2*u*c ≤ a^2 + u^2*b^2) :
    c ≤ a*b := by
  rcases le_total c 0 with hc | hc
  · exact hc.trans (by positivity)
  have e : discrim (b^2) (-2*c) (a^2) ≤ 0 := by
    apply discrim_le_zero
    intro u
    rcases lt_or_ge 0 u with hu | hu
    · linear_combination h u hu
    · have p : 0 ≤ (-2*c)*u := mul_nonneg_of_nonpos_of_nonpos (by linarith) hu
      linear_combination p + sq_nonneg (b*u) + sq_nonneg a
  apply le_of_sq_le_sq _ (by positivity)
  unfold discrim at e
  linear_combination e/4

private lemma optimize {a b c d x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : ∀ u v : ℝ, 0 < u → 0 < v →
      2*u*v*x ≤ v*a^2 + u*b^2 + u*v^2*c^2 + u^2*v*d^2) :
    x ≤ a*d + b*c := by
  apply sub_le_iff_le_add'.mp
  apply quad hb hc
  intro v hv
  have l : v * (v*x - (b^2 + v^2*c^2)/2) ≤ (v*a)*(v*d) := by
    apply quad (by positivity) (by positivity)
    intro u hu
    linear_combination v * h u v hu hv
  apply (mul_le_mul_iff_right₀ hv).mp
  linear_combination 2*l

variable {X : Type*} [PseudoMetricSpace X] [CAT0 X]

public theorem ptolemy (a b c d : X) :
    dist a c * dist b d ≤ dist a b * dist c d + dist a d * dist c b := by
  apply optimize dist_nonneg dist_nonneg dist_nonneg dist_nonneg
  intro u v hu hv
  let A := (1+u*v)⁻¹
  let B := (v+u)⁻¹
  have a0 : 0 < A := by unfold A; positivity
  have b0 : 0 < B := by unfold B; positivity
  have e : 1-u*v*A = A := sub_eq_iff_eq_add.mpr (by
    rw [← one_add_mul]; exact (mul_inv_cancel₀ (by positivity)).symm)
  have f : 1-u*B = v*B := sub_eq_iff_eq_add.mpr (by
    rw [← add_mul]; exact (mul_inv_cancel₀ (by positivity)).symm)
  have h := (sq_nonneg _).trans (dist_interp_interp_sq_le a c b d (s := u*v*A) (t := u*B)
    (by positivity) (sub_nonneg.mp (by rw [e]; exact a0.le))
    (by positivity) (sub_nonneg.mp (by rw [f]; positivity)))
  rw [e,f] at h
  apply (mul_le_mul_iff_right₀ (mul_pos a0 b0)).mp
  linear_combination h + u*v*sq_nonneg (A*dist a c - B*dist b d)

end OAI.NumberTheory.Langlands.CAT0
