module

public import OAI.NumberTheory.Beal.Edwards.Klein

import OAI.NumberTheory.Beal.Tactic.PackedRing
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Positivity

/-!
# Lifting to a point of the real plane (see Form for context/credits)

On the line segment from (1,0) to (1,b), b = ±0.6, X changes sign. Choose
b such that Z/z is positive along the segment (past the starting point).
Let r be its nonnegative twelfth root. To realize (z,y,-x), x ≥ 0, solve
X + r^30 x = 0 along the segment, then scale down by r.
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Edwards

private lemma segment (b t z : ℝ) (hb : |b| ≤ 0.6) (h : 0 < -b / z)
    (ht : t ∈ Set.Ioo 0 1) : 0 < Z ⟨1,b*t⟩ / z := by
  have ht0 := ht.1
  have hv : |b*t| ≤ 0.6 := by
    rw [abs_mul, abs_of_pos ht0]
    exact (mul_le_of_le_one_right (abs_nonneg b) ht.2.le).trans hb
  have aux (k : ℕ) : |(b*t)^k| ≤ 0.6^k := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hv _
  have pos : 0 < 1 + 11 * (b*t)^5 - (b*t)^10 := by
    linarith only [(abs_le.mp (aux 5)).1, (abs_le.mp (aux 10)).2]
  have e : Z ⟨1,b*t⟩ / z = 1728 * (-b / z * t) * (1 + 11 * (b*t)^5 - (b*t)^10) := by
    dsimp only [Z]
    rw [div_eq_mul_inv, div_eq_mul_inv]
    packed_ring
  rw [e]
  exact mul_pos (mul_pos (by norm_num) (mul_pos h ht0)) pos

private lemma X_dil (a : ℝ) (P : Point) : X (dil a P) = a^30 * X P := by
  dsimp only [X, dil]
  packed_ring

public lemma lift_real {z y x : ℝ} (hz : z ≠ 0) (hx : 0 ≤ x)
    (eqn : z^5 + y^3 + x^2 = 0) :
    ∃ P : Point, Z P = z ∧ Y P = y ∧ X P = -x := by
  obtain ⟨b, bs, bz, endpt⟩ :
      ∃ b : ℝ, |b| ≤ 0.6 ∧ 0 < -b / z ∧ 0 < X ⟨1,b⟩ := by
    rcases hz.lt_or_gt with h | h
    · exact ⟨0.6, by norm_num, div_pos_of_neg_of_neg (by norm_num) h, by norm_num [X]⟩
    · exact ⟨-0.6, by norm_num, div_pos (by norm_num) h, by norm_num [X]⟩
  let p (t : ℝ) : Point := ⟨1,b*t⟩
  let r (t : ℝ) := (Z (p t) / z) ^ ((12:ℝ)⁻¹)
  let g (t : ℝ) := X (p t) + (r t)^30 * x
  have cont : Continuous g := by
    have cz : Continuous fun t => Z (p t) := by dsimp only [Z,p]; fun_prop
    have cx : Continuous fun t => X (p t) := by dsimp only [X,p]; fun_prop
    have cr : Continuous r := (cz.div_const z).rpow_const (fun _ => Or.inr (by norm_num))
    exact cx.add ((cr.pow 30).mul continuous_const)

  have h0 : g 0 < 0 := by norm_num [g,r,p,Z,X]
  have h1 : 0 < g 1 := add_pos_of_pos_of_nonneg (by simpa [p] using endpt)
    (mul_nonneg ((by decide : Even 30).pow_nonneg _) hx)
  obtain ⟨t, ht, gt⟩ := intermediate_value_Ioo zero_le_one cont.continuousOn
    (show 0 ∈ Set.Ioo (g 0) (g 1) from ⟨h0, h1⟩)
  have hp : 0 < Z (p t) / z := segment b t z bs bz ht
  have hr : r t ≠ 0 := (Real.rpow_pos_of_pos hp _).ne'
  let P := dil ((r t)⁻¹) (p t)
  have hZ : Z P = z := by
    have e : r t ^ 12 = Z (p t) / z := Real.rpow_inv_natCast_pow hp.le (by decide)
    unfold P
    rw [Z_dil, inv_pow, ← (eq_div_iff hz).mp e,
      inv_mul_cancel_left₀ (pow_ne_zero _ hr)]
  have hX : X P = -x := by
    have e : X (p t) = r t ^ 30 * (-x) := by
      rw [mul_neg]
      exact eq_neg_of_add_eq_zero_left gt
    unfold P
    rw [X_dil, inv_pow, e, inv_mul_cancel_left₀ (pow_ne_zero _ hr)]
  refine ⟨P, hZ, ?_, hX⟩
  apply (by decide : Odd 3).strictMono_pow.injective
  have syz := syzygy P
  rw [hZ,hX,neg_sq] at syz
  exact add_left_cancel (add_right_cancel (syz.trans eqn.symm))

end OAI.NumberTheory.Beal.Edwards
