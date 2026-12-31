module

public import OAI.NumberTheory.Langlands.CAT0Defs
public import Mathlib.Analysis.Real.Sqrt
import OAI.NumberTheory.Langlands.CAT0Mean

/-!
# A CAT(0) cloud inequality
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.LAND.Geometry

open NumberTheory.Langlands

open Finset

/-- A cloud of pairs (pᵢ,qᵢ). Distance within pair D,
distance across pairs E, mutual p-distances squared ≤ 2*A.
Getting arbitrarily many such pairs forces D ≤ √A + E. -/
theorem pack {A D E : ℝ} (he : 0 ≤ E)
    (h : ∀ n : ℕ, ∃ (X : Type) (_ : MetricSpace X) (_ : CAT0 X)
      (_ : CompleteSpace X) (p q : Fin (n+1) → X),
      (∀ i j, dist (p i) (p j)^2 ≤ 2*A) ∧
      (∀ i, dist (p i) (q i) = D) ∧
      (∀ i j, i ≠ j → dist (p i) (q j) = E)) :
    D ≤ √A + E := by
  by_contra! bad
  have pos : 0 < (D - √A)^2 - E^2 := by
    exact sub_pos.mpr (pow_lt_pow_left₀ (by linarith) he (by decide))
  obtain ⟨n, hn⟩ := exists_nat_gt (D^2 / ((D - √A)^2 - E^2))
  obtain ⟨X, _, _, _, p, q, hp, hd, hc⟩ := h n
  obtain ⟨b, hb⟩ := exists_isGeoMean (geoWeights_one univ_nonempty) p
  obtain ⟨i, _, hi⟩ := exists_min_image univ (fun i => dist b (p i)^2) univ_nonempty
  have close : dist b (p i) ≤ √A := by
    have hv := hb.variance (p i)
    simp only [geoEnergy, one_mul, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at hv
    have lo : ∑ _j : Fin (n+1), dist b (p i)^2 ≤ ∑ j, dist b (p j)^2 := sum_le_sum hi
    have up := sum_le_sum (s := univ) (fun j _ => hp i j)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at lo up
    apply Real.le_sqrt_of_sq_le
    exact le_of_mul_le_mul_left (by linarith only [hv, lo, up])
      (show (0:ℝ) < ↑(n+1) by positivity)
  have ub : ((n:ℝ) + 1) * dist b (q i)^2 ≤ D^2 + ((n:ℝ)+1) * E^2 := by
    have hv := hb.variance (q i)
    have hp0 := geoEnergy_nonneg (s := univ) (w := fun _ => 1) (fun _ _ => zero_le_one) p b
    simp only [geoEnergy, one_mul, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one] at hv hp0
    refine (le_add_of_nonneg_left hp0).trans (hv.trans ?_)
    calc
      _ ≤ ∑ j, ((if j = i then D^2 else 0) + E^2) := by
        apply sum_le_sum
        intro j _
        rw [dist_comm]
        split
        · next e => rw [e, hd]; exact le_add_of_nonneg_right (sq_nonneg E)
        · next e => rw [hc j i e, zero_add]
      _ = _ := by simp [sum_add_distrib]

  have far : D - √A ≤ dist b (q i) := by
    have t := dist_triangle (p i) b (q i)
    rw [hd, dist_comm (p i)] at t
    linarith
  have lb : ((n:ℝ) + 1) * (D - √A)^2 ≤ ((n:ℝ) + 1) * dist b (q i)^2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) far 2) (by positivity)
  linarith only [lb, ub, pos, (div_lt_iff₀ pos).mp hn]

end OAI.ArithmeticGeometry.Langlands.LAND.Geometry
