module

public import OAI.NumberTheory.Langlands.BTMetric

/-! Interval diameter forces monotone isometries to preserve lattice operations. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BTMetric

variable {X : Type*} [Lattice X] [Ranked X] [BT X] [MetricSpace X] [BTMetric X]
  {Y : Type*} [Lattice Y] [Ranked Y] [BT Y] [MetricSpace Y] [BTMetric Y]

theorem dist_sq_add_le_of_le {x y z : X} (h : x ≤ y) (k : y ≤ z) :
    dist x y ^ 2 + dist y z ^ 2 ≤ dist x z ^ 2 := by
  have t := dist_sup_add_dist_inf x y z y
  rw [sup_eq_right.mpr h, inf_eq_left.mpr h, sup_eq_left.mpr k,
    inf_eq_right.mpr k, dist_self, zero_pow (by decide), add_zero, add_comm] at t
  exact t

theorem eq_of_interval_dist_ge {x y a b : X} (ha : a ≤ x) (h : x ≤ y)
    (hb : y ≤ b) (hg : dist a b ≤ dist x y) :
    x = a ∧ y = b := by
  have t : dist a x ^ 2 + dist y b ^ 2 ≤ 0 := by
    linarith [dist_sq_add_le_of_le h hb, dist_sq_add_le_of_le ha (h.trans hb),
      pow_le_pow_left₀ dist_nonneg hg 2]
  obtain ⟨h₁, h₂⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp
    (t.antisymm (add_nonneg (sq_nonneg _) (sq_nonneg _)))
  exact ⟨(dist_eq_zero.mp (sq_eq_zero_iff.mp h₁)).symm, dist_eq_zero.mp (sq_eq_zero_iff.mp h₂)⟩

theorem map_inf_sup_of_dist {f : X → Y} (hm : Monotone f)
    (hd : ∀ x y, dist (f x) (f y) ≤ dist x y) {x y : X}
    (he : dist (f x) (f y) = dist x y) :
    f (x ⊓ y) = f x ⊓ f y ∧ f (x ⊔ y) = f x ⊔ f y := by
  have h : dist (f (x ⊓ y)) (f (x ⊔ y)) ≤ dist (f x ⊓ f y) (f x ⊔ f y) := by
    rw [dist_comm, dist_comm _ (f x ⊔ f y)]
    exact (hd _ _).trans (by rw [dist_sup_inf, dist_sup_inf, he])
  obtain ⟨h₁, h₂⟩ := eq_of_interval_dist_ge
    (le_inf (hm inf_le_left) (hm inf_le_right)) (inf_le_left.trans le_sup_left)
    (sup_le (hm le_sup_left) (hm le_sup_right)) h
  exact ⟨h₁.symm, h₂.symm⟩

end OAI.NumberTheory.Langlands.BTMetric
