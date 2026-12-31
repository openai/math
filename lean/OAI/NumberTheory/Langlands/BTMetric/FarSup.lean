module

public import OAI.NumberTheory.Langlands.BTMetric.Interval

/-! Asymptotic isometry also preserves lattice operations asymptotically. -/

public section

namespace OAI.NumberTheory.Langlands.BTMetric
open Filter Topology
variable {X : Type*} [Lattice X] [Ranked X] [BT X] [MetricSpace X] [BTMetric X]
  {Y : Type*} [Lattice Y] [Ranked Y] [BT Y] [MetricSpace Y] [BTMetric Y]

omit [Ranked X] [BT X] [MetricSpace X] [BTMetric X] in
lemma sup_error_le {f : X → Y} (hf : Monotone f) (x y : X) :
    dist (f x ⊔ f y) (f (x ⊔ y)) ^ 2 ≤
      dist (f (x ⊔ y)) (f (x ⊓ y)) ^ 2 - dist (f x) (f y) ^ 2 := by
  have h₁ : f (x ⊓ y) ≤ f x ⊓ f y := le_inf (hf inf_le_left) (hf inf_le_right)
  have h₂ : f x ⊓ f y ≤ f x ⊔ f y := inf_le_left.trans le_sup_left
  have h₃ : f x ⊔ f y ≤ f (x ⊔ y) := sup_le (hf le_sup_left) (hf le_sup_right)
  have h := dist_sq_add_le_of_le h₂ h₃
  rw [dist_comm (_ ⊓ _) (_ ⊔ _), dist_sup_inf] at h
  rw [dist_comm (f (x ⊔ y))]
  linarith [dist_sq_add_le_of_le h₁ (h₂.trans h₃),
    sq_nonneg (dist (f (x ⊓ y)) (f x ⊓ f y))]


lemma sup_tendsto {f : ℝ → X → Y} {c : ℝ} (hf : ∀ t, Monotone (f t))
    (h : ∀ x y, Tendsto (fun t => dist (f t x) (f t y) / t) atTop (𝓝 (dist x y / c)))
    (x y : X) :
    Tendsto (fun t => dist (f t x ⊔ f t y) (f t (x ⊔ y)) / t) atTop (𝓝 0) := by
  have H := ((h (x ⊔ y) (x ⊓ y)).pow 2).sub ((h x y).pow 2)
  rw [dist_sup_inf, sub_self] at H
  have Hr := H.sqrt
  rw [Real.sqrt_zero] at Hr
  refine squeeze_zero' ?_ ?_ Hr
  · exact (eventually_ge_atTop (0 : ℝ)).mono fun t ht => div_nonneg dist_nonneg ht
  · filter_upwards with t
    apply Real.le_sqrt_of_sq_le
    rw [div_pow, div_pow, div_pow, ← sub_div]
    exact div_le_div_of_nonneg_right (sup_error_le (hf t) _ _) (sq_nonneg _)

end OAI.NumberTheory.Langlands.BTMetric
