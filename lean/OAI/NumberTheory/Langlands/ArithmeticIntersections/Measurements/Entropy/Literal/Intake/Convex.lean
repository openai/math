module

import Mathlib.Algebra.BigOperators.Ring.Finset
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Foot

/-!
If convex prices (origin-normalized) attain a limiting linear upper bound along the diagonal and
every positive axis, they converge to that linear functional in all directions.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal

open Filter Topology
open scoped Classical
set_option autoImplicit false

namespace Intake

variable {I T : Type} [Fintype I] {l : Filter T}

theorem converge (F : T → (I → ℝ) → ℝ) (e : I → ℝ)
    (zero : ∀ s, F s 0 = 0)
    (mid : ∀ s x y, 2 * F s (x+y) ≤ F s (x+x) + F s (y+y))
    (diag : ∀ d, Tendsto (fun s ↦ F s (fun _ ↦ d)) l (𝓝 (d * ∑ i, e i)))
    (solo : ∀ i d, 0 ≤ d → ∀ z, d * e i < z → ∀ᶠ s in l, F s (Pi.single i d) < z)
    (x : I → ℝ) : Tendsto (fun s ↦ F s x) l (𝓝 (∑ i, x i * e i)) := by
  let p (x : I → ℝ) := ∑ i, x i * e i
  have plus u v : p (u+v) = p u + p v := by simp [p, add_mul, Finset.sum_add_distrib]
  have up (x : I → ℝ) : ∀ z, p x < z → ∀ᶠ s in l, F s x < z := by
    obtain ⟨d, hd⟩ := (Set.finite_range x).bddBelow
    suffices ∀ (S : Finset I) (u : I → ℝ) b, (∀ i, b ≤ u i) → (∀ i ∉ S, u i = b) →
        ∀ z, p u < z → ∀ᶠ s in l, F s u < z from
      this Finset.univ x d (fun i ↦ hd (Set.mem_range_self i)) (by simp)
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro u b _ h z hz
      obtain rfl : u = fun _ ↦ b := funext fun i ↦ h i (by simp)
      exact (diag b).eventually_lt_const (by simpa [p, Finset.mul_sum] using hz)
    | @insert i S _ ih =>
      intro u b lo h z hz
      let v := Function.update u i b
      let c := u i - b
      let w : I → ℝ := Pi.single i c
      have uv : v + w = u := by
        ext j
        by_cases hj : j = i <;> simp [hj, v, w, c]
      have pay := plus v w
      rw [uv] at pay
      have iv := ih (v+v) (b+b)
        (fun j ↦ add_le_add (by by_cases hj : j = i <;> simp [v, hj, lo])
          (by by_cases hj : j = i <;> simp [v, hj, lo]))
        (fun j hj ↦ by
          by_cases e : j = i
          · simp [v, e]
          · simp [v, e, h j (by simp [hj, e])])
        (2*p v + z - p u) (by rw [plus]; linarith)
      have fee : p w = c * e i := by simp [p, w, Pi.single_apply, ite_mul]
      have hc : 0 ≤ c := sub_nonneg.mpr (lo i)
      filter_upwards [iv, solo i (c+c) (add_nonneg hc hc)
        (2*p w + z - p u) (by rw [add_mul]; linarith)] with s hv hw
      have m := mid s v w
      rw [uv, show w+w = Pi.single i (c+c) by rw [Pi.single_add]] at m
      linarith
  refine tendsto_order.2 ⟨fun z hz ↦ ?_, up x⟩
  filter_upwards [up (-x) (-z) (by simpa [p] using hz)] with s h
  let u := (1/2 : ℝ) • x
  have m := mid s u (-u)
  rw [add_neg_cancel, zero, ← neg_add, show u+u=x by unfold u; rw [← add_smul]; norm_num] at m
  linarith

end Intake
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal
