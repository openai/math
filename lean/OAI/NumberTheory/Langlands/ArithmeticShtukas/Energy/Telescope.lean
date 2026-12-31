module

public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Summation rule for approximate grade data with total repeat weight 1+2α. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Energy

open Filter Topology

theorem telescope {x y k α R ε : ℝ} (hx : x ≤ 0) (hk : 0 ≤ k)
    (ha : 0 ≤ α) (C : ℝ)
    (h : ∀ δ : ℝ, 0 < δ → ∃ (n : ℕ) (E L m err : ℕ → ℝ),
      E 0 = 0 ∧ E n = y ∧ L 0 = 0 ∧ L n = R ∧
      (∑ i ∈ Finset.range n, m i) = 1 + 2 * α ∧
      (∑ i ∈ Finset.range n, err i) ≤ C * δ ∧
      ∀ i, i < n →
        let gain := L (i+1) - L i
        E (i+1) - E i ≤ m i * x +
          4 * k * (R * m i - gain + 2 * err i) +
          3 * ε^2 * (8 * (k * gain))) :
    y ≤ x + k * R * (8 * α + 24 * ε^2) := by
  let p := x + k * R * (8 * α + 24 * ε^2)
  have t : Tendsto (fun δ => p + 8 * k * (C * δ)) (𝓝[>] 0) (𝓝 p) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    have u : Tendsto id (𝓝 (0:ℝ)) (𝓝 0) := tendsto_id
    simpa using ((u.const_mul C).const_mul (8 * k)).const_add p
  refine ge_of_tendsto t ?_
  filter_upwards [self_mem_nhdsWithin] with δ hd
  obtain ⟨n, E, L, m, err, e, y', l, r, mass, small, step⟩ := h δ hd
  have g := Finset.sum_le_sum (s := Finset.range n)
    (fun i hi => step i (Finset.mem_range.mp hi))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at g
  rw [Finset.sum_sub_distrib (f := fun i => R * m i),
    ← Finset.mul_sum, mass, Finset.sum_range_sub, Finset.sum_range_sub,
    y', e, l, r, sub_zero, sub_zero] at g
  unfold p
  linarith only [g, mul_le_mul_of_nonneg_left small hk,
    mul_nonpos_of_nonneg_of_nonpos ha hx]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Energy
