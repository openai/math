module

public import Mathlib.Topology.MetricSpace.Ultra.Basic
public import Mathlib.Topology.UniformSpace.Cauchy
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Successive approximation
-/

public section

namespace OAI.ArithmeticGeometry.Langlands.Sen

open Filter Topology

/-- Iterate an improvement step in a complete ultrametric space.
The closed condition `P x r` represents approximation at scale `r`. -/
theorem iterate {X : Type*} [PseudoMetricSpace X] [IsUltrametricDist X] [CompleteSpace X]
    (P : X → ℝ → Prop) {c B R : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hR : 0 ≤ R)
    (hclosed : IsClosed {z : X × ℝ | P z.1 z.2})
    (x : X) (hx : P x R)
    (step : ∀ y r, 0 < r → r ≤ R → P y r → ∃ z, P z (c*r) ∧ dist y z ≤ B*r) :
    ∃ z, P z 0 ∧ dist x z ≤ B*R := by
  rcases hR.eq_or_lt with rfl | hR'
  · exact ⟨x, hx, by simp⟩
  have hb : 0 ≤ B*R := by
    obtain ⟨_, _, h⟩ := step _ _ hR' le_rfl hx
    exact dist_nonneg.trans h
  let r (n : ℕ) := R * c ^ n
  let D (n : ℕ) := {y // P y (r n)}
  have next (n : ℕ) (y : D n) :
      ∃ z : D (n+1), dist y.val z.val ≤ B * R * c ^ n := by
    have hle : r n ≤ R := mul_le_of_le_one_right hR (pow_le_one₀ hc0.le hc1.le)
    obtain ⟨z, hz, he⟩ := step y.val (r n) (by unfold r; positivity) hle y.property
    rw [mul_assoc]
    refine ⟨⟨z, ?_⟩, he⟩
    have : r (n+1) = c * r n := by
      unfold r
      rw [pow_succ', mul_left_comm]
    rwa [this]
  choose f hf using next
  let u (n : ℕ) : D n := Nat.rec ⟨x, by simpa [r]⟩ f n
  let y (n : ℕ) := (u n).val
  have hstep n : dist (y n) (y (n+1)) ≤ B * R * c ^ n := hf n (u n)
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric c _ hc1 hstep)
  refine ⟨z, ?_, ?_⟩
  · have hr : Tendsto r atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc0.le hc1).const_mul R
    exact hclosed.mem_of_tendsto (hz.prodMk_nhds hr)
      (Eventually.of_forall fun n ↦ (u n).property)
  · apply le_of_tendsto' (tendsto_const_nhds.dist hz)
    intro n
    induction n with
    | zero => change dist x x ≤ _; rwa [dist_self]
    | succ n ih =>
      exact (IsUltrametricDist.dist_triangle_max _ _ _).trans
        (max_le ih ((hstep n).trans
          (mul_le_of_le_one_right hb (pow_le_one₀ hc0.le hc1.le))))

end OAI.ArithmeticGeometry.Langlands.Sen
