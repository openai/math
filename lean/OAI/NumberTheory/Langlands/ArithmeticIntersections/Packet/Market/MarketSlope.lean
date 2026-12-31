module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Market

/-!
# Triangle rank to first order

At small profile scale the market laws immediately give the linearized
triangle rank. This module serves P1 energy and P9 convolution.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set Filter TimeGroup
open scoped Topology NNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]

/-- First-order triangle rank for a fixed profile at positive widths. -/
theorem Market.tendsto_zero {N} (h : Market (G := G) N)
    {f : Profile G} (hf : f.Jordan) {d e : ℝ} (hd : 0 < d) (he : 0 < e) :
    Tendsto (fun t : ℝ≥0 => N (t • f) d e / t) (𝓝[>] 0)
      (𝓝 (d * f.mass + e * f.moment)) := by
  let L := d * f.mass + e * f.moment
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨C, hC⟩ := h.growth hf (ε / 2 / (d + e)) (by positivity)
  have ht (a : ℝ) : Tendsto (fun t : ℝ≥0 => a * t) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((NNReal.continuous_coe.tendsto 0).mono_left nhdsWithin_le_nhds).const_mul a
  filter_upwards [self_mem_nhdsWithin, (ht C).eventually (gt_mem_nhds (add_pos hd he)),
    (ht L).eventually (gt_mem_nhds (mul_pos hd he))] with t ht hCt hLt
  have tp : 0 < (t : ℝ) := NNReal.coe_pos.mpr ht
  have long : C ≤ d / t + e / t := by rw [← add_div]; exact (le_div_iff₀ tp).mpr hCt.le
  have small : L / t ≤ d / t * (e / t) := by
    rw [div_mul_div_comm, ← div_div]
    exact div_le_div_of_nonneg_right ((le_div_iff₀ tp).mpr hLt.le) tp.le
  have hscale := h.smul f t (d / t) (e / t)
  rw [mul_div_cancel₀ _ tp.ne', mul_div_cancel₀ _ tp.ne'] at hscale
  have hv := hC _ _ (by positivity : 0 ≤ d / (t : ℝ)) (by positivity) long
  rw [show (d / t) * f.mass + (e / t) * f.moment = L / t by unfold L; ring,
    min_eq_right small, ← add_div, ← mul_div_assoc, div_mul_cancel₀ _ (add_pos hd he).ne'] at hv
  change dist _ L < ε
  rw [Real.dist_eq]
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  apply (div_le_div_iff_of_pos_right tp).mp
  rw [← abs_of_pos tp, ← abs_div, abs_of_pos tp, sub_div, hscale, sq,
    mul_assoc, mul_div_cancel_left₀ _ tp.ne', mul_div_cancel_left₀ _ tp.ne']
  exact hv

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
