module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LatWindow
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionRanked
import Mathlib.Topology.MetricSpace.Antilipschitz

/-!
# Interval completeness of lattices
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open scoped Ac

variable {R : Arith} (v : R.Place)

theorem rdist_grow (a b : ℝ) (A : R.Bundle) (X Y : Sb (v.reduce a b A.obj)) :
    rdist (v.grow a b A X) (v.grow a b A Y) = rdist X Y / v.weight := by
  rw [rdist_eq, ← grow_sup, ← grow_inf, rank_grow, rank_grow, add_sub_add_left_eq_sub,
    len, len, ← sub_div, rdist_eq, rk_sb, rk_sb]

open Set Filter
open scoped NNReal Topology

instance [Complete R] (A : R.Bundle) : RankCC (v.Lat A) := by
  let := Ranked.metricSpace (v.Lat A)
  let : OrderClosedTopology (v.Lat A) := RankMetric.orderClosedTopology _
  apply RankMetric.rankCC
  intro x y
  obtain ⟨a, hx⟩ := x.exists_scalar_le
  obtain ⟨b, hy⟩ := y.exists_le_scalar
  let f := v.grow a b A
  let w : ℝ≥0 := ⟨v.weight, v.weight_pos.le⟩
  have hf : AntilipschitzWith w f := by
    apply AntilipschitzWith.of_le_mul_dist
    intro u z
    rw [dist_eq_rdist, dist_eq_rdist, rdist_grow]
    exact (mul_div_cancel₀ _ v.weight_pos.ne').symm.le
  have hk : LipschitzWith w⁻¹ f := by
    apply LipschitzWith.of_dist_le_mul
    intro u z
    rw [dist_eq_rdist, dist_eq_rdist, rdist_grow, NNReal.coe_inv, div_eq_inv_mul]
    exact le_rfl
  have sub : Icc x y ⊆ range f := by
    intro z h
    obtain ⟨t,ht⟩ := (v.growEquiv a b A).surjective
      ⟨z, le_trans (Lat.scalar_mono (min_le_left ..)) (hx.trans h.1), h.2.trans hy⟩
    exact ⟨t, congrArg Subtype.val ht⟩
  intro l hl hl'
  obtain ⟨z, _, hz⟩ := hf.isComplete_range hk.uniformContinuous _ hl
    (hl'.trans (principal_mono.mpr sub))
  have := hl.1
  exact ⟨z, isClosed_Icc.mem_of_tendsto (show Tendsto id l _ from tendsto_id'.mpr hz)
    (le_principal_iff.mp hl'), hz⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
