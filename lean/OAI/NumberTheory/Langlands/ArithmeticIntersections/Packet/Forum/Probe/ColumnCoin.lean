module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Forum.Column
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Forum.Probe.CoinProbe
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space.Gauge.Catalyst
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ThinLimits
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CellOps

/-!
# The catalyst from proxy and column estimates
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set _root_.Filter TimeGroup _root_.MeasureTheory
open scoped Topology NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
  [SecondCountableTopology G] [T2Space G]
variable {ι : Type} [LinearOrder ι] [NoMinOrder ι] {S : Space}

namespace Forum.Probe

variable {T : Forum G ι S} {j : ι} {p : Pack} {z : TimeGroup G} (P : Probe T j p z)
variable {r : ℝ} {B : Cut S} {Z : Strip G → Cut S}

private theorem cell_lower (b : (T.gauge j).Flat B) (a : Apart p.wire B)
    {c : Cell G} (g : T.good p 1 c)
    (hr : r < c.tv) (hr₀ : 0 ≤ r) (hr' : r ≤ scale z)
    (h : ∀ᶠ s in c.tiny, P.U s ⊗ᵤ B ≤ Z s ∧ (T.gauge j).Paid (Z s)) :
    c.massScale.Le (fun s => (p.size * r * B.rk) * s.mass)
      (fun s => (T.gauge j).cash (Z s) + coin z s * (Z s).rk) := by
  obtain ⟨K, hK, lower⟩ := T.column_error p (c.jordan_strip 1)
    ((lt_div_iff₀ c.area_pos).mp hr) (mul_nonneg hr₀ c.area_pos.le)
  refine (((c.massScale.tendsto_zero (P.book.tiny g)).mul_const B.rk).const_mul K).le.transfer ?_
  filter_upwards [c.eventually_tiny_cell, c.tendsto_age_tiny.mono_right nhdsWithin_le_nhds
    (ge_mem_nhds zero_lt_one), h] with s cs age m
  let d : ℝ≥0 := ⟨s.age, s.pos.le⟩
  have prof : d • c.strip 1 = s.profile := by rw [c.strip_smul, ← cs]; rfl
  have rate : (d : ℝ) * (r * c.area) = r * s.mass := by
    rw [Strip.mass_eq, cs]; change s.age * _ = _; ring
  have k := lower (a := d) s.pos age b a m.2
  rw [prof, rate] at k
  have miss : (P.X s ⊗ᵤ B).gap (Z s) ≤ P.book.err s * s.mass * B.rk := by
    refine (Cut.gap_mono le_rfl m.1).trans ?_
    rw [(P.x s).gap_tensor (P.u s) a]
    exact mul_le_mul_of_nonneg_right ((Cut.gap_le_dist ..).trans (P.quote s).dist_le) B.rk_nonneg
  have k' := k.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left miss hK))
  have le : r * s.mass * (Z s).rk ≤ coin z s * (Z s).rk :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr' s.mass_pos.le) (Z s).rk_nonneg
  linear_combination k' + le

theorem catalyst (b : (T.gauge j).Flat B) (a : Apart p.wire B) :
    (T.gauge j).Catalyst (coinScale z) (fun s => P.U s ⊗ᵤ B) := by
  have paid := (T.gauge j).paid_flat b
  refine ⟨.of_forall fun s => P.packet_paid s paid a, fun {Z} h => ?_⟩
  refine IsScale.Le.to_coin ((P.packet_upper paid a).trans ?_)
  rw [(T.gauge j).cash_flat b, zero_add]
  have id : Tendsto (fun r => r) (𝓝[<] (scale z)) (𝓝 (scale z)) :=
    tendsto_id.mono_right nhdsWithin_le_nhds
  apply (massScale z).le_of_close_left ((id.const_mul p.size).mul_const B.rk)
  filter_upwards [self_mem_nhdsWithin, id (le_mem_nhds (scale_pos z))] with r hr hr₀
  apply massScale_of_tiny
  have k := (Strip.tendsto_moment_div_mass z).eventually (eventually_gt_nhds hr)
  filter_upwards [eventually_thin.mp k, eventually_thin.mp h, (T.fine p 1).eventually z]
    with c kc hc gc
  change r < scale z at hr
  refine P.cell_lower b a gc ?_ hr₀ hr.le hc
  obtain ⟨s, lt, eq⟩ := (kc.and c.eventually_tiny_cell).exists
  change r < s.profile.moment / s.mass at lt
  rwa [Strip.profile_moment, mul_div_cancel_right₀ _ s.mass_pos.ne', eq] at lt

end Forum.Probe
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
