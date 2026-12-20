module

public import OAI.NumberTheory.HeckeWeil.AR.Rank
public import Mathlib.Topology.Order.LiminfLimsup

open OAI.NumberTheory.HeckeWeil.AR Filter Topology

namespace OAI.NumberTheory.BSD

variable {L : Type*} [RankLat L] {F : Filter L}

/-- Cluster point with asymptotic containment. -/
public structure IsMeetCluster (F : Filter L) (x : L) : Prop where
  clusterPt : ClusterPt x F
  tendsto_gap : Tendsto (gap x) F (𝓝 0)

private theorem bounded_len : IsBoundedUnder (· ≥ ·) F len :=
  isBoundedUnder_of_eventually_ge (.of_forall len_nonneg)

/-- Existence of meet cluster points for proper meet-stable filters. -/
public theorem exists_meetCluster [F.NeBot]
    (h : Tendsto (fun p => p.1 ⊓ p.2) (F ×ˢ F) F) :
    ∃ x, IsMeetCluster F x := by
  -- Narrow the filter to force singleton limiting length, as small as possible.
  let d := liminf len F
  have hd : MapClusterPt d F len :=
    .liminf
      (isBoundedUnder_of_eventually_le (.of_forall len_le_total)).isCoboundedUnder_ge
      bounded_len
  let G := comap len (𝓝 d) ⊓ F
  have : G.NeBot := neBot_inf_comap_iff_map'.mpr hd
  have hG : G ≤ F := inf_le_right
  have hlenG : Tendsto len G (𝓝 d) := tendsto_iff_comap.mpr inf_le_left

  -- On taking meets, length has no room to drop.
  have gap0 : Tendsto (fun p => gap p.1 p.2) (G ×ˢ F) (𝓝 0) := by
    have h₁ : Tendsto (fun p => len p.1) (G ×ˢ F) (𝓝 d) :=
      hlenG.comp tendsto_fst
    have h₂ : Tendsto (fun p => len (p.1 ⊓ p.2)) (G ×ˢ F) (𝓝 d) := by
      apply tendsto_order.2
      constructor
      · intro a ha
        exact (h.mono_left (prod_mono hG le_rfl)).eventually
          (eventually_lt_of_lt_liminf ha bounded_len)
      · intro a ha
        exact ((tendsto_order.1 h₁).2 a ha).mono fun _ => lt_of_le_of_lt (len_mono inf_le_left)
    simpa only [sub_self] using! h₁.sub h₂

  -- Thus G converges.
  have hc : Cauchy G := by
    refine ⟨inferInstance, tendsto_id'.mp (tendsto_uniformity_iff_dist_tendsto_zero.mpr ?_)⟩
    have h₁ := gap0.mono_left (prod_mono le_rfl hG)
    simpa only [add_zero, dist_eq_d1] using! h₁.add (h₁.comp tendsto_prod_swap)
  obtain ⟨x, hx⟩ := cauchy_iff_exists_le_nhds.mp hc
  refine ⟨x, (ClusterPt.of_le_nhds hx).mono hG, ?_⟩

  -- Bound gap(x, y) using some z close to x (via G).
  have h₁ : Tendsto Prod.fst (G ×ˢ F) (𝓝 x) := tendsto_fst.mono_right hx
  have h₂ : Tendsto (fun p => gap x p.1 + gap p.1 p.2) (G ×ˢ F) (𝓝 0) := by
    simpa only [gap_self, add_zero] using
      ((tendsto_const_nhds (x := x)).gap h₁).add gap0
  rw [← map_snd_prod G F, tendsto_map'_iff]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₂
    (fun _ => gap_nonneg _ _) (fun _ => gap_triangle ..)

namespace IsMeetCluster

variable {x y : L}

public theorem le (hx : IsMeetCluster F x) (hy : ClusterPt y F) : x ≤ y :=
  gap_eq_zero.mp (eq_of_nhds_neBot (hy.map
    (continuous_const.gap continuous_id).continuousAt hx.tendsto_gap))

public theorem isLeast (hx : IsMeetCluster F x) :
    IsLeast {y | ClusterPt y F} x :=
  ⟨hx.clusterPt, fun _ => hx.le⟩

public theorem liminf_len (hx : IsMeetCluster F x) :
    liminf len F = len x := by
  have : F.NeBot := hx.clusterPt.neBot.mono inf_le_right
  have hu := (isBoundedUnder_of_eventually_le (f := F) (.of_forall len_le_total))
  apply le_antisymm
  · apply MapClusterPt.liminf_le _ bounded_len
    exact hx.clusterPt.map continuous_id.len.continuousAt le_rfl
  · apply (le_liminf_iff hu.isCoboundedUnder_ge bounded_len).mpr
    intro b hb
    have ht := (tendsto_order.mp hx.tendsto_gap).2 _ (sub_pos.mpr hb)
    filter_upwards [ht] with z hz
    exact (sub_lt_sub_iff_left _).mp ((sub_le_gap x z).trans_lt hz)

/-- In particular any length cap frequently reachable by approximations
also bounds the least cluster point. -/
public theorem len_le (hx : IsMeetCluster F x) {b : ℝ}
    (h : ∃ᶠ y in F, len y ≤ b) : len x ≤ b :=
  hx.liminf_len ▸ liminf_le_of_frequently_le h bounded_len

end IsMeetCluster

end OAI.NumberTheory.BSD
