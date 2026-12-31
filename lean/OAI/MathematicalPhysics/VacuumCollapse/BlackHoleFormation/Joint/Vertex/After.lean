module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Vertex.Witness
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WorldCrossing
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGlobalAPI

/-!
# The chamber end in globally hyperbolic subregions

The tail (whole closed disk) is after any Cauchy set, and outside
the past of any compact set.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Vertex

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter
open scoped Topology

open SmoothBranching

open SmoothBranching.World SmoothBranching.Lor

variable {w : Workspace} (hw : w.Frame) {U : Set w.N}
include hw

lemma inDisk : w.I ∈ Tip.approach w.ic :=
  mem_map.mpr (mem_of_superset Tip.iCoords_endI hw.ibox.mapsTo_symm)

lemma time_top : Tendsto w.τ (Tip.approach w.ic) atTop := by
  rw [Tip.approach, tendsto_map'_iff]
  have h : Tendsto (fun p : V 4 => p 0) Tip.endI atTop :=
    tendsto_comap.mono_left inf_le_left
  exact h.congr' (eventuallyEq_of_mem Tip.iCoords_endI fun p hp =>
    congrArg (· 0) (hw.ibox.right_inv hp).symm)

private lemma cont : ContinuousOn w.τ w.I :=
  (continuous_apply 0).comp_continuousOn hw.ibox.continuousOn

lemma outside {C : Set w.N} (hc : IsCompact C) : Cᶜ ∈ Tip.approach w.ic := by
  obtain ⟨b, hb⟩ := ((hc.inter_right hw.ibox.closed).image_of_continuousOn
    ((cont hw).mono inter_subset_right)).bddAbove
  filter_upwards [inDisk hw, (time_top hw).eventually (eventually_gt_atTop b)] with x hx lt
  exact fun he => lt.not_ge (hb ⟨x, ⟨he, hx⟩, rfl⟩)

variable [PathTheory]
variable (hi : w.I ⊆ U) (ho : IsOpen U) (gh : w.g.GH U)

include hi ho in
private lemma earlier {y : w.N} (hy : y ∈ w.I) (ht : w.τ y ≠ 0) :
    ∃ z ∈ w.I, w.g.Causal U z y ∧ w.τ z < w.τ y := by
  have hstart := lt_of_le_of_ne (hw.start_of_I hy)
    (Ne.symm (mt (hw.start_i hy).mp ht))
  have nhw : w.W ∈ 𝓝 y :=
    mem_of_superset (hw.regular.isOpen.mem_nhds (hw.i_subset hy)) (hw.PD.trans hw.DW)
  let D := (U ∩ w.W) ∩ {z | 0 < w.start z ∧ w.h.TemporalAt w.τ z}
  have hd : D ∈ 𝓝 y := by
    refine inter_mem (inter_mem (ho.mem_nhds (hi hy)) nhw) ?_
    rw [← nhdsWithin_eq_nhds.mpr nhw]
    exact ((hw.start_cut.continuousOn y (hw.i_W hy)).eventually (lt_mem_nhds hstart)).and
      ((hw.temporal_τ y hy).eventually hw.good_W (hw.i_W hy))
  have good : w.h.GoodOn D := hw.good.mono (subset_univ D)
  obtain ⟨z, h⟩ := (good.frequent_chron hd).2.exists
  have k := h.causal good
  refine ⟨z, hw.past_I (k.mono fun _ hz => hz.1.2) hy h.left_mem.2.1.le, ?_,
    h.temporal_lt good (fun _ hz => hz.2.2)⟩
  rw [hw.same.causal_rel]
  exact k.mono fun _ hz => hz.1.1

include hi ho gh in
lemma disk_above_compact :
    ∃ B : Set w.N, IsCompact B ∧ B ⊆ U ∧ w.I ⊆ w.g.future U B := by
  refine ⟨_, hw.ibox.isCompact (isCompact_singleton (x := (0 : ℝ))),
    fun _ h => hi h.1, fun x hx => ?_⟩
  -- minimize τ in the chamber part of J⁻(x)
  let C := w.g.past U {x} ∩ {y ∈ w.I | w.τ y ∈ Icc 0 (w.τ x)}
  have k : IsCompact C := gh.isCompact_past_inter isCompact_singleton
    (singleton_subset_iff.mpr (hi hx)) (hw.ibox.isCompact isCompact_Icc) (fun _ h => hi h.1)
  have hx' : x ∈ C :=
    ⟨mem_past_singleton.mpr (.refl (hi hx)), hx, hw.τ_nonneg hx, le_rfl⟩
  obtain ⟨y, ⟨hyx, hy, -, hyτ⟩, m⟩ :=
    k.exists_isMinOn ⟨_, hx'⟩ ((cont hw).mono fun _ h => h.2.1)
  have hp := mem_past_singleton.mp hyx
  refine ⟨y, ⟨hy, ?_⟩, hp⟩
  by_contra hne
  obtain ⟨z, hz, hz', lt⟩ := earlier hw hi ho hy hne
  exact lt.not_ge (m ⟨mem_past_singleton.mpr (hz'.trans hp), hz, hw.τ_nonneg hz,
    lt.le.trans hyτ⟩)

include hi ho gh in
lemma outsidePast {K : Set w.N} (hk : IsCompact K) (hku : K ⊆ U) :
    (w.g.past U K)ᶜ ∈ Tip.approach w.ic := by
  obtain ⟨B, hb, hu, sub⟩ := disk_above_compact hw hi ho gh
  filter_upwards [inDisk hw, outside hw (gh.diamond hb hu hk hku)] with x hx hn
  exact fun hp => hn ⟨sub hx, hp⟩

include hi ho gh in
lemma after [LimitAPI] (hg : w.g.GoodOn U) {S : Set w.N} (hs : w.g.Cauchy U S) :
    w.g.chronFuture U S ∈ Tip.approach w.ic := by
  obtain ⟨B, hb, hu, sub⟩ := disk_above_compact hw hi ho gh
  have k := hs.isCompact_future_inter_past hg ho hb hu
  rw [hs.past_eq_diff hg ho] at k
  filter_upwards [inDisk hw, outside hw k] with x hx hn
  exact of_not_not fun hp => hn ⟨sub hx, hi hx, hp⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Vertex
