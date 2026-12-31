module

public import OAI.AlgebraicGeometry.Langlands.Berk.CurvePSH
public import OAI.NumberTheory.Langlands.BLine.PSH

/-! # Maximum principle and classical level bounds on analytic curves -/

@[expose] public section

noncomputable section
open Topology Filter Set

namespace OAI.AlgebraicGeometry.Langlands.Berk

open NumberTheory.Langlands

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type*} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
  [Affinoid K A]

variable [IsAlgClosed K] {x : Berk A} {u v : (A →ₐ[K] K) → ℝ}
  {z : A →ₐ[K] K} {S T : Set (Berk A)}

theorem Covered.log (hx : Covered K x) {a : A} (ha : 0 < x a) :
    extend (fun z : A →ₐ[K] K => Real.log ‖z a‖) x = Real.log (x a) := by
  obtain ⟨c, hc⟩ := hx
  rw [c.extend_eq' hc]
  apply BLine.extend_eq_of_tendsto
  have h := (tendsto_eval_cn (K := K) a).log ha.ne'
  rw [← c.map_point' hc] at h
  exact tendsto_map'_iff.mp h

omit [IsAlgClosed K] in
theorem Covered.eventually (hx : Covered K x) : ∀ᶠ y in 𝓝 x, Covered K y := by
  obtain ⟨c, hc⟩ := hx
  filter_upwards [c.e.open_target.mem_nhds hc] with _ h using ⟨_, h⟩

theorem Covered.strong_max (hx : Covered K x) {a : A} (hm : IsLocalMax (· a) x) :
    ∀ᶠ y in 𝓝 x, y a = x a := by
  change ∀ᶠ y in 𝓝 x, y a ≤ x a at hm
  by_cases ha : 0 < x a
  · have hp := ((continuous_eval a).tendsto x) (lt_mem_nhds ha)
    have hw := (HarmAt.log a ha).wpshAt hx
    have hc := hw.strong_max (by
      filter_upwards [hm, hp, hx.eventually] with _ h hy hy'
      rw [hx.log ha, hy'.log hy]
      exact Real.log_le_log hy h)
    filter_upwards [hc, hp, hx.eventually] with _ h hy hy'
    rw [hx.log ha, hy'.log hy] at h
    exact Real.log_injOn_pos hy ha h
  · filter_upwards [hm] with y h using le_antisymm h ((not_lt.mp ha).trans (apply_nonneg y a))

private theorem component_open (hx : Covered K x) :
    connectedComponent x ∈ 𝓝 x ∧ ∃ y ∈ connectedComponent x, y ≠ x := by
  obtain ⟨c, hc⟩ := hx
  obtain ⟨y, hy, rfl⟩ : ∃ y ∈ c.e.source, c.e y = x :=
    ⟨_, c.e.map_target hc, c.e.right_inv hc⟩
  obtain ⟨b, hyb, hb⟩ := BLine.exists_box (c.e.open_source.mem_nhds hy)
  have hsub := (b.isConnected.isPreconnected.image c.e
    (c.e.continuousOn.mono hb)).subset_connectedComponent
    (mem_image_of_mem _ (interior_subset hyb))
  refine ⟨?_, _, hsub (mem_image_of_mem _ b.outer_mem), ?_⟩
  · rw [← c.e.map_nhds_eq hy, mem_map]
    exact mem_of_superset (mem_interior_iff_mem_nhds.mp hyb)
      (fun _ hz => hsub (mem_image_of_mem _ hz))
  · rw [b.interior_set] at hyb
    exact fun h => hyb.2 (c.e.injOn (hb b.outer_mem) hy h ▸ b.mem_bd.mpr (.inl rfl))

theorem no_clopen_covered (hs : IsClopen S) (h : ∀ x ∈ S, Covered K x) : ¬ S.Nonempty := by
  rintro ⟨x, hx⟩
  obtain ⟨y, hy, hne⟩ := (component_open (h x hx)).2
  apply hne
  ext a
  have hs := hs.connectedComponent_subset hx
  obtain ⟨z, hz, hmax⟩ := isClosed_connectedComponent.isCompact.exists_isMaxOn
    ⟨y, hy⟩ (continuous_eval a).continuousOn
  let T := connectedComponent x ∩ {u | u a = z a}
  have ht : IsClopen T := by
    refine ⟨isClosed_connectedComponent.inter (isClosed_eq (continuous_eval a) continuous_const),
      isOpen_iff_mem_nhds.mpr ?_⟩
    rintro u ⟨hu, he : u a = z a⟩
    have hv := h u (hs hu)
    have hm : connectedComponent x ∈ 𝓝 u :=
      (connectedComponent_eq hu).symm ▸ (component_open hv).1
    have hg := hv.strong_max (a := a) (by
      filter_upwards [hm] with v hv using (hmax hv).trans_eq he.symm)
    filter_upwards [hm, hg] with v hv h using ⟨hv, h.trans he⟩
  have hsub := isPreconnected_connectedComponent.subset_isClopen ht ⟨z, hz, hz, rfl⟩
  exact (hsub hy).2.trans (hsub mem_connectedComponent).2.symm

theorem WPSHOn.maximum (hu : WPSHOn S u) (hc : IsCompact S) {r : ℝ}
    (hb : ∀ x ∈ frontier S, extend u x ≤ r) : ∀ x ∈ S, extend u x ≤ r :=
  BLine.max_principle hc
    (by rintro x ⟨hx, h⟩; exact not_not.mp (fun hh => h ⟨subset_closure hx, hh⟩))
    (fun _ ht hs => no_clopen_covered ht fun x hx => (hu x (hs hx).1).covered)
    (fun x hx => (hu x hx).upper)
    (fun x hx => (hu x hx.1).strong_max)
    hb

omit [CompleteSpace K] in
private theorem disk_eq {f : K → ℝ} {d : BLine.Disk K}
    (hf : BLine.HarmOn d.closed f) {a : K} (ha : BLine.pt a ∈ d.closed) :
    f a = BLine.extend f d.g := by
  rw [← (hf _ ha).extend_pt]
  apply le_antisymm (hf.wpshOn.disk_le ha)
  have h := hf.neg.wpshOn.disk_le ha
  rwa [(hf _ ha).extend_neg, (hf _ d.g_mem_closed).extend_neg, neg_le_neg_iff] at h

/-- Near `x`, high values can be reached from any classical point without changing
any harmonic quantity on a prescribed neighborhood. -/
theorem WPSHAt.reach (hu : WPSHAt x u) {r : ℝ} (hr : r < extend u x) (hs : S ∈ 𝓝 x) :
    ∀ᶠ z in x.cn K, ∃ w, pt w ∈ S ∧ r < u w ∧ ∀ f, HarmOn S f → f w = f z := by
  obtain ⟨c, hx, hu⟩ := hu
  let y := c.e.symm x
  have hy : y ∈ c.e.source := c.e.map_target hx
  rw [c.extend_eq' hx] at hr
  have hs' : c.e ⁻¹' S ∈ 𝓝 y :=
    (c.e.continuousAt hy).tendsto (by simpa [y, c.e.right_inv hx])
  obtain ⟨b, hyb, hb⟩ := BLine.exists_box (inter_mem
    (c.e.open_source.mem_nhds hy) (inter_mem hs' hu.eventually))
  obtain ⟨δ, hd, hd'⟩ := b.thickness
  obtain ⟨R, hR, hle⟩ := hu.small_expand
  obtain ⟨ε, he, he'⟩ := Metric.mem_nhds_iff.mp ((y.continuous_expand.tendsto 0)
    (show b.set ∈ 𝓝 (y.expand 0) from y.expand_zero.symm ▸
      mem_interior_iff_mem_nhds.mp hyb))
  obtain ⟨t, ht, ht'⟩ := NormedField.exists_norm_lt K (lt_min hd (lt_min hR he))
  rw [lt_min_iff, lt_min_iff] at ht'
  have htmem : y.expand ‖t‖ ∈ b.set :=
    he' (Metric.mem_ball.mpr (by simpa using ht'.2.2))
  have high := ((hb htmem).2.2.continuousAt_expand_fixed ht).tendsto
    (lt_mem_nhds (hr.trans_le (hle _ ht'.2.1)))
  rw [← c.map_point' hx, eventually_map]
  filter_upwards [BLine.tendsto_pt_cn y (mem_interior_iff_mem_nhds.mp hyb),
    BLine.tendsto_pt_cn y high] with a ha ha'
  let d : BLine.Disk K := ⟨a, ‖t‖, ht, t, rfl⟩
  have hd : d.closed ⊆ b.set := fun _ hz =>
    hd' _ ha a (by simpa using ‹0 < δ›.le) _ (le_trans hz ht'.1.le)
  have hw : ∃ w, BLine.pt w ∈ d.opened ∧ r < u (c.point w) := by
    by_contra! h
    exact ha'.not_ge ((hb (hd d.g_mem_closed)).2.2.extend_le_of_opened h)
  obtain ⟨w, hw, hw'⟩ := hw
  have hw := d.opened_subset_closed hw
  refine ⟨_, ?_, hw', fun f hf => ?_⟩
  · rw [← c.map_pt (hb (hd hw)).1]
    exact (hb (hd hw)).2.1
  have hh : BLine.HarmOn d.closed (f ∘ c.point) := fun p hp =>
    (c.harm_iff (hb (hd hp)).1).mp (hf _ (hb (hd hp)).2.1)
  exact (disk_eq hh hw).trans (disk_eq hh (a := a)
    (by simp [BLine.Disk.closed, d])).symm

theorem WPSHAt.extend_le_of_levels (hu : WPSHAt x u) {r : ℝ} {ι : Type*} [Finite ι]
    (a : ι → A) (ha : ∀ i, 0 < x (a i))
    (hd : ∃ᶠ z in x.cn K, ∀ i, pt z (a i) = x (a i))
    (h : ∀ᶠ z in x.cn K, (∀ i, pt z (a i) = x (a i)) → u z ≤ r) :
    extend u x ≤ r := by
  obtain ⟨T, hT, h⟩ := h
  have hs : {y : Berk A | y ∈ T ∧ ∀ i, 0 < y (a i)} ∈ 𝓝 x :=
    inter_mem hT (eventually_all.mpr fun i => (continuous_eval _).tendsto x (lt_mem_nhds (ha i)))
  by_contra! hr
  obtain ⟨z, hz, w, hw, hw', eq⟩ := (hd.and_eventually (hu.reach hr hs)).exists
  apply hw'.not_ge (h hw.1 (fun i => ?_))
  have e := eq _ (harmOn_log K (a := a i) (fun y hy => hy.2 i))
  apply Real.log_injOn_pos (hw.2 i) (ha i)
  rw [← hz i]
  exact e

end OAI.AlgebraicGeometry.Langlands.Berk
