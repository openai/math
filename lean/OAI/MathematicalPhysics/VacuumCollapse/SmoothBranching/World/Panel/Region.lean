module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Panel.Coords
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GraphRadial

/-!
# The central panel

This file specifies the coordinate region between the data slice and
the rounded fold. The region comprises three closed pieces:

* I, including the disk on the slice;
* E, with a possible radial trim on the post side; and
* the small bump due to rounding.

We also describe the slice seam, fold seam, physical region after
removing side points, and tile incidences.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Panel

set_option autoImplicit false

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff

private theorem cont_sp : Continuous (sp : V 4 → V 3) :=
  (txCLE 3).symm.continuous.snd

theorem closed_iCoords : IsClosed iCoords :=
  (isClosed_le continuous_const (continuous_apply 0)).inter
    (isCompact_disk.isClosed.preimage cont_sp)

theorem closed_eCoords : IsClosed eCoords :=
  (isClosed_le (continuous_apply 0) continuous_const).inter
    (isCompact_annulus.isClosed.preimage cont_sp)

theorem radius_one_lt_stop : radiusAt 1 < stop := by
  unfold radiusAt rim stop
  have h := Real.add_one_le_exp (-(1 / 100))
  rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)] at h
  linarith only [h]

/-! ## Radial trim in E -/

/-- Upper bound on radial coordinate at each time and angle. -/
structure Trim extends RadGraph

namespace Trim

def ann (s : Trim) : Set (V 4) :=
  {p ∈ eCoords | s.gap p ≤ 0}

def phys (s : Trim) : Set (V 4) :=
  {p ∈ eCoords | s.gap p < 0}

structure Good (s : Trim) : Prop where
  cont : ContinuousOn s.r (Iic 0 ×ˢ {x | rad x = 1})
  bound : ∀ {t x}, t ≤ 0 → rad x = 1 → s.r (t, x) ∈ Ioc (radiusAt 1) stop

def full : Trim where
  r := fun _ => stop

theorem good_full : full.Good where
  cont := continuousOn_const
  bound := fun _ _ => ⟨radius_one_lt_stop, le_rfl⟩

theorem phys_subset (s : Trim) : s.phys ⊆ s.ann :=
  fun _ hp => ⟨hp.1, hp.2.le⟩

theorem ann_subset (s : Trim) : s.ann ⊆ eCoords :=
  fun _ hp => hp.1

theorem full_ann : full.ann = eCoords :=
  Subset.antisymm full.ann_subset
    (fun _ hp => ⟨hp, sub_nonpos.mpr hp.2.2⟩)

theorem full_phys : full.phys = {p ∈ eCoords | rad (sp p) < stop} :=
  Set.ext fun _ => and_congr_right fun _ => sub_neg

namespace Good

variable {s : Trim} (hs : s.Good) {p : V 4}
include hs

theorem continuousOn_gap : ContinuousOn s.gap eCoords := by
  have b : ContinuousOn RadGraph.base eCoords := by
    intro p hp
    have hne : sp p ≠ 0 := rad_pos_iff.mp (rim_pos.trans_le hp.2.1)
    exact (RadGraph.cd_base (k := 1) hne).continuousAt.continuousWithinAt
  exact (continuous_rad.comp cont_sp).continuousOn.sub
    (hs.cont.comp b (fun _ hp => ⟨hp.1, rad_angle _⟩))

theorem closed_ann : IsClosed s.ann :=
  hs.continuousOn_gap.preimage_isClosed_of_isClosed closed_eCoords isClosed_Iic

theorem neigh_phys (hp : p ∈ s.phys) : s.phys ∈ 𝓝[eCoords] p :=
  inter_mem self_mem_nhdsWithin (hs.continuousOn_gap _ hp.1 (gt_mem_nhds hp.2))

theorem phys_lt_stop (hp : p ∈ s.phys) : rad (sp p) < stop :=
  lt_of_lt_of_le (sub_neg.mp hp.2) (hs.bound hp.1.1 (rad_angle _)).2

theorem phys_of_small (ht : p 0 ≤ 0) (hl : 0 ≤ radClock (sp p)) (hu : radClock (sp p) ≤ 1) :
    p ∈ s.phys := by
  have hr := (radClock_le_iff (by norm_num)).mp hu
  refine ⟨⟨ht, radClock_nonneg.mp hl, hr.trans radius_one_lt_stop.le⟩, sub_neg.mpr ?_⟩
  exact hr.trans_lt (hs.bound ht (rad_angle _)).1

theorem phys_at_rim (ht : p 0 ≤ 0) (hr : rad (sp p) = rim) : p ∈ s.phys := by
  have hz := radClock_eq_zero.mpr hr
  exact hs.phys_of_small ht hz.ge (hz.le.trans zero_le_one)

end Good
end Trim

/-! ## Panel core, in I coordinates -/

def bump : Set (V 4) :=
  {q | 0 ≤ tau q ∧ 0 ≤ time q ∧ roof q ≤ 0 ∧ radius q ≤ 1 / 2}

theorem closed_bump : IsClosed bump :=
  (isClosed_le continuous_const contDiff_tau.continuous).inter <|
    (isClosed_le continuous_const contDiff_time.continuous).inter <|
      (isClosed_le contDiff_roof.continuous continuous_const).inter
        (isClosed_le contDiff_radius.continuous continuous_const)

theorem compact_bump : IsCompact bump := by
  have hc := ((isCompact_Icc (a := (0 : ℝ)) (b := 1 / 2)).prod
    (compact_radClock_le (s := 1 / 2) (by norm_num))).image (txCLE 3).continuous
  apply hc.of_isClosed_subset closed_bump
  rintro q ⟨ht, ht', -, hr⟩
  have hu : tau q ≤ 1 / 2 :=
    (le_add_of_nonneg_right ht').trans ((radius_eq q).ge.trans hr)
  exact ⟨(tau q, sp q), ⟨⟨ht, hu⟩, hr⟩, tx_sp q⟩

def core (ann : Set (V 4)) : Set (V 4) :=
  iCoords ∪ (switch ⁻¹' ann ∪ bump)

theorem i_core (ann) : iCoords ⊆ core ann :=
  subset_union_left

theorem bump_core (ann) : bump ⊆ core ann :=
  fun _ h => Or.inr (Or.inr h)

theorem core_mono : Monotone core :=
  fun _ _ h => union_subset_union Subset.rfl (union_subset_union (preimage_mono h) Subset.rfl)

theorem Trim.Good.closed_core {s : Trim} (hs : s.Good) : IsClosed (core s.ann) :=
  closed_iCoords.union ((hs.closed_ann.preimage continuous_switch).union closed_bump)

variable {ann : Set (V 4)} {q : V 4} {z : V 3}

theorem core_of_switch (h : switch q ∈ ann) : q ∈ core ann :=
  Or.inr (Or.inl h)

theorem switch_core (h : q ∈ ann) : switch q ∈ core ann :=
  core_of_switch (by rwa [switch_switch])

theorem i_iff : q ∈ iCoords ↔ 0 ≤ tau q ∧ radius q ≤ 0 :=
  and_congr Iff.rfl radClock_nonpos.symm

theorem time_i (h : q ∈ iCoords) : time q ≤ 0 := by
  rcases i_iff.mp h with ⟨h₁, h₂⟩
  exact sub_nonpos.mpr (h₂.trans h₁)

/-- Conditions common to the full and physical sets of E coordinates. -/
structure Extent (ann : Set (V 4)) : Prop where
  sub : ann ⊆ eCoords
  small {p} : p 0 ≤ 0 → radClock (sp p) ∈ Icc 0 1 → p ∈ ann

theorem Trim.Good.phys_extent {s : Trim} (hs : s.Good) : Extent s.phys :=
  ⟨s.phys_subset.trans s.ann_subset, fun ht hr => hs.phys_of_small ht hr.1 hr.2⟩

theorem Trim.Good.extent {s : Trim} (hs : s.Good) : Extent s.ann :=
  ⟨s.ann_subset, fun ht hr => s.phys_subset (hs.phys_extent.small ht hr)⟩

namespace Extent

variable (h : Extent ann)
include h

theorem labels_of_small {z : V 3} (hz : -1 ≤ radClock z) :
    z ∈ labels ann := by
  rcases le_total 0 (radClock z) with hz' | hz'
  · exact mem_labels_of_leg hz'
  have hr : radClock z ∈ Icc (-75) 75 :=
    ⟨(by norm_num : (-75 : ℝ) ≤ -1).trans hz, hz'.trans (by norm_num)⟩
  apply mem_exterior_of_invert hr
  apply h.small le_rfl
  constructor
  · rw [sp_tx, radClock_invert hr]
    exact neg_nonneg.mpr hz'
  · rw [sp_tx, radClock_invert hr]
    exact neg_le.mpr hz

theorem switch_bounds (hq : switch q ∈ ann) :
    time q ≤ 0 ∧ 0 ≤ radius q := by
  have hq' := h.sub hq
  rw [mem_eCoords, sp_switch] at hq'
  exact ⟨hq'.1, radClock_nonneg.mpr hq'.2.1⟩

theorem tau_core (hq : q ∈ core ann) : 0 ≤ tau q := by
  rcases hq with hi | he | hb
  · exact hi.1
  · have he' := h.switch_bounds he
    linarith only [radius_eq q, he'.1, he'.2]
  · exact hb.1

theorem roof_core (hq : q ∈ core ann) : roof q ≤ 0 := by
  rcases hq with hi | he | hb
  · exact (roof_le_time q).trans (time_i hi)
  · exact (roof_le_time q).trans (h.switch_bounds he).1
  · exact hb.2.2.1

theorem radius_core (hq : q ∈ core ann) : radius q < 75 := by
  rcases hq with hi | he | hb
  · exact (i_iff.mp hi).2.trans_lt (by norm_num)
  · have hx := (h.sub he).2
    rw [sp_switch] at hx
    exact (radClock_annulus hx).2
  · exact hb.2.2.2.trans_lt (by norm_num)

/-! ### Tile incidences on the core -/

theorem i_mem (hq : q ∈ core ann) :
    q ∈ iCoords ↔ radius q ≤ 0 := by
  rw [i_iff, and_iff_right (h.tau_core hq)]

theorem switch_mem (hq : q ∈ core ann) :
    switch q ∈ ann ↔ time q ≤ 0 ∧ 0 ≤ radius q := by
  refine ⟨h.switch_bounds, fun ⟨ht, hr⟩ => ?_⟩
  by_cases hu : radius q ≤ 1
  · apply h.small ht
    rw [sp_switch]
    exact ⟨hr, hu⟩
  rcases hq with hi | he | hb
  · exact False.elim (hu ((i_iff.mp hi).2.trans zero_le_one))
  · exact he
  · exact False.elim (hu (hb.2.2.2.trans (by norm_num)))

theorem bump_or_roof (hq : q ∈ core ann) :
    q ∈ bump ∨ roof q = 0 ↔ 0 ≤ time q := by
  constructor
  · exact fun ho => ho.elim (fun hb => hb.2.1) (fun he => he.ge.trans (roof_le_time q))
  · intro ht
    have hτ := h.tau_core hq
    have hr := h.roof_core hq
    rcases le_or_gt (radius q) (1 / 2) with hu | hu
    · exact Or.inl ⟨hτ, ht, hr, hu⟩
    right
    refine hr.antisymm ?_
    rcases flat_of_roof (lt_trans (by norm_num) hu) hr with hlo | hhi
    · rwa [roof_eq_tau hlo.le]
    · rwa [roof_eq_time hhi.le]

/-! ### Slice seam -/

theorem slice_mem :
    tx 0 z ∈ core ann ↔ radClock z ≤ 1 / 2 := by
  constructor
  · rintro (hi | he | hb)
    · have h' := (i_iff.mp hi).2
      rw [radius_tx] at h'
      exact h'.trans (by norm_num)
    · have h' := (h.switch_bounds he).1
      rw [time_tx, sub_zero] at h'
      exact h'.trans (by norm_num)
    · simpa only [radius_tx] using hb.2.2.2
  · intro hu
    rcases le_total (radClock z) 0 with hz | hz
    · apply i_core
      rw [i_iff, tau_tx, radius_tx]
      exact ⟨le_rfl, hz⟩
    · apply bump_core
      refine ⟨le_rfl, ?_, (roof_le_tau _), ?_⟩
      · rwa [time_tx, sub_zero]
      · rwa [radius_tx]

theorem slice_label (hq : q ∈ core ann) (ht : tau q = 0) :
    ∃ z, radClock z ≤ 1 / 2 ∧ tx 0 z = q := by
  have he : tx 0 (sp q) = q := by rw [← ht]; exact tx_sp _
  exact ⟨_, h.slice_mem.mp (by rwa [he]), he⟩

/-! ### Fold seam -/

theorem mark_core (hz : z ∈ labels ann) (hu : radClock z ≤ 1 / 2) :
    mark z ∈ core ann := by
  have hl := radClock_of_mem_labels h.sub hz
  rcases le_total (-(1 / 2)) (radClock z) with h₁ | h₁
  · apply bump_core
    have he := roof_mark hl.le
    exact ⟨he.ge.trans (roof_le_tau _), he.ge.trans (roof_le_time _), he.le,
      radius_mark_le hl.le (by norm_num) h₁ hu⟩
  · rw [mark_top hl.le (h₁.trans (by norm_num))]
    exact switch_core (invert_of_mem_labels h.sub hz (h₁.trans_lt (by norm_num)))

theorem labels_mark (hl : -75 ≤ radClock z) (hz : mark z ∈ core ann) :
    z ∈ labels ann := by
  rcases le_total (-1) (radClock z) with h₁ | h₁
  · exact h.labels_of_small h₁
  have hm := mark_top hl (h₁.trans (by norm_num))
  have ht : time (mark z) = 0 := by
    rw [hm, time, switch_switch, tx_zero]
  have hr : 0 ≤ radius (mark z) := by
    rw [radius_eq, ht, add_zero]
    exact h.tau_core hz
  have he := (h.switch_mem hz).mpr ⟨ht.le, hr⟩
  rw [hm, switch_switch] at he
  exact mem_exterior_of_invert ⟨hl, h₁.trans (by norm_num)⟩ he

theorem roof_label (hq : q ∈ core ann) (he : roof q = 0) :
    ∃ z ∈ labels ann, radClock z ≤ 1 / 2 ∧ mark z = q := by
  have hr := (h.radius_core hq).le
  have hm := mark_label he hr
  have ht := he.ge.trans (roof_le_time q)
  refine ⟨label q, h.labels_mark ?_ (by rwa [hm]), ?_, hm⟩
  · rw [radClock_label he hr]
    linarith only [radius_eq q, hr, ht]
  · by_contra! hu
    rw [mark_leg (le_trans (by norm_num) hu.le)] at hm
    exact hu.not_ge (h.slice_mem.mp (by rwa [hm]))

end Extent

/-! ## Compatibility of physical trim -/

theorem core_phys_subset (s : Trim) : core s.phys ⊆ core s.ann :=
  core_mono s.phys_subset

theorem labels_phys_subset (s : Trim) : labels s.phys ⊆ labels s.ann :=
  labels_mono s.phys_subset

namespace Trim.Good

variable {s : Trim} (hs : s.Good)
include hs

theorem switch_phys (hq : switch q ∈ s.ann) :
    switch q ∈ s.phys ↔ q ∈ core s.phys :=
  ⟨core_of_switch, fun hp =>
    (hs.phys_extent.switch_mem hp).mpr (hs.extent.switch_bounds hq)⟩

theorem mark_phys (hz : z ∈ labels s.ann) (hu : radClock z ≤ 1 / 2) :
    mark z ∈ core s.phys ↔ z ∈ labels s.phys :=
  ⟨hs.phys_extent.labels_mark (radClock_of_mem_labels hs.extent.sub hz).le,
    fun hp => hs.phys_extent.mark_core hp hu⟩

end Trim.Good

/-! ## Local shape at physical points -/

/-- The truncation by radius on the bump is only active where both its
bottom and top faces meet. -/
theorem bump_local (hq : q ∈ bump)
    (h : (0 < tau q ∧ 0 < time q) ∨ roof q < 0) :
    ∀ᶠ y in 𝓝 q, 0 ≤ tau y → 0 ≤ time y → roof y ≤ 0 → y ∈ bump := by
  have hr : radius q < 1 / 2 := by
    by_contra! hu
    rcases flat_of_roof (lt_of_lt_of_le (by norm_num) hu) hq.2.2.1 with hl | hh
    · rcases h with hp | hn
      · exact hp.1.not_ge ((roof_eq_tau hl.le).ge.trans hq.2.2.1)
      · exact hn.not_ge (hq.1.trans (roof_eq_tau hl.le).ge)
    · rcases h with hp | hn
      · exact hp.2.not_ge ((roof_eq_time hh.le).ge.trans hq.2.2.1)
      · exact hn.not_ge (hq.2.1.trans (roof_eq_time hh.le).ge)
  filter_upwards [contDiff_radius.continuous.continuousAt (gt_mem_nhds hr)] with y hy
  exact fun hτ ht he => ⟨hτ, ht, he, hy.le⟩

theorem Trim.Good.phys_local {s : Trim} (hs : s.Good) (hq : switch q ∈ s.phys) :
    ∀ᶠ y in 𝓝 q, time y ≤ 0 → 0 ≤ radius y → switch y ∈ s.phys := by
  have hU : ∀ᶠ p in 𝓝 (switch q), p ∈ eCoords → p ∈ s.phys :=
    eventually_nhdsWithin_iff.mp (hs.neigh_phys hq)
  filter_upwards [continuous_switch.continuousAt.eventually hU,
    ((continuous_rad.comp cont_sp).comp continuous_switch).continuousAt
      (gt_mem_nhds (hs.phys_lt_stop hq))] with y hy hu
  intro ht hr
  apply hy
  exact ⟨ht, by rw [sp_switch]; exact radClock_nonneg.mp hr, hu.le⟩

/-! ## Connecting to entry faces -/

theorem i_reach (hq : q ∈ iCoords) :
    ∃ q' ∈ connectedComponentIn iCoords q, tau q' = 0 := by
  let f (s : ℝ) := tx s (sp q)
  have hf : Continuous f :=
    (txCLE 3).continuous.comp (continuous_id.prodMk continuous_const)
  have hc : IsPreconnected (f '' Icc 0 (q 0)) :=
    isPreconnected_Icc.image f hf.continuousOn
  have hm : MapsTo f (Icc 0 (q 0)) iCoords :=
    fun _ hs => tx_mem_iCoords.mpr ⟨hs.1, hq.2⟩
  refine ⟨f 0, hc.subset_connectedComponentIn ?_ hm.image_subset ?_, rfl⟩
  · exact ⟨q 0, ⟨hq.1, le_rfl⟩, tx_sp _⟩
  · exact mem_image_of_mem _ ⟨le_rfl, hq.1⟩

theorem e_reach {s : Trim} (hq : switch q ∈ s.phys) :
    ∃ q' ∈ connectedComponentIn (switch ⁻¹' s.phys) q, radius q' = 0 := by
  let θ := angle (sp (switch q))
  let f (r : ℝ) := switch (tx (time q) (r • θ))
  let a := rad (sp (switch q))
  have ha : rim ≤ a := hq.1.2.1
  have hf : Continuous f :=
    continuous_switch.comp ((txCLE 3).continuous.comp
      (continuous_const.prodMk (continuous_id.smul continuous_const)))
  have hrad (r : ℝ) (hr : rim ≤ r) : rad (r • θ) = r := by
    rw [rad_smul, abs_of_pos (rim_pos.trans_le hr), rad_angle, mul_one]
  have hm : MapsTo f (Icc rim a) (switch ⁻¹' s.phys) := by
    intro r hr
    change switch (switch _) ∈ s.phys
    rw [switch_switch]
    constructor
    · rw [tx_mem_eCoords, mem_annulus, hrad r hr.1]
      exact ⟨hq.1.1, hr.1, hr.2.trans hq.1.2.2⟩
    · rw [RadGraph.gap_tx, hrad r hr.1, angle_smul (rim_pos.trans_le hr.1),
        angle_angle, sub_neg]
      exact hr.2.trans_lt (sub_neg.mp hq.2)
  have hc : IsPreconnected (f '' Icc rim a) :=
    isPreconnected_Icc.image f hf.continuousOn
  refine ⟨f rim, hc.subset_connectedComponentIn ?_ hm.image_subset ?_, ?_⟩
  · exact ⟨a, ⟨ha, le_rfl⟩, by unfold f a θ time; rw [rad_smul_angle, tx_sp, switch_switch]⟩
  · exact mem_image_of_mem _ ⟨le_rfl, ha⟩
  · rw [radius, radClock_eq_zero]
    unfold f
    rw [sp_switch, sp_tx, hrad rim le_rfl]

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Panel
