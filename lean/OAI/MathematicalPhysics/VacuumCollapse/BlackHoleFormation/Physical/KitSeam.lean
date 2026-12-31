module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.PhysicalHearth

/-!
# Two spacelike seams of a seat

This concerns the incidences, not the side or metric properties. As
with `Lower.Ok` we get access to the entire folded label domain through
the leg. Here the past piece need not have simple causal exit behavior;
instead we have compactness (and it is backed by a rig). The
`Attached` properties can be used even before attaching the second slab.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical

set_option autoImplicit false

public section
noncomputable section
open SmoothBranching

open Set Filter SmoothBranching.Glue SmoothBranching.World SmoothBranching.World.Panel Pulse.Old
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise

variable {a : Hearth} {x : V 3} {p q : V 4}

lemma small_disk (hx : x ∈ baseDisk) : rad x < 0.13 := by
  apply lt_of_le_of_lt ((radClock_le_iff (s := 1 / 2) (by norm_num)).mp hx)
  unfold radiusAt rim
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)) (by norm_num)) (by norm_num)

lemma leg_of_not_disk (hx : x ∉ baseDisk) : 1 / 4 < radClock x :=
  lt_trans (by norm_num : (1 / 4 : ℝ) < 1 / 2) (lt_of_not_ge hx)

namespace Hearth.Valid

variable (ha : a.Valid)
include ha

lemma rig : a.r.Good := ha.past.rig

lemma trimmed : a.trim.Good := ha.fuel.payload.trim

lemma past_rig : a.b.past.K ⊆ a.r.K :=
  fun _ hp => ((ha.shape.past.local_iff hp).self_of_nhds.mp hp).1

lemma past_cone : a.b.past.K ⊆ NP.cone := ha.past_rig.trans ha.rig.upper

lemma past_time (hp : p ∈ a.b.past.K) : p 0 < NP.topTime :=
  ha.rig.time_lt p (ha.rig.sub (ha.past_rig hp))

lemma past_F (hp : p ∈ a.b.past.K) : 0 ≤ a.r.F p :=
  ((ha.shape.past.local_iff hp).self_of_nhds.mp hp).2.1

lemma launch_image : a.r.σ '' a.launch = a.b.past.K ∩ {p | a.r.F p = 0} := by
  change a.r.σ '' (a.r.σ ⁻¹' _) = _
  rw [image_preimage_eq_inter_range, ha.rig.surface, ← inter_assoc,
    inter_eq_self_of_subset_left ha.past_rig]

lemma compact_launch : IsCompact a.launch := by
  rw [ha.rig.embedding.isCompact_iff, ha.launch_image]
  have hc := ha.shape.past.compact
  have hF : ContinuousOn a.r.F a.b.past.K := fun _ hp =>
    (ha.rig.cd_F _ (ha.rig.sub (ha.past_rig hp))).continuousAt.continuousWithinAt
  exact hc.of_isClosed_subset
    (hF.preimage_isClosed_of_isClosed hc.isClosed (isClosed_singleton (x := (0 : ℝ))))
    inter_subset_left

lemma disk_launch : baseDisk ⊆ a.launch :=
  fun _ hx => (ha.shape.past.disk ((small_disk hx).le.trans (by norm_num))).1

lemma disk_safe (hx : x ∈ baseDisk) : a.b.past.f (a.r.σ x) < 0 :=
  (ha.shape.past.disk ((small_disk hx).le.trans (by norm_num))).2

lemma fold_iff : x ∈ a.fold ↔ x ∈ labels a.trim.ann ∧ x ∈ a.launch := by
  rw [show labels a.trim.ann = _ from ha.fuel.labels]
  exact (ha.shape.bottom x).trans and_comm

lemma fold_leg (hx : 0 ≤ radClock x) : x ∈ a.fold ↔ x ∈ a.launch :=
  ha.fold_iff.trans (and_iff_right (mem_labels_of_leg hx))

lemma compact_fold : IsCompact a.fold := by
  have : a.fold = labels a.trim.ann ∩ a.launch := Set.ext fun _ => ha.fold_iff
  rw [this, inter_comm]
  exact ha.compact_launch.inter_right (closed_labels a.trim.ann_subset ha.trimmed.closed_ann)

lemma mark_room (hx : x ∈ a.fold) (hd : x ∈ baseDisk) : Panel.mark x ∈ a.room :=
  ha.trimmed.extent.mark_core (ha.fold_iff.mp hx).1 hd

lemma slice_room (hx : x ∈ baseDisk) : tx 0 x ∈ a.room :=
  ha.trimmed.extent.slice_mem.mpr hx

end Hearth.Valid

namespace Seat
variable {X : Tab}

lemma mark_leg (s : Seat X) (a : Hearth) (hx : 1 / 4 < radClock x) :
    s.mark a x = s.past (a.r.σ x) := ite_eq_right hx.not_ge

lemma eventually_mark_leg (s : Seat X) (a : Hearth) (hx : 1 / 4 < radClock x) :
    s.mark a =ᶠ[𝓝 x] s.past ∘ a.r.σ :=
  (continuous_radClock.continuousAt.eventually (lt_mem_nhds hx)).mono fun _ => s.mark_leg a

structure Attached (s : Seat X) (a : Hearth) : Prop where
  valid : a.Valid
  source_past : a.b.past.K ⊆ s.past.source
  source_panel : a.room ⊆ s.panel.source
  seam_launch : ∀ x ∈ baseDisk, s.past ∘ a.r.σ =ᶠ[𝓝 x] s.panel ∘ tx 0
  inter_launch : s.dawn a ∩ s.chamber a = (s.past ∘ a.r.σ) '' baseDisk

variable {s : Seat X}

namespace Attached
variable (h : s.Attached a)
include h

lemma inj_past : InjOn s.past a.b.past.K := s.past.injOn.mono h.source_past

lemma inj_panel : InjOn s.panel a.room := s.panel.injOn.mono h.source_panel

lemma inj_σ : InjOn (s.past ∘ a.r.σ) a.launch :=
  h.inj_past.comp h.valid.rig.embedding.injective.injOn fun _ h => h

lemma launch_eq (hx : x ∈ baseDisk) : s.past (a.r.σ x) = s.panel (tx 0 x) :=
  (h.seam_launch x hx).eq_of_nhds

lemma σ_chamber (hx : x ∈ a.launch) :
    s.past (a.r.σ x) ∈ s.chamber a ↔ x ∈ baseDisk := by
  have hp : s.past (a.r.σ x) ∈ s.dawn a := mem_image_of_mem _ hx
  refine (and_iff_right hp).symm.trans ?_
  rw [← mem_inter_iff, h.inter_launch]
  exact h.inj_σ.mem_image_iff h.valid.disk_launch hx

lemma past_chamber (hp : p ∈ a.b.past.K) :
    s.past p ∈ s.chamber a ↔ p ∈ a.r.σ '' baseDisk := by
  have hd : s.past p ∈ s.dawn a := mem_image_of_mem _ hp
  refine (and_iff_right hd).symm.trans ?_
  rw [← mem_inter_iff, h.inter_launch, image_comp]
  exact h.inj_past.mem_image_iff (image_subset_iff.mpr h.valid.disk_launch) hp

lemma panel_dawn (hq : q ∈ a.room) : s.panel q ∈ s.dawn a ↔ tau q = 0 := by
  have hc : s.panel q ∈ s.chamber a := mem_image_of_mem _ hq
  refine (and_iff_left hc).symm.trans ?_
  rw [← mem_inter_iff, h.inter_launch]
  constructor
  · rintro ⟨x, hd, he⟩
    rw [← h.inj_panel (h.valid.slice_room hd) hq ((h.launch_eq hd).symm.trans he), tau_tx]
  · intro ht
    obtain ⟨x, hd, rfl⟩ := h.valid.trimmed.extent.slice_label hq ht
    exact ⟨_, hd, h.launch_eq hd⟩

lemma mark_germ (hd : x ∈ baseDisk) : s.mark a =ᶠ[𝓝 x] s.panel ∘ Panel.mark := by
  filter_upwards [h.seam_launch x hd] with y he
  rcases le_or_gt (radClock y) (1 / 4) with hy | hy
  · exact ite_eq_left hy
  rw [s.mark_leg a hy, Function.comp_apply, Panel.mark_leg ((by norm_num : (1 / 20 : ℝ) ≤ 1 / 4).trans hy.le)]
  exact he

lemma mark_disk (hd : x ∈ baseDisk) : s.mark a x = s.panel (Panel.mark x) :=
  (h.mark_germ hd).eq_of_nhds

lemma mark_chamber (hx : x ∈ a.fold) : s.mark a x ∈ s.chamber a ↔ x ∈ baseDisk := by
  by_cases hd : x ∈ baseDisk
  · rw [h.mark_disk hd]
    exact iff_of_true (mem_image_of_mem _ (h.valid.mark_room hx hd)) hd
  rw [s.mark_leg a (leg_of_not_disk hd)]
  exact h.σ_chamber (h.valid.fold_iff.mp hx).2

lemma maps_mark : MapsTo (s.mark a) a.fold (s.dawn a ∪ s.chamber a) := by
  intro x hx
  by_cases hd : x ∈ baseDisk
  · exact Or.inr ((h.mark_chamber hx).mpr hd)
  rw [s.mark_leg a (leg_of_not_disk hd)]
  exact Or.inl (mem_image_of_mem _ (h.valid.fold_iff.mp hx).2)

lemma inj_mark : InjOn (s.mark a) a.fold := by
  intro x hx y hy he
  have hd : x ∈ baseDisk ↔ y ∈ baseDisk := by rw [← h.mark_chamber hx, ← h.mark_chamber hy, he]
  by_cases hdx : x ∈ baseDisk
  · have hdy := hd.mp hdx
    rw [h.mark_disk hdx, h.mark_disk hdy] at he
    exact injective_mark (h.inj_panel (h.valid.mark_room hx hdx) (h.valid.mark_room hy hdy) he)
  rw [s.mark_leg a (leg_of_not_disk hdx), s.mark_leg a (leg_of_not_disk (hd.not.mp hdx))] at he
  exact h.inj_σ (h.valid.fold_iff.mp hx).2 (h.valid.fold_iff.mp hy).2 he

lemma panel_fold (hq : q ∈ a.room) :
    s.panel q ∈ s.mark a '' a.fold ↔ roof q = 0 := by
  constructor
  · rintro ⟨x, hx, he⟩
    have hd := (h.mark_chamber hx).mp ⟨q, hq, he.symm⟩
    rw [h.mark_disk hd] at he
    rw [← h.inj_panel (h.valid.mark_room hx hd) hq he]
    exact roof_mark (radClock_of_mem_labels a.trim.ann_subset (h.valid.fold_iff.mp hx).1).le
  · intro hr
    obtain ⟨x, hx, hd, rfl⟩ := h.valid.trimmed.extent.roof_label hq hr
    exact ⟨_, h.valid.fold_iff.mpr ⟨hx, h.valid.disk_launch hd⟩, h.mark_disk hd⟩

lemma mark_dawn (hx : x ∈ a.fold) :
    s.mark a x ∈ s.dawn a ↔ tau (Panel.mark x) = 0 := by
  by_cases hd : x ∈ baseDisk
  · rw [h.mark_disk hd]
    exact h.panel_dawn (h.valid.mark_room hx hd)
  have hl := leg_of_not_disk hd
  rw [s.mark_leg a hl, Panel.mark_leg (le_trans (by norm_num) hl.le)]
  exact iff_of_true (mem_image_of_mem _ (h.valid.fold_iff.mp hx).2) rfl

lemma mark_past (hx : x ∈ a.fold) (hm : s.mark a x ∈ s.dawn a) :
    s.mark a x = s.past (a.r.σ x) := by
  by_cases hd : x ∈ baseDisk
  · have hz := (h.mark_dawn hx).mp hm
    rw [tau_mark] at hz
    rw [h.mark_disk hd, h.launch_eq hd]
    simp only [Panel.mark, hz, shift_zero]
  exact s.mark_leg a (leg_of_not_disk hd)

end Attached

namespace OK
variable (hs : s.OK a)
include hs

lemma attached (ha : a.Valid) : s.Attached a :=
  ⟨ha, hs.source_past, hs.source_panel, hs.seam_launch, hs.inter_launch⟩

lemma compact_dawn (ha : a.Valid) : IsCompact (s.dawn a) :=
  ha.shape.past.compact.image_of_continuousOn (s.past.continuousOn.mono hs.source_past)

lemma compact_upstairs (ha : a.Valid) : IsCompact (s.upstairs a) :=
  ha.shape.late.compact.image_of_continuousOn (s.future.continuousOn.mono hs.source_future)

lemma closed_K (ha : a.Valid) : IsClosed (s.K a) :=
  ((hs.compact_dawn ha).isClosed.union hs.closed_chamber).union (hs.compact_upstairs ha).isClosed

lemma fold_eq (hx : x ∈ a.fold) : s.mark a x = s.future (tx 0 x) :=
  (hs.seam_fold x hx).eq_of_nhds

lemma panel_upstairs (ha : a.Valid) (hq : q ∈ a.room) :
    s.panel q ∈ s.upstairs a ↔ roof q = 0 := by
  have : s.panel q ∈ s.dawn a ∪ s.chamber a := Or.inr (mem_image_of_mem _ hq)
  refine (and_iff_right this).symm.trans ?_
  rw [← mem_inter_iff, hs.inter_fold]
  exact (hs.attached ha).panel_fold hq

lemma future_below (hq : q ∈ a.b.late.K) :
    s.future q ∈ s.dawn a ∪ s.chamber a ↔ q 0 = 0 := by
  have : s.future q ∈ s.upstairs a := mem_image_of_mem _ hq
  refine (and_iff_left this).symm.trans ?_
  rw [← mem_inter_iff, hs.inter_fold]
  constructor
  · rintro ⟨x, hx, he⟩
    rw [hs.fold_eq hx] at he
    rw [← s.future.injOn (hs.source_future hx) (hs.source_future hq) he]
    rfl
  · intro hz
    have e : tx 0 (sp q) = q := by rw [← hz, tx_sp]
    have hx : sp q ∈ a.fold := by change tx 0 (sp q) ∈ a.b.late.K; rwa [e]
    exact ⟨_, hx, by rw [hs.fold_eq hx, e]⟩

lemma past_upstairs (ha : a.Valid) (hp : p ∈ a.b.past.K) :
    s.past p ∈ s.upstairs a ↔ ∃ x ∈ a.fold, a.r.σ x = p ∧ tau (Panel.mark x) = 0 := by
  have h := hs.attached ha
  have : s.past p ∈ s.dawn a ∪ s.chamber a := Or.inl (mem_image_of_mem _ hp)
  refine (and_iff_right this).symm.trans ?_
  rw [← mem_inter_iff, hs.inter_fold]
  constructor
  · rintro ⟨x, hx, e⟩
    have hm : s.mark a x ∈ s.dawn a := ⟨_, hp, e.symm⟩
    rw [h.mark_past hx hm] at e
    exact ⟨_, hx, h.inj_past (ha.fold_iff.mp hx).2 hp e, (h.mark_dawn hx).mp hm⟩
  · rintro ⟨x, hx, rfl, hz⟩
    exact ⟨_, hx, h.mark_past hx ((h.mark_dawn hx).mpr hz)⟩

end OK
end Seat

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical
