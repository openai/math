module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.EarlyAPI
public import OAI.MathematicalPhysics.VacuumCollapse.VIPhysicalEarlyFlags
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.KitSeam
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSpaceIso
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.CutBasic

/-!
# Placed tiles and their seams
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Setup

set_option autoImplicit false
noncomputable section

open SmoothBranching
open Filter Set SmoothBranching.World SmoothBranching.World.Panel Pulse Pulse.Old
open scoped Topology ContDiff Matrix
variable {a : Hearth} {beacon : Law.Beacon} {b : Ferry}

/-!
## Notation and basic properties for the tiles
-/

section

variable (u : Setup a beacon b)

def rearChart : OpenPartialHomeomorph (V 4) u.X.N :=
  switchHomeomorph.toOpenPartialHomeomorph.trans u.seat.panel

/-- The working space for causal theory: whole ambient margin except past infinity. -/
def arena := u.minusᶜ

abbrev quiet := u.seat.dawn a
abbrev chamber := u.seat.chamber a
abbrev stairs := u.seat.upstairs a

/-- I tile. -/
def first := u.seat.panel '' iCoords
/-- E tile. -/
def second := u.rear '' a.trim.ann
def rounding := u.seat.panel '' bump

/-- Before adding rounding, in panel coordinates. -/
def sharp (a : Hearth) := iCoords ∪ switch ⁻¹' a.trim.ann

/-- Lower tiles. -/
def low := u.quiet ∪ u.chamber
/-- Old tiles (low and upstairs). -/
abbrev old := u.seat.K a

/-- Horizon pieces. -/
def edgeE := u.rear '' horizonE a
def edgeF := u.seat.future '' horizonF a

lemma second_eq : u.second = u.seat.panel '' (switch ⁻¹' a.trim.ann) := by
  have s : switch '' a.trim.ann = switch ⁻¹' a.trim.ann := by
    ext y
    exact ⟨by rintro ⟨x, hx, rfl⟩; rwa [mem_preimage, switch_switch],
      fun hy => ⟨_, hy, switch_switch y⟩⟩
  rw [second, rear, image_comp, s]

lemma sharp_eq : u.first ∪ u.second = u.seat.panel '' sharp a := by
  rw [first, second_eq, sharp, image_union]

lemma room_eq : a.room = sharp a ∪ bump :=
  (union_assoc ..).symm

lemma chamber_eq : u.chamber = u.first ∪ u.second ∪ u.rounding := by
  change u.seat.panel '' a.room = _
  rw [room_eq, image_union, u.sharp_eq, rounding]

lemma old_eq : u.old = u.low ∪ u.stairs := rfl
lemma early_eq : u.early = u.old ∪ u.foot.S := rfl

lemma sharp_sub : sharp a ⊆ a.room := room_eq ▸ subset_union_left

lemma first_sub : u.first ⊆ u.chamber := image_mono (i_core _)

lemma second_sub : u.second ⊆ u.chamber := by
  rw [second_eq]
  exact image_mono fun _ => core_of_switch

lemma rounding_sub : u.rounding ⊆ u.chamber := image_mono (bump_core _)
lemma quiet_sub : u.quiet ⊆ u.old := fun _ hx => .inl (.inl hx)
lemma chamber_sub : u.chamber ⊆ u.old := fun _ hx => .inl (.inr hx)
lemma stairs_sub : u.stairs ⊆ u.old := fun _ hx => .inr hx
lemma old_sub : u.old ⊆ u.early := subset_union_left

lemma horizonE_sub : horizonE a ⊆ a.trim.ann :=
  fun _ hp => ⟨hp.1, hp.2.le⟩

lemma edgeE_sub : u.edgeE ⊆ u.second := image_mono horizonE_sub
lemma edgeF_sub : u.edgeF ⊆ u.stairs := image_mono fun _ h => h.1

end

namespace Input
open VacuumCollapse.Extensions
variable {u : Setup a beacon b} {f : News} {m : V 4 → Mat 4 4}
variable (h : u.Input f m) {x y : u.X.N} {p q : V 4}
include h

lemma attached : u.seat.Attached a := h.seat.attached h.hearth

lemma trim : a.trim.Good := h.hearth.trimmed
lemma extent : Extent a.trim.ann := h.trim.extent
lemma traffic : Traffic a.c.gi a.c.repaired a.trim :=
  let ⟨_, _, c⟩ := h.cert; h.hearth.traffic c

lemma src_past : a.b.past.K ⊆ u.seat.past.source := h.seat.source_past
lemma src_future : a.b.late.K ⊆ u.seat.future.source := h.seat.source_future
lemma src_room : a.room ⊆ u.seat.panel.source := h.seat.source_panel
lemma src_i : iCoords ⊆ u.seat.panel.source := (i_core _).trans h.src_room

lemma src_e : a.trim.ann ⊆ u.rearChart.source := by
  intro p hp
  refine ⟨?_, h.src_room (switch_core hp)⟩
  trivial

lemma inj_past : InjOn u.seat.past a.b.past.K := h.attached.inj_past
lemma inj_future : InjOn u.seat.future a.b.late.K := u.seat.future.injOn.mono h.src_future
lemma inj_room : InjOn u.seat.panel a.room := h.attached.inj_panel
lemma inj_e : InjOn u.rear a.trim.ann := u.rearChart.injOn.mono h.src_e

lemma positive_chamber : u.chamber ⊆ u.physical := by
  rintro _ ⟨p, hp, rfl⟩
  exact h.seat.positive_panel _ (h.src_room hp)

lemma positive_stairs : u.stairs ⊆ u.physical := by
  rintro _ ⟨p, hp, rfl⟩
  exact h.seat.positive_future _ (h.src_future hp)

lemma closed_chamber : IsClosed u.chamber := h.seat.closed_chamber

lemma closed_panel {K} (c : IsClosed K) (s : K ⊆ a.room) :
    IsClosed (u.seat.panel '' K) := by
  refine u.seat.panel.closed_image_in c (s.trans h.src_room) h.closed_chamber ?_ (image_mono s)
  rintro _ ⟨p, hp, rfl⟩
  exact u.seat.panel.mapsTo (h.src_room hp)

lemma closed_first : IsClosed u.first :=
  h.closed_panel closed_iCoords (i_core _)

lemma closed_second : IsClosed u.second := by
  rw [second_eq]
  exact h.closed_panel (h.trim.closed_ann.preimage continuous_switch) fun _ => core_of_switch

lemma compact_rounding : IsCompact u.rounding :=
  compact_bump.image_of_continuousOn
    (u.seat.panel.continuousOn.mono ((bump_core _).trans h.src_room))

lemma compact_quiet : IsCompact u.quiet := h.seat.compact_dawn h.hearth
lemma compact_stairs : IsCompact u.stairs := h.seat.compact_upstairs h.hearth
lemma closed_quiet : IsClosed u.quiet := h.compact_quiet.isClosed
lemma closed_stairs : IsClosed u.stairs := h.compact_stairs.isClosed

lemma closed_low : IsClosed u.low := h.closed_quiet.union h.closed_chamber
lemma closed_old : IsClosed u.old := h.closed_low.union h.closed_stairs
lemma closed_early : IsClosed u.early := h.closed_old.union h.foot.closedS

lemma closed_edgeE : IsClosed u.edgeE := by
  have c : IsClosed (horizonE a) :=
    h.trim.continuousOn_gap.preimage_isClosed_of_isClosed closed_eCoords
      (isClosed_singleton (x := (0 : ℝ)))
  refine u.rearChart.closed_image_in c (horizonE_sub.trans h.src_e)
    h.closed_second ?_ (image_mono horizonE_sub)
  rintro _ ⟨p, hp, rfl⟩
  exact u.rearChart.mapsTo (h.src_e hp)

lemma compact_edgeF : IsCompact u.edgeF := by
  have hc := h.hearth.shape.late.compact
  have l := h.hearth.shape.late.label_h
  have sub : horizonF a ⊆ a.b.late.K := fun _ hp => hp.1
  have cl : IsClosed (horizonF a) := by
    apply isClosed_of_closure_subset
    intro x hx
    have k := closure_minimal sub hc.isClosed hx
    refine ⟨k, (l k).1.eq_or_lt.resolve_right fun lt => ?_⟩
    obtain ⟨_, n, y⟩ := mem_closure_iff_nhds.mp hx _ ((l k).2.1 lt)
    exact n.ne y.2
  exact (hc.of_isClosed_subset cl sub).image_of_continuousOn
    (u.seat.future.continuousOn.mono (sub.trans h.src_future))

lemma closed_edge : IsClosed u.edge :=
  (h.closed_edgeE.union h.compact_edgeF.isClosed).union h.foot.compactCH.isClosed

end Input

/-!
## Placing chambers and slabs

Isometric embeddings on margins, causal transport up through edges.
-/

private lemma iso_margin {M N : Mfd 4} {g g' : Lor M} {h : Lor N} {U K W} {e : M → N}
    (iso : g.IsoEmb h 40 U W e) (s : K ⊆ U)
    (eq : ∀ p ∈ K, g.cone =ᶠ[𝓝 p] g'.cone) :
    ∃ A, K ⊆ A ∧ g'.IsoEmb h 40 A W e := by
  let L := interior {x | g'.cone x = g.cone x}
  refine ⟨U ∩ L, fun x hx => ⟨s hx, mem_interior_iff_mem_nhds.mpr (eq x hx).symm⟩, ?_⟩
  exact (iso.restrict (iso.isOpen.inter isOpen_interior) inter_subset_left).congr_cone
    (fun _ hx => (interior_subset : L ⊆ _) hx.2) (fun _ _ => rfl)

namespace Input
variable {u : Setup a beacon b} {f : News} {m : V 4 → Mat 4 4}
variable (h : u.Input f m) {x y : u.X.N} {p q : V 4}
include h

section

lemma quiet_portal :
    u.X.h.Portal a.pastRaw u.seat.past a.b.past.K :=
  ⟨h.src_past, h.seat.chart_past.of_le (by decide), h.seat.cone_past⟩

lemma room_portal :
    u.X.h.Portal a.fire u.seat.panel a.room :=
  Glue.Tab.portal h.src_room (h.seat.chart_panel.of_le (by decide))
    (fun _ hp => h.seat.iso_panel.cone _ (h.src_room hp))

lemma stairs_portal :
    u.X.h.Portal (Lor.ofSlice a.f.G) u.seat.future a.b.late.K := by
  have t : u.X.h.Portal a.futureG u.seat.future a.b.late.K :=
    Glue.Tab.portal h.src_future (h.seat.chart_future.of_le (by decide))
      (fun _ hp => h.seat.iso_future.cone _ (h.src_future hp))
  have c := sq_pos_of_pos h.hearth.mass
  exact t.of_scale c (fun _ _ => Cone.ofSlice_smul c _)

lemma i_margin :
    ∃ A, iCoords ⊆ A ∧ (Lor.ofSlice a.c.gi).IsoEmb u.X.g 40 A univ u.seat.panel :=
  iso_margin h.seat.iso_panel h.src_i (fun _ hp =>
    fabric_i ((i_iff.mp hp).2.trans (by norm_num)))

lemma i_portal :
    u.X.h.Portal (Lor.ofSlice a.c.gi) u.seat.panel iCoords := by
  obtain ⟨_, s, j⟩ := h.i_margin
  exact Glue.Tab.portal h.src_i h.room_portal.chart (fun _ hp => j.cone _ (s hp))

private lemma isoRear :
    (switched a.fire).IsoEmb u.X.g 40 u.rearChart.source univ u.rearChart := by
  have j := isoEmb_switch_symm a.fire
  exact h.seat.iso_panel.comp ((j.of_le (by decide)).mono u.rearChart.open_source
    (subset_univ _) (fun _ hp => hp.2))

lemma rear_chart : IsChart u.X.N 41 u.rearChart.symm :=
  ⟨h.isoRear.toLocalIso.symm.cd, h.isoRear.cd⟩

variable [Lor.PathTheory]

lemma e_margin :
    ∃ A, a.trim.ann ⊆ A ∧ (Lor.ofSlice a.c.repaired).IsoEmb u.X.g 40 A univ u.rear :=
  iso_margin h.isoRear h.src_e (fun _ hp => h.traffic.agree_switch hp)

lemma e_portal :
    u.X.h.Portal (Lor.ofSlice a.c.ge) u.rearChart a.trim.ann := by
  obtain ⟨_, s, j⟩ := h.e_margin
  obtain ⟨_, _, cert⟩ := h.cert
  refine Glue.Tab.portal h.src_e (h.rear_chart.of_le (by decide)) (fun _ hp => ?_)
  exact (j.cone _ (s hp)).trans (congrArg Cone.ofSlice (cert.agrees hp.1 hp.2))

end

/-!
## Edge matching at the old spacelike seams
-/

lemma quiet_roof (hp : p ∈ a.b.past.K) :
    a.r.F p = 0 ↔ u.seat.past p ∈ u.chamber ∨ u.seat.past p ∈ u.stairs := by
  have e : a.r.F p = 0 ↔ p ∈ a.r.σ '' a.launch := by
    rw [h.hearth.launch_image]
    exact (and_iff_right hp).symm
  change _ ↔ _ ∈ u.seat.chamber a ∨ _ ∈ u.seat.upstairs a
  rw [e, h.attached.past_chamber hp, h.seat.past_upstairs h.hearth hp]
  constructor
  · rintro ⟨x, hx, rfl⟩
    by_cases d : x ∈ Glue.baseDisk
    · exact .inl ⟨x, d, rfl⟩
    have l := (leg_of_not_disk d).le
    have r : 0 ≤ radClock x := (by norm_num : (0 : ℝ) ≤ 1/4).trans l
    refine .inr ⟨x, (h.hearth.fold_leg r).mpr hx, rfl, ?_⟩
    rw [Panel.mark_leg (le_trans (by norm_num) l)]
    rfl
  · rintro (m | ⟨x, hx, e, _⟩)
    · exact image_mono h.hearth.disk_launch m
    · exact ⟨_, (h.hearth.fold_iff.mp hx).2, e⟩

lemma panel_edgeE (hp : p ∈ a.room) :
    u.seat.panel p ∈ u.edgeE ↔ p ∉ core a.trim.phys := by
  constructor
  · rintro ⟨q, hq, e⟩
    have eq := h.inj_room (switch_core (horizonE_sub hq)) hp e
    rw [← eq]
    have m : switch (switch q) ∈ a.trim.ann := by
      rw [switch_switch]; exact horizonE_sub hq
    rw [← h.trim.switch_phys m, switch_switch]
    exact fun h => h.2.ne hq.2
  intro n
  rcases hp with i | e | b
  · exact (n (.inl i)).elim
  · refine ⟨switch p, ⟨e.1, ?_⟩, ?_⟩
    · exact e.2.eq_or_lt.resolve_right fun lt => n (core_of_switch ⟨e.1, lt⟩)
    · rw [rear, Function.comp_apply, switch_switch]
  · exact (n (bump_core _ b)).elim

lemma rear_edgeE (hp : p ∈ a.trim.ann) :
    u.rear p ∈ u.edgeE ↔ a.c.h.gap p = 0 :=
  (h.inj_e.mem_image_iff horizonE_sub hp).trans (and_iff_right hp.1)

lemma future_edgeF (hp : p ∈ a.b.late.K) :
    u.seat.future p ∈ u.edgeF ↔ a.b.h p = 0 :=
  (h.inj_future.mem_image_iff (show horizonF a ⊆ _ from fun _ h => h.1) hp).trans
    (and_iff_right hp)

lemma quiet_no_edgeE (hx : x ∈ u.quiet) : x ∉ u.edgeE := by
  intro n
  obtain ⟨p, hp, rfl⟩ := u.second_sub (u.edgeE_sub n)
  obtain ⟨y, d, rfl⟩ := h.extent.slice_label hp ((h.attached.panel_dawn hp).mp hx)
  exact (h.panel_edgeE hp).mp n (h.trim.phys_extent.slice_mem.mpr d)

lemma mark_edges {z} (hz : z ∈ a.fold) :
    u.seat.mark a z ∈ u.edgeE ↔ u.seat.mark a z ∈ u.edgeF := by
  have hz' : tx 0 z ∈ a.b.late.K := hz
  have e : u.seat.mark a z ∈ u.edgeF ↔ a.c.sec z = rad z := by
    rw [h.seat.fold_eq hz, h.future_edgeF hz']
    exact h.hearth.shape.mark hz'
  rw [e]
  obtain ⟨_, _, cert⟩ := h.cert
  by_cases d : z ∈ Glue.baseDisk
  · have l := (h.hearth.fold_iff.mp hz).1
    have le := ((h.hearth.shape.bottom z).mp hz').2
    rw [h.attached.mark_disk d, h.panel_edgeE (h.hearth.mark_room hz d),
      h.trim.mark_phys l d, h.hearth.phys_label cert l]
    exact ⟨fun n => le.antisymm (le_of_not_gt n), fun e => not_lt.mpr e.ge⟩
  · refine iff_of_false (fun n => d ((h.attached.mark_chamber hz).mp
      (u.second_sub (u.edgeE_sub n)))) (fun e => d ?_)
    have r := (cert.sec_lt_rim z).le
    exact (radClock_nonpos.mpr (e.symm.trans_le r)).trans (by norm_num)

lemma fold_edges (hx : x ∈ u.low) (hy : x ∈ u.stairs) :
    x ∈ u.edgeE ↔ x ∈ u.edgeF := by
  have m : x ∈ u.seat.mark a '' a.fold := h.seat.inter_fold ▸ (show x ∈ _ ∩ _ from ⟨hx, hy⟩)
  obtain ⟨_, hz, rfl⟩ := m
  exact h.mark_edges hz

/-!
## Incidences at the affine cut

The master intersection is known: exactly the pulse bottom. To find
how *individual* old tiles meet the pulse, compare faces at the old
spacelike seams. The cut meets Quiet along precisely its lower portion
and Stairs along precisely its upper portion. No meeting with Chamber.
Thus any triple meetings here do not involve the regular horizon.
-/

lemma cut_eq_bottom : a.b.cut = b.bottom := by
  ext p
  constructor
  · rintro ⟨t, r, edge⟩
    exact ⟨t.trans h.seam.symm, r, show W p ∈ Icc 0 (b.height b.v0 (N p)) by
      rwa [h.height _ (rad_N r)]⟩
  · rintro ⟨t, r, edge⟩
    exact ⟨t.trans h.seam, r, by rw [← h.height _ (rad_N r)]; exact edge⟩

lemma cut_sub : a.b.cut ⊆ b.earlyP := h.cut_eq_bottom ▸ h.foot.shape.bottom_sub

lemma old_inter_K : u.old ∩ u.foot.K = u.foot.B := by
  rw [old, h.meets.inter, h.cut_eq_bottom]
  rfl

lemma old_disjoint_D : Disjoint u.old u.foot.D := by
  refine disjoint_left.mpr fun x ho hd => disjoint_left.mp h.foot.BD ?_ hd
  rw [← h.old_inter_K]
  exact ⟨ho, .inr hd⟩

lemma old_inter_S : u.old ∩ u.foot.S = u.foot.B := by
  refine Set.Subset.antisymm ?_ (fun x hx => ⟨?_, h.foot.subB hx⟩)
  · rw [← h.old_inter_K]
    exact fun _ hx => ⟨hx.1, .inl hx.2⟩
  · rw [← h.old_inter_K] at hx
    exact hx.1

lemma cut_range : u.old ∩ u.foot.S = u.foot.pp '' a.b.cut := by
  rw [h.old_inter_S, h.cut_eq_bottom]
  rfl

lemma cut_lo (hp : p ∈ a.b.lo) :
    u.seat.past (a.b.past.χ p) = u.foot.pp p :=
  (h.meets.lo p hp).eq_of_nhds

lemma cut_hi (hp : p ∈ a.b.hi) :
    u.seat.future (a.b.late.χ p) = u.foot.pp p :=
  (h.meets.hi p hp).eq_of_nhds

lemma low_lo (hp : p ∈ a.b.cut) (hx : u.foot.pp p ∈ u.low) : p ∈ a.b.lo := by
  rcases le_total (W p) (a.b.seam (N p)) with hl | hr
  · exact ⟨hp, hl⟩
  · have hi : p ∈ a.b.hi := ⟨hp, hr⟩
    rw [← h.cut_hi hi] at hx
    exact ⟨hp, ((h.hearth.shape.late.bottom_cut hi).mp
      ((h.seat.future_below (h.hearth.shape.late.cut.mapsTo hi).1).mp hx)).le⟩

lemma stairs_hi (hp : p ∈ a.b.cut) (hx : u.foot.pp p ∈ u.stairs) : p ∈ a.b.hi := by
  rcases le_total (a.b.seam (N p)) (W p) with hr | hl
  · exact ⟨hp, hr⟩
  · have lo : p ∈ a.b.lo := ⟨hp, hl⟩
    rw [← h.cut_lo lo] at hx
    exact ⟨hp, ((h.hearth.shape.past.bottom_cut lo).mp
      ((h.quiet_roof (h.hearth.shape.past.cut.mapsTo lo).1).mpr (.inr hx))).ge⟩

lemma quiet_S_lo (hx : x ∈ u.quiet) (hs : x ∈ u.foot.S) :
    ∃ p ∈ a.b.lo, u.foot.pp p = x := by
  have i : x ∈ u.old ∩ u.foot.S := ⟨u.quiet_sub hx, hs⟩
  rw [h.cut_range] at i
  obtain ⟨p, hp, rfl⟩ := i
  exact ⟨p, h.low_lo hp (.inl hx), rfl⟩

lemma stairs_S_hi (hx : x ∈ u.stairs) (hs : x ∈ u.foot.S) :
    ∃ p ∈ a.b.hi, u.foot.pp p = x := by
  have i : x ∈ u.old ∩ u.foot.S := ⟨u.stairs_sub hx, hs⟩
  rw [h.cut_range] at i
  obtain ⟨p, hp, rfl⟩ := i
  exact ⟨p, h.stairs_hi hp hx, rfl⟩

lemma pp_src : b.earlyP ⊆ u.foot.pp.source :=
  fun _ hp => h.foot.srcP (.inl hp)

lemma pp_S : MapsTo u.foot.pp b.earlyP u.foot.S :=
  fun _ hp => (h.foot.sP (h.pp_src hp)).mpr hp

lemma past_S (hp : p ∈ a.b.past.K) :
    u.seat.past p ∈ u.foot.S ↔ a.b.past.f p = 0 := by
  constructor
  · intro hs
    obtain ⟨q, hq, e⟩ := h.quiet_S_lo (mem_image_of_mem _ hp) hs
    have k := h.hearth.shape.past.cut.mapsTo hq
    rw [← h.inj_past k.1 hp ((h.cut_lo hq).trans e)]
    exact k.2
  · intro e
    obtain ⟨q, hq, rfl⟩ := h.hearth.shape.past.cut.surjOn (show p ∈ _ from ⟨hp, e⟩)
    rw [h.cut_lo hq]
    exact h.pp_S (h.cut_sub hq.1)

lemma future_S (hp : p ∈ a.b.late.K) :
    u.seat.future p ∈ u.foot.S ↔ a.b.late.f p = 0 := by
  constructor
  · intro hs
    obtain ⟨q, hq, e⟩ := h.stairs_S_hi (mem_image_of_mem _ hp) hs
    have k := h.hearth.shape.late.cut.mapsTo hq
    rw [← h.inj_future k.1 hp ((h.cut_hi hq).trans e)]
    exact k.2
  · intro e
    obtain ⟨q, hq, rfl⟩ := h.hearth.shape.late.cut.surjOn (show p ∈ _ from ⟨hp, e⟩)
    rw [h.cut_hi hq]
    exact h.pp_S (h.cut_sub hq.1)

lemma chamber_no_S (hx : x ∈ u.chamber) : x ∉ u.foot.S := by
  intro hs
  have i : x ∈ u.old ∩ u.foot.S := ⟨u.chamber_sub hx, hs⟩
  rw [h.cut_range] at i
  obtain ⟨p, hp, rfl⟩ := i
  have lo := h.low_lo hp (.inr hx)
  have k := h.hearth.shape.past.cut.mapsTo lo
  rw [← h.cut_lo lo] at hx
  obtain ⟨_, d, e⟩ := (h.attached.past_chamber k.1).mp hx
  exact (h.hearth.disk_safe d).ne ((congrArg _ e).trans k.2)

lemma pp_CH (hp : p ∈ b.earlyP) :
    u.foot.pp p ∈ u.foot.CH ↔ b.lag p = 0 :=
  (u.foot.pp.injOn.mem_image_iff (show b.ch ⊆ _ from fun _ h' => h.pp_src h'.1)
    (h.pp_src hp)).trans (and_iff_right hp)

lemma cut_CH (hp : p ∈ a.b.cut) :
    u.foot.pp p ∈ u.foot.CH ↔ W p = a.b.edge (N p) := by
  have t := hp.1.trans h.seam.symm
  rw [h.pp_CH (h.cut_sub hp), Ferry.lag, sub_eq_zero]
  change b.height _ (N p) = W p ↔ _
  rw [t, h.height _ (rad_N hp.2.1)]
  exact eq_comm

lemma quiet_no_CH (hx : x ∈ u.quiet) : x ∉ u.foot.CH := by
  intro j
  obtain ⟨p, hp, rfl⟩ := h.quiet_S_lo hx (h.foot.subCH j)
  have lt := hp.2.trans_lt (h.hearth.shape.cut.bounds (rad_N hp.1.2.1)).2.1
  exact lt.ne ((h.cut_CH hp.1).mp j)

lemma seam_edges (hx : x ∈ u.stairs) (hs : x ∈ u.foot.S) :
    x ∈ u.edgeF ↔ x ∈ u.foot.CH := by
  obtain ⟨p, hp, rfl⟩ := h.stairs_S_hi hx hs
  rw [h.cut_CH hp.1, ← h.cut_hi hp, h.future_edgeF (h.hearth.shape.late.cut.mapsTo hp).1]
  exact h.hearth.shape.late.horizon_cut hp

/-! ### Restricting the full edge to tiles -/

lemma low_edge (hx : x ∈ u.low) : x ∈ u.edge ↔ x ∈ u.edgeE := by
  refine ⟨?_, fun h => .inl (.inl h)⟩
  rintro ((e | e) | e)
  · exact e
  · exact (h.fold_edges hx (u.edgeF_sub e)).mpr e
  · exact (hx.elim (fun m => (h.quiet_no_CH m) e)
      (fun m => h.chamber_no_S m (h.foot.subCH e))).elim

lemma quiet_no_edge (hx : x ∈ u.quiet) : x ∉ u.edge :=
  fun e => h.quiet_no_edgeE hx ((h.low_edge (.inl hx)).mp e)

lemma panel_edge (hp : p ∈ a.room) :
    u.seat.panel p ∈ u.edge ↔ p ∉ core a.trim.phys :=
  (h.low_edge (.inr (mem_image_of_mem _ hp))).trans (h.panel_edgeE hp)

lemma rear_edge (hp : p ∈ a.trim.ann) :
    u.rear p ∈ u.edge ↔ a.c.h.gap p = 0 :=
  (h.low_edge (.inr (u.second_sub (mem_image_of_mem _ hp)))).trans (h.rear_edgeE hp)

lemma stairs_edge (hx : x ∈ u.stairs) : x ∈ u.edge ↔ x ∈ u.edgeF := by
  refine ⟨?_, fun h => .inl (.inr h)⟩
  rintro ((e | e) | e)
  · exact (h.fold_edges (.inr (u.second_sub (u.edgeE_sub e))) hx).mp e
  · exact e
  · exact (h.seam_edges hx (h.foot.subCH e)).mpr e

lemma future_edge (hp : p ∈ a.b.late.K) :
    u.seat.future p ∈ u.edge ↔ a.b.h p = 0 :=
  (h.stairs_edge (mem_image_of_mem _ hp)).trans (h.future_edgeF hp)

lemma S_edge (hx : x ∈ u.foot.S) : x ∈ u.edge ↔ x ∈ u.foot.CH := by
  refine ⟨?_, Or.inr⟩
  rintro ((e | e) | e)
  · exact (h.chamber_no_S (u.second_sub (u.edgeE_sub e)) hx).elim
  · exact (h.seam_edges (u.edgeF_sub e) hx).mp e
  · exact e

lemma pp_edge (hp : p ∈ b.earlyP) :
    u.foot.pp p ∈ u.edge ↔ b.lag p = 0 :=
  (h.S_edge (h.pp_S hp)).trans (h.pp_CH hp)

/-!
## Past infinity as a closed missing face
-/

lemma omega_cont : Continuous u.X.Ω :=
  continuous_iff_continuousAt.mpr fun x => (h.tab.cd x (mem_univ _)).continuousAt

lemma open_physical : IsOpen u.physical :=
  isOpen_lt continuous_const h.omega_cont

lemma past_cases (hp : p ∈ a.b.past.K) : p ∈ NP.inside ∨ p ∈ NP.scri :=
  (lt_or_eq_of_le (h.hearth.past_cone hp)).imp
    (fun l => ⟨l, h.hearth.past_time hp⟩) (fun e => ⟨e, h.hearth.past_time hp⟩)

lemma past_sides (hp : p ∈ a.b.past.K) :
    (u.seat.past p ∈ u.physical ↔ p ∈ NP.inside) ∧ (u.X.Ω (u.seat.past p) = 0 ↔ p ∈ NP.scri) := by
  have s := h.seat.side_past _ (h.src_past hp)
  exact ⟨⟨fun z => (h.past_cases hp).resolve_right (fun k => (ne_of_gt z) (s.2 k)), s.1⟩,
    ⟨fun e => (h.past_cases hp).resolve_left (fun k => (s.1 k).ne' e), s.2⟩⟩

lemma minus_eq :
    u.minus = (u.quiet ∩ {x | u.X.Ω x = 0}) ∪ u.foot.M := by
  have m : a.apFace = b.minus := by
    ext p
    change (W p = 0 ∧ a.b.v ≤ p 0) ↔ b.v0 ≤ p 0 ∧ W p = 0
    rw [h.seam, and_comm]
  rw [minus, Seat.minus, m]
  suffices u.seat.past '' (a.b.past.K ∩ NP.scri) = u.quiet ∩ {x | u.X.Ω x = 0} by rw [this]; rfl
  apply Set.Subset.antisymm
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨mem_image_of_mem _ hp.1, (h.past_sides hp.1).2.mpr hp.2⟩
  · rintro _ ⟨⟨p, hp, rfl⟩, z⟩
    exact ⟨p, ⟨hp, (h.past_sides hp).2.mp z⟩, rfl⟩

lemma closed_minus : IsClosed u.minus :=
  h.minus_eq ▸ (h.closed_quiet.inter (isClosed_eq h.omega_cont continuous_const)).union
    h.foot.closedM

lemma open_arena : IsOpen u.arena := h.closed_minus.isOpen_compl

lemma minus_sub : u.minus ⊆ u.early := by
  rw [h.minus_eq]
  exact union_subset (fun _ hx => u.old_sub (u.quiet_sub hx.1))
    (fun _ hx => .inr (h.foot.subM hx))

lemma minus_zero (hx : x ∈ u.minus) : u.X.Ω x = 0 := by
  rw [h.minus_eq] at hx
  exact hx.elim And.right h.foot.omegaM

lemma physical_arena : u.physical ⊆ u.arena :=
  fun _ hx hy => (ne_of_gt hx) (h.minus_zero hy)

lemma S_minus (hx : x ∈ u.foot.S) : x ∈ u.minus ↔ x ∈ u.foot.M := by
  rw [h.minus_eq]
  refine ⟨?_, Or.inr⟩
  rintro (⟨q, z⟩ | m)
  · obtain ⟨p, hp, rfl⟩ := h.quiet_S_lo q hx
    refine ⟨p, ⟨(h.seam.trans hp.1.1.symm).le, ?_⟩, rfl⟩
    change u.X.Ω _ = 0 at z
    rw [h.foot.omegaP (h.pp_src (h.cut_sub hp.1)),
      div_eq_zero_iff] at z
    exact z.resolve_right h.foot.shape.Rpos.ne'
  · exact m

lemma K_minus (hx : x ∈ u.foot.K) : x ∈ u.minus ↔ x ∈ u.foot.M := by
  by_cases s : x ∈ u.foot.S
  · exact h.S_minus s
  · refine iff_of_false ?_ (fun m => s (h.foot.subM m))
    intro n
    exact disjoint_left.mp h.old_disjoint_D ((h.minus_sub n).resolve_right s) (hx.resolve_left s)

lemma quiet_arena (hx : x ∈ u.quiet) (ha : x ∈ u.arena) : x ∈ u.physical := by
  obtain ⟨p, hp, rfl⟩ := hx
  refine (h.past_sides hp).1.mpr ((h.past_cases hp).resolve_right (fun scri => ha ?_))
  exact .inl ⟨p, ⟨hp, scri⟩, rfl⟩

lemma old_arena (hx : x ∈ u.old) (ha : x ∈ u.arena) : x ∈ u.physical := by
  rcases hx with (k | k) | k
  · exact h.quiet_arena k ha
  · exact h.positive_chamber k
  · exact h.positive_stairs k

lemma omega_early (hx : x ∈ u.early) : 0 ≤ u.X.Ω x := by
  by_cases m : x ∈ u.minus
  · exact (h.minus_zero m).ge
  · exact hx.elim (fun o => le_of_lt (h.old_arena o m)) h.foot.omegaS

lemma positive_edge : u.edge ⊆ u.physical := by
  rintro x ((e | e) | e)
  · exact h.positive_chamber (u.second_sub (u.edgeE_sub e))
  · exact h.positive_stairs (u.edgeF_sub e)
  · exact h.foot.omegaCH e

lemma edge_sub : u.edge ⊆ u.early := by
  rintro x ((e | e) | e)
  · exact u.old_sub (u.chamber_sub (u.second_sub (u.edgeE_sub e)))
  · exact u.old_sub (u.stairs_sub (u.edgeF_sub e))
  · exact .inr (h.foot.subCH e)

end Input

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Setup
