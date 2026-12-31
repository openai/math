module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.EH.Basics
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Identification and extent of the late horizon

Spatial and temporal extent statements for the long phases. We show
that each ruling eventually lies in the chart with time tending to
infinity. This yields the settling conclusion.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.EH

set_option autoImplicit false

public section

/-!
## The graph in the domain of development

Exactly one omission (a generator) at contact.
-/

open SmoothBranching
open Set Filter Topology Kerr SmoothBranching.Lor

noncomputable section

@[expose] def tail {S : Scene} (D : Deck S) (d : Backdrop) : KerrTail S.N :=
  ⟨D.c, wallX, d.h⟩

namespace Back
variable {d : Backdrop} {H L : ℝ} (h : Back d H L)
variable {z : V 4} {t : ℝ} {n : V 3}
include h

lemma gen_gap (ht : 0 ≤ t) (hn : rad n = 1) : d.h.gap (d.generator n t) = 0 :=
  h.pt_gap ht ((h.delay.bij_D ht).mapsTo hn)

lemma gen_bulk (ht : 0 < t) (hn : rad n = 1) : d.generator n t ∈ bulk :=
  h.pt_bulk ht ((h.delay.bij_D ht.le).mapsTo hn)

lemma gen_zero (n) : d.generator n 0 = d.h.pt 0 n := by
  rw [Backdrop.generator, h.delay.D_zero]

lemma generated (hz : z ∈ bulk) (hg : d.h.gap z = 0) :
    ∃ n, rad n = 1 ∧ d.generator n (z 0) = z := by
  obtain ⟨n, hn, he⟩ := (h.delay.bij_D hz.1.le).surjOn (rad_ang (bulk_two hz))
  exact ⟨n, hn, by rw [Backdrop.generator, he, Height.pt_repr hg]⟩

end Back

namespace Long
variable {S : Scene} {D : Deck S} {p : Place S.N} {d : Backdrop} {b C B H L : ℝ} {f : News}
variable (h : Long D p d b C B H L f)

variable {z w : V 4} {n : V 3}
include h

lemma cap (hw : w ∈ D.cap) : d.h.gap w ≤ 0 := by
  have hr := h.phase.long h.long _ (rad_ang (dom_two hw.1))
  rw [Height.gap, hw.2.1]
  exact sub_nonpos.mpr (hr.trans hw.2.2)

lemma safe (hg : 0 < d.h.gap z) : z ∉ D.cyl.future D.cap := by
  rw [h.deleted]
  rintro ⟨w, hw, he⟩
  exact hg.not_ge ((h.delay.inside he (h.cap hw)).trans
    (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (h.cap hw)))

/-- If a point on a generator is deleted, it must be because
the start of that generator was already at the cap edge. -/
lemma hit (hz : z ∈ bulk) (hg : d.h.gap z = 0) (hd : z ∈ D.cyl.future D.cap) :
    ∃ n, rad n = 1 ∧ d.h (0,n) = D.f n ∧ z = d.generator n (z 0) := by
  obtain ⟨w, hw, he⟩ := h.deleted.mp hd
  have hs : d.h.gap w = 0 := by
    by_contra ne
    exact hg.not_lt ((h.delay.inside he (h.cap hw)).trans_lt
      (mul_neg_of_pos_of_neg (Real.exp_pos _) (lt_of_le_of_ne (h.cap hw) ne)))
  have hn := rad_ang (dom_two hw.1)
  refine ⟨_, hn, le_antisymm (h.phase.long h.long _ hn) (hw.2.2.trans ?_), ?_⟩
  · rw [← hw.2.1, sub_eq_zero.mp hs]
  · obtain ⟨m, hm, hmz⟩ := h.generated hz hg
    have hc : d.cyl.Causal (d.generator (ang w) 0) (d.generator m (z 0)) := by
      rwa [hmz, h.gen_zero, ← hw.2.1, Height.pt_repr hs]
    rw [((h.delay.causal_generator hn hm le_rfl).mp hc).1, hmz]

lemma hit_of_contact (hn : rad n = 1) (he : d.h (0,n) = D.f n) {t : ℝ} (ht : 0 ≤ t) :
    d.generator n t ∈ D.cyl.future D.cap := by
  rw [h.deleted]
  refine ⟨_, ?_, (h.delay.causal_generator hn hn le_rfl).mpr ⟨rfl, ht⟩⟩
  rw [h.gen_zero]
  refine ⟨⟨le_refl (0:ℝ), ?_⟩, rfl, ?_⟩
  · rw [Height.x_pt (h.two le_rfl) hn]
    exact Ioo_subset_Icc_self (h.inside le_rfl)
  · rw [h.pt_ang le_rfl hn, Height.x_pt (h.two le_rfl) hn, he]

lemma safe_deep (hb : C < b) (hz : z ∈ bulk) (hg : d.h.gap z = 0) :
    z ∉ D.cyl.future D.cap := by
  intro hd
  obtain ⟨_, hn, he, -⟩ := h.hit hz hg hd
  exact (h.phase.deep hb _ hn).ne he

lemma scri_safe (hz : z ∈ d.cyl.dom) (he : x z = 0) : z ∉ D.cyl.future D.cap := by
  apply h.safe
  rw [Height.gap, he, sub_zero]
  exact (h.inside hz.1).1

variable [Deck.API] [PathTheory]

lemma generator (hn : rad n = 1) : (tail D d).Generator (D.sky p) (d.generator n) := by
  refine ⟨fun t ht => ⟨h.gen_bulk ht hn, rfl, h.gen_gap ht.le hn⟩, fun s t hs ht => ?_⟩
  exact h.causal (((h.delay.causalOn_generator hn).mono
    (fun _ hu => hs.le.trans hu.1)).causal ht.le fun _ hu => h.gen_bulk (hs.trans_le hu.1) hn)

lemma omission : ∃ q, (b = C → (tail D d).Generator (D.sky p) q) ∧
    ∀ z ∈ bulk, d.h.gap z = 0 →
      (D.c.symm z ∉ S.R ↔ b = C ∧ z = q (z 0)) := by
  have deleted {z} (hz : z ∈ bulk) : D.c.symm z ∉ S.R ↔ z ∈ D.cyl.future D.cap := by
    rw [h.ok.R_symm (bulk_half hz), and_iff_left hz.2.1, not_not]
  by_cases hb : b = C
  · obtain ⟨n, hn, he⟩ := h.phase.contact hb
    refine ⟨_, fun _ => h.generator hn, fun z hz hg => ?_⟩
    rw [deleted hz, and_iff_right hb]
    constructor
    · intro hd
      obtain ⟨m, hm, hem, eh⟩ := h.hit hz hg hd
      rwa [← (he m hm).mp hem]
    · intro eh
      rw [eh]
      exact h.hit_of_contact hn ((he _ hn).mpr rfl) hz.1.le
  · refine ⟨fun _ => 0, fun e => (hb e).elim, fun z hz hg => ?_⟩
    rw [deleted hz]
    exact iff_of_false (h.safe_deep (lt_of_le_of_ne h.long (Ne.symm hb)) hz hg)
      (fun he => hb he.1)

end Long
end

/-! ## Full tail of the cylinder survives when the cap starts strictly inside -/

namespace Long
variable {S : Scene} {D : Deck S} {p : Place S.N} {d : Backdrop} {b C B H L : ℝ} {f : News}
variable (h : Long D p d b C B H L f)

include h

lemma deep (hb : C < b) : ∃ e < 0, ∀ z ∈ D.cap, d.h.gap z ≤ e := by
  let K := {n : V 3 | rad n = 1}
  have hne : K.Nonempty := ⟨Pi.single 0 1, show rad _ = 1 from by simp [rad]⟩
  have hc : ContinuousOn (fun n => d.h (0,n) - D.f n) K :=
    fun _ hn => (((h.cd le_rfl).continuousAt.comp
      (continuousAt_const.prodMk_nhds continuousAt_id)).sub
      (h.ok.edge.smooth _ hn).continuousAt).continuousWithinAt
  obtain ⟨n, hn, hmax⟩ := (isCompact_rad_eq _).exists_isMaxOn hne hc
  refine ⟨_, sub_neg.mpr (h.phase.deep hb _ hn), fun z hz => ?_⟩
  rw [Height.gap, hz.2.1]
  exact (sub_le_sub_left hz.2.2 _).trans (hmax (rad_ang (dom_two hz.1)))

/-- All sufficiently late points are unaffected by the deletion. -/
lemma survives (hb : C < b) :
    ∃ T, ∀ z ∈ D.cyl.dom, T ≤ z 0 → z ∉ D.cyl.future D.cap := by
  obtain ⟨e, he, he'⟩ := h.deep hb
  have hl := one_pos.trans_le h.delay.one_le
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    ((Real.tendsto_exp_atTop.comp (tendsto_id.atTop_div_const hl)).eventually
      (eventually_gt_atTop (-wallX / e)))
  refine ⟨T, fun z hz ht hd => ?_⟩
  obtain ⟨w, hw, hwz⟩ := h.deleted.mp hd
  have hi := h.delay.inside hwz ((he' w hw).trans he.le)
  rw [hw.2.1, sub_zero] at hi
  have lo : -wallX ≤ d.h.gap z :=
    (zero_sub _).symm.trans_le (sub_le_sub (h.inside hz.1).1.le hz.2.2)
  exact ((div_lt_iff_of_neg he).mp (hT _ ht)).not_ge
    ((lo.trans hi).trans (mul_le_mul_of_nonneg_left (he' _ hw) (Real.exp_pos _).le))

end Long

/-! ## Identification of the late horizon -/

namespace Long
variable {S : Scene} {D : Deck S} {p : Place S.N} {d : Backdrop} {b C B H L : ℝ} {f : News}
variable (h : Long D p d b C B H L f)

variable {z : V 4}
include h

lemma seen (hz : z ∈ bulk) : D.c.symm z ∈ (D.sky p).seen ↔ 0 < d.h.gap z := by
  rw [h.sight.seen_gap h.long _ ⟨h.ok.late (bulk_half hz), (h.phys hz).2⟩,
    h.ok.right (bulk_half hz)]

lemma visible (z : V 4) (hz : z ∈ bulk) :
    0 < d.h.gap z ↔ D.c.symm z ∈ S.R ∧ p.e (D.c.symm z) ∈ (D.sky p).visible := by
  rw [← h.seen hz]
  exact ⟨fun hy => ⟨hy.1, _, hy, rfl⟩,
    fun hy => (h.sight.signal.map_visible hy.1).mp hy.2⟩

lemma closure_seen (hz : z ∈ bulk) :
    D.c.symm z ∈ closure (D.sky p).seen ↔ 0 ≤ d.h.gap z := by
  rw [mem_closure_iff_frequently, ← D.c.symm.map_nhds_eq (h.target hz),
    frequently_map, frequently_congr ((open_bulk.eventually_mem hz).mono fun _ => h.seen)]
  constructor
  · intro hf
    by_contra! hn
    exact hf (((h.gap_cd hz).continuousAt.eventually (gt_mem_nhds hn)).mono fun _ he =>
      not_lt.mpr he.le)
  · intro hg hn
    exact h.gap_deriv hz (IsLocalMax.fderiv_eq_zero
      (hn.mono fun _ he => (not_lt.mp he).trans hg))

variable [PathTheory] [PushAPI]

lemma hor (hz : z ∈ patch D) : D.c.symm z ∈ (D.sky p).hor ↔ d.h.gap z = 0 := by
  have he : D.c.symm z ∈ (D.sky p).P := hz.2
  rw [Bridge.hor, h.sight.signal.open_seen.frontier_eq, mem_inter_iff, and_iff_left he,
    Set.mem_sdiff, h.closure_seen hz.1, h.seen hz.1, not_lt, and_comm, le_antisymm_iff.symm]

lemma horizon (hz : z ∈ patch D) :
    embed D p z ∈ (D.sky p).horizon univ ↔ d.h.gap z = 0 :=
  (h.sight.signal.map_horizon hz.2).trans (h.hor hz)

lemma black [Deck.API] : (D.sky p).hor.Nonempty := by
  by_contra he
  obtain ⟨q, -, miss⟩ := h.omission
  have all {n} (hn : rad n = 1) : ang (q 1) = n := by
    have hz := h.pt_bulk zero_lt_one hn
    have hg := h.pt_gap zero_le_one hn
    have eq : d.h.pt 1 n = q 1 :=
      ((miss _ hz hg).mp fun hr => he ⟨_, (h.hor ⟨hz, hr⟩).mpr hg⟩).2
    rw [← eq, h.pt_ang zero_le_one hn]
  have ha : rad (Pi.single 0 1 : V 3) = 1 := by simp [rad]
  have ne := neg_ne_self.mpr (rad_pos_iff.mp (ha.symm ▸ one_pos))
  exact ne ((all ((rad_neg _).trans ha)).symm.trans (all ha))

end Long

/-! ## A cylinder clock for all of the auxiliary spacetime -/

open Classical in
@[expose] noncomputable def tick {S : Scene} (D : Deck S) (y : S.N) :=
  if y ∈ S.L then D.c y 0 else 0

lemma tick_late {S : Scene} {D : Deck S} {y : S.N} (hy : y ∈ S.L) :
    tick D y = D.c y 0 :=
  ite_eq_left hy

lemma late_of_pos {S : Scene} {D : Deck S} {y : S.N} (ht : 0 < tick D y) : y ∈ S.L :=
  by_contra fun hn => ht.ne' (ite_eq_right hn)

namespace Work
variable {S : Scene} {D : Deck S} {p : Place S.N} {d : Backdrop} {b C B H L : ℝ} {f : News}
variable (h : Work D p d b C B H L f)

variable {y w : S.N}
include h

lemma tick_early (hy : y ∈ S.E) : tick D y = 0 := by
  by_cases hl : y ∈ S.L
  · exact (tick_late hl).trans ((h.ok.E_iff hl).mp hy)
  · exact ite_eq_right hl

lemma tick_nn (y : S.N) : 0 ≤ tick D y := by
  by_cases hl : y ∈ S.L
  · rw [tick_late hl]; exact (h.ok.halfL hl).1.1
  · rw [tick, ite_eq_right hl]

lemma tick_cts : ContinuousOn (tick D) S.A := by
  have he : ContinuousOn (tick D) S.E :=
    continuousOn_const.congr fun _ => h.tick_early
  have hl : ContinuousOn (tick D) S.L :=
    ((continuous_apply 0).comp_continuousOn (D.c.continuousOn.mono
      (fun _ => h.ok.source))).congr fun _ => tick_late
  intro y hy
  have point {s : Set S.N} (hc : ContinuousOn (tick D) s) (hcl : closure s ∩ S.A ⊆ s) :
      ContinuousWithinAt (tick D) s y :=
    (Classical.em (y ∈ closure s)).elim (fun he => hc y (hcl ⟨he,hy⟩)) continuousWithinAt_of_notMem_closure
  exact (point he h.ok.closedE).union (point hl h.ok.closedL)

lemma tick_coord {z} (hz : z ∈ domain) : tick D (D.c.symm z) = z 0 := by
  rw [tick_late (h.ok.late (domain_half hz)), h.ok.right (domain_half hz)]

lemma tick_pos (hy : y ∈ S.A) : 0 < tick D y ↔ y ∉ S.E := by
  constructor
  · exact fun ht he => ht.ne' (h.tick_early he)
  · intro he
    have hl := hy.resolve_left he
    exact lt_of_le_of_ne (h.tick_nn y) (fun e =>
      he ((h.ok.E_iff hl).mpr ((tick_late hl).symm.trans e.symm)))

lemma tick_patch (hr : y ∈ S.R) (ht : 0 < tick D y) : D.c y ∈ patch D :=
  let hl := late_of_pos ht
  ⟨⟨ht.trans_eq (tick_late hl), (h.ok.W_iff hl).mp hr.2, (h.ok.halfL hl).2⟩,
    show D.c.symm _ ∈ S.R from (h.ok.left hl).symm ▸ hr⟩

lemma later {r} (hr : 0 ≤ r) : y ∈ (tail D d).later r ↔ r < tick D y := by
  constructor
  · rintro ⟨z, ⟨hz, ht⟩, rfl⟩; exact ht.trans_eq (h.tick_coord hz).symm
  · intro ht
    have hl := late_of_pos (hr.trans_lt ht)
    have hm := h.ok.halfL hl
    rw [tick_late hl] at ht
    exact ⟨_, ⟨⟨hr.trans_lt ht, hm.1.2.1, hm.2⟩, ht⟩, h.ok.left hl⟩

lemma tick_D : ContinuousOn (tick D) S.D :=
  h.tick_cts.mono h.state.DA

variable [Deck.API] [PathTheory]

lemma tick_lt (hy : y ∈ S.L) (he : S.h.Causal S.D y w) (hne : y ≠ w) :
    tick D y < tick D w := by
  have he' := h.ok.causalL (he.mono h.ok.DA) hy
  rw [tick_late hy, tick_late he'.right_mem]
  exact he'.temporal_lt (h.ok.goodOn.mono S.LA) h.ok.temporal hne

lemma tick_le (he : S.h.Causal S.D y w) : tick D y ≤ tick D w := by
  rcases h.ok.DA he.left_mem with hearly|hl
  · exact (h.tick_early hearly).trans_le (h.tick_nn _)
  · rcases eq_or_ne y w with rfl|hne
    · exact le_rfl
    · exact (h.tick_lt hl he hne).le

end Work

/-! ## Extent of the completed exterior -/

namespace Long
open KerrTail
variable {S : Scene} {D : Deck S} {p : Place S.N} {d : Backdrop} {b C B H L : ℝ} {f : News}
variable (h : Long D p d b C B H L f)

variable {y : S.N}
include h

lemma exterior_iff : y ∈ exterior (D.sky p) ↔ y ∈ (D.sky p).lit ∪ (D.sky p).hor := by
  constructor
  · rintro (⟨hy, hv⟩|hs)
    · by_cases he : y ∈ (D.sky p).seen
      · exact .inl (.inl he)
      · exact .inr ⟨⟨(h.sight.signal.map_closure_visible hy).mp hv, fun hi =>
          he (interior_subset hi)⟩, hy⟩
    · exact .inl (.inr hs)
  · rintro ((hv|hs)|hh)
    · exact .inl ⟨hv.1, subset_closure ⟨_, hv, rfl⟩⟩
    · exact .inr hs
    · exact .inl ⟨hh.2, (h.sight.signal.map_closure_visible hh.2).mpr hh.1.1⟩

lemma closed_lit (hy : y ∈ exterior (D.sky p)) : y ∈ closure (D.sky p).lit ∧ y ∈ S.D := by
  rcases h.exterior_iff.mp hy with hv|hh
  · exact ⟨subset_closure hv, h.sight.signal.lit_subset hv⟩
  · exact ⟨closure_mono subset_union_left hh.1.1, hh.2.1⟩

variable [Deck.SkyAPI]

lemma full : D.cut.Complete ∧ S.scri ⊆ S.D :=
  h.ok.last_complete fun _ => h.scri_safe

lemma scri : (D.sky p).scri = S.scri := by
  ext y
  exact ⟨fun hy => ⟨h.ok.DA hy.1, fun hw => hy.2 ⟨hy.1, hw⟩⟩,
    fun hy => ⟨h.full.2 hy, fun hr => hy.2 hr.2⟩⟩

lemma depth (hy : y ∈ (D.sky p).lit) (hl : y ∈ S.L) : x (D.c y) ≤ high := by
  rcases hy with hv|hs
  · exact h.high_of_gap (h.ok.halfL hl).1.1
      ((h.sight.seen_gap h.long _ ⟨hl, hv.1.2⟩).mp hv).le
  · exact ((h.ok.scri_iff hl).mp (h.scri ▸ hs)).trans_le high_pos.le

variable [PathTheory]

lemma late_lit (hy : y ∈ (D.sky p).lit) (r : ℝ) :
    ∃ w ∈ (D.sky p).lit, r < tick D w ∧ S.h.Causal S.D y w := by
  obtain ⟨w, hw, hyw⟩ := h.sight.signal.past_scri.symm ▸ hy
  obtain ⟨⟨u,n⟩, rfl⟩ := h.ok.range_e.symm ▸ (h.scri ▸ hw)
  obtain ⟨s, hs⟩ := exists_gt r
  obtain ⟨v, hu, hv, ht⟩ := ((eventually_ge_atTop u).and
    ((eventually_ge_atTop 0).and (h.ok.eventually_time s))).exists
  have hv' : (v, n) ∈ D.cut.dom := by
    change (v : WithTop ℝ) < D.cut.last n
    rw [h.full.1]
    exact WithTop.coe_lt_top _
  refine ⟨D.e (v,n), .inr (h.scri.symm ▸ h.ok.e_scri _), ?_, hyw.trans
    (h.sight.signal.frame.causal h.sight.signal.collar hu hv')⟩
  rw [tick_late (h.ok.e_late hv), h.ok.time_chart hv]
  exact hs.trans_le (ht n)

lemma cross_lit {t} (hy : y ∈ (D.sky p).lit) (ht : tick D y < t) :
    ∃ w ∈ (D.sky p).lit, tick D w = t ∧ S.h.Causal S.D y w := by
  obtain ⟨_, hw, ht', q, hq, hm, rfl, rfl⟩ := h.late_lit hy t
  obtain ⟨a, ha, he⟩ := intermediate_value_Icc zero_le_one
    (h.tick_D.comp hq.continuousOn hm) ⟨ht.le, ht'.le⟩
  have rel {u v} (hu : 0 ≤ u) (hv : v ≤ 1) (he : u ≤ v) : S.h.Causal S.D (q u) (q v) :=
    (hq.mono (Icc_subset_Icc hu hv)).causal he (hm.mono_left (Icc_subset_Icc hu hv))
  exact ⟨_, h.sight.signal.past_lit (rel ha.1 le_rfl ha.2) hw, he, rel le_rfl ha.2 ha.1⟩

variable [Deck.API]

lemma rest (hb : C < b) (r : ℝ) (hr : 0 ≤ r) (K : Set S.N) (hk : K ⊆ S.D)
    (hc : IsCompact K) :
    ∃ K' ⊆ S.D, IsCompact K' ∧
      S.h.future S.D K ∩ exterior (D.sky p) ⊆ (tail D d).later r ∪ K' := by
  obtain ⟨T, hT⟩ := h.survives hb
  obtain ⟨t, ht, hTt⟩ := ((eventually_gt_atTop r).and (eventually_gt_atTop T)).exists
  have ht0 := hr.trans_lt ht
  let cut := {y ∈ S.L | D.c y 0 ∈ Icc t t ∧ x (D.c y) ∈ Icc 0 high}
  have cc : IsCompact cut := slab h.ok.toLate ht0.le t le_rfl high_lt
  have cs : cut ⊆ S.D := fun _ hy => (h.ok.D_iff hy.1).mpr
    (hT _ (h.ok.halfL hy.1).1 (hTt.le.trans hy.2.1.1))
  have gh : S.h.GH S.D := h.sight.signal.gh
  refine ⟨_, inter_subset_left.trans (future_subset ..), gh.diamond hc hk cc cs, ?_⟩
  rintro y ⟨hy, hv⟩
  by_cases he : r < tick D y
  · exact .inl ((h.later hr).mpr he)
  obtain ⟨hyc, hyd⟩ := h.closed_lit hv
  refine .inr ⟨hy, gh.relClosed_past cc cs ⟨hyd, mem_closure_iff_frequently.mpr ?_⟩⟩
  have hyt := (not_lt.mp he).trans_lt ht
  refine ((mem_closure_iff_frequently.mp hyc).and_eventually (eventually_nhdsWithin_iff.mp
    ((h.tick_D y hyd).eventually (gt_mem_nhds hyt)))).mono ?_
  rintro z ⟨hz, hzt⟩
  obtain ⟨w, hw, he, hzw⟩ := h.cross_lit hz (hzt (h.sight.signal.lit_subset hz))
  have hl := late_of_pos (he.symm ▸ ht0)
  refine ⟨w, ⟨hl, ?_, (h.ok.halfL hl).1.2.1, h.depth hw hl⟩, hzw⟩
  rw [← tick_late hl, he]
  exact ⟨le_rfl, le_rfl⟩

end Long

/-! ## Rulings continue to positive infinity in the cylinder -/

namespace Long
variable {S : Scene} {D : Deck S} {p : Place S.N} {d : Backdrop} {b C B H L : ℝ} {f : News}
variable (h : Long D p d b C B H L f)

include h

variable [PathTheory] [PushAPI]

lemma on_graph {y} (hy : y ∈ (D.sky p).hor) (ht : 0 < tick D y) :
    y ∈ zone D ∧ d.h.gap (D.c y) = 0 :=
  let hz := h.tick_patch hy.2 ht
  let he := h.ok.left (late_of_pos ht)
  ⟨⟨_, hz.1, he⟩, (h.hor hz).mp (he.symm ▸ hy)⟩

variable [Deck.API] [Deck.SkyAPI] [LimitAPI] [GeoAPI] [NormalAPI] [KAPI]

lemma unbounded {q} (hq : Ruling D p q) (r : ℝ) :
    ∃ t ≥ 0, r < tick D (q t) := by
  by_contra! bound
  have hr := (h.tick_nn (q 0)).trans (bound 0 le_rfl)
  rcases h.long.lt_or_eq with hb|hb
  · obtain ⟨K, hk, hc, rest⟩ := h.rest hb r hr {q 0}
      (singleton_subset_iff.mpr (hq.ray.mapsTo self_mem_Ici)) isCompact_singleton
    have hm : ∀ᶠ t in atTop, q t ∈ K := by
      filter_upwards [eventually_ge_atTop 0] with t ht
      exact (rest ⟨⟨_, rfl, hq.ray.causal le_rfl ht⟩,
        h.exterior_iff.mpr (.inr (hq.hor ht))⟩).resolve_left
        (fun hl => ((h.later hr).mp hl).not_ge (bound _ ht))
    obtain ⟨y, hy, e⟩ := endpoint h.sight.signal.gh.strong hc hk hq.ray.causalOn hm
    exact hq.ray.future y (hk hy) e
  · obtain ⟨s, hs, he⟩ := h.base.enters (h.sight.tip hb.ge) hq
    have hp := (h.tick_pos (h.ok.DA (hq.ray.mapsTo hs))).mpr he
    let K := {y ∈ S.L | D.c y 0 ∈ Icc 0 r ∧ x (D.c y) ∈ Icc low high}
    have hc : IsCompact K := slab h.ok.toLate le_rfl r low_pos.le high_lt
    have hm : ∀ᶠ t in atTop, q t ∈ K := by
      filter_upwards [eventually_ge_atTop s] with t ht
      have ht0 := hs.trans ht
      have hp := hp.trans_le (h.tick_le (hq.ray.causal hs ht))
      have hl := late_of_pos hp
      exact ⟨hl, by rw [← tick_late hl]; exact ⟨hp.le, bound t ht0⟩,
        h.toBack.bounded (h.ok.halfL hl).1.1 (h.on_graph (hq.hor ht0) hp).2⟩
    obtain ⟨y, hy, e⟩ :=
      endpoint h.ok.gh_late.strong hc (fun _ h => h.1) hq.ray.causalOn hm
    exact h.base.no_finish hq
      ⟨S.LA hy.1, (h.ok.W_iff hy.1).mpr (low_pos.trans_le hy.2.2.1)⟩ e

lemma escapes {q} (hq : Ruling D p q) : Tendsto (tick D ∘ q) atTop atTop := by
  refine tendsto_atTop.mpr fun r => ?_
  obtain ⟨t, ht, hp⟩ := h.unbounded hq r
  exact (eventually_ge_atTop t).mono fun _ hu => hp.le.trans (h.tick_le (hq.ray.causal ht hu))

open KerrTail

lemma cofinal (r) (y) (hr : 0 ≤ r) (hy : y ∈ exterior (D.sky p)) :
    ∃ w ∈ exterior (D.sky p) ∩ (tail D d).later r, S.h.Causal S.D y w := by
  rcases h.exterior_iff.mp hy with hv|hh
  · obtain ⟨w, hw, ht, he⟩ := h.late_lit hv r
    exact ⟨w, ⟨h.exterior_iff.mpr (.inl hw), (h.later hr).mpr ht⟩, he⟩
  · obtain ⟨q, hq, rfl⟩ := h.base.ruling hh
    obtain ⟨t, ht, hp⟩ := h.unbounded hq r
    exact ⟨_, ⟨h.exterior_iff.mpr (.inr (hq.hor ht)), (h.later hr).mpr hp⟩,
      hq.ray.causal le_rfl ht⟩

lemma cross_hor {r y} (hy : y ∈ (D.sky p).hor) (hr : tick D y ≤ r) :
    ∃ w ∈ (D.sky p).hor, tick D w = r ∧ S.h.Causal S.D y w := by
  obtain ⟨q, hq, rfl⟩ := h.base.ruling hy
  obtain ⟨t, ht, hp⟩ := h.unbounded hq r
  obtain ⟨s, hs, he⟩ := intermediate_value_Icc ht
    ((h.tick_D.comp hq.ray.causalOn.continuousOn hq.ray.mapsTo).mono Icc_subset_Ici_self)
    ⟨hr, hp.le⟩
  exact ⟨_, hq.hor hs.1, he, hq.ray.causal le_rfl hs.1⟩

/-! ## Settling of the late exterior -/

theorem good : (tail D d).Good D.R d.m.final p.g univ (D.sky p) (b = C) where
  unit_pos := h.ok.R_pos
  rotating := ⟨h.small, h.spin⟩
  width := ⟨h.width.2, show wallX < _ from by norm_num [wallX]⟩
  iso := h.state.iso.of_le (by decide)
  chart := h.ok.chart.of_le (by decide)
  target := domain_half.trans h.ok.target_half
  regular := h.regular.of_le (by decide)
  temporal := h.temporal
  settles := h.settles
  in_range _ _ ht _ := h.inside ht.le
  smooth _ _ ht _ := h.cd ht.le
  levels _ _ _ := h.levels _
  scri _ hz := by
    rw [h.scri]
    exact h.ok.scri_symm (domain_half hz)
  visible := h.visible
  horizon _ hz hr := h.horizon ⟨hz, hr⟩
  achronal _ _ := h.achronal
  omission := h.omission
  clock := ⟨tick D, h.tick_nn, fun _ hr _ => h.later hr, h.tick_D, fun _ _ => h.tick_le⟩
  cofinal := h.cofinal
  rest hn := h.rest (lt_of_le_of_ne h.long (Ne.symm hn))

end Long

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.EH
