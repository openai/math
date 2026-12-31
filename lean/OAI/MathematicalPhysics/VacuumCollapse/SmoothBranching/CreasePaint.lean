module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WorldCrossing
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Workspace.Pre.Pre
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGlobalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Crease.Family.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.BoxMatch

/-!
# Paint and its complement (Ii1)

The paint ℬ in the workspace is the future from arbitrarily deep in E.
This finitary definition avoids parametrizing causal curves all the way
back to the tip. We prove closedness **and** the prefix property: from a
painted point we can work back *in the paint* to any earlier (negative) level.
This suffices, e.g., for extracting generators. The proof uses compactness
for future causal paths starting from a compact E slice. The workspace
includes boundaries, even Scri. We need no timelike push-up at Scri here.

Given timelike tests on the temporary boundaries, we show that the
complement is a pre-region; in particular its closure misses those
boundaries.

Finally we provide the physical horizon interface for two later arguments:
* the construction of the smooth parametrization via compact families of
  generators (see `Crease.Family.API`); in particular, by pushing up
  timelike tests obtained from ambient chronology, we promote each *painted*
  ancestor of a horizon point to a *horizon* ancestor;
* given that parametrization, the seam test for existence of a crease
  (via `ObstructionAPI`; Ik2.2).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
@[expose] public section
noncomputable section

open Filter Set World
open scoped Topology

namespace World.Workspace
variable (w : Workspace)

/-- Reachable from arbitrarily deep in chamber E. -/
def paint : Set w.N :=
  {x | ∀ T : ℝ, ∃ q ∈ w.E, w.t q < T ∧ w.h.Causal w.W q x}

def preC : Set w.N := w.W \ w.paint

/-- The sector above (and including) the ring cut. -/
def sectorC : Set w.N := w.E ∪ w.Upper

open Classical in
/-- Equals t on E and zero in `Upper`. -/
def clockC (x : w.N) : ℝ := if x ∈ w.E then w.t x else 0

variable {x y : w.N}

lemma clockC_E (hx : x ∈ w.E) : w.clockC x = w.t x := ite_eq_left hx

lemma clockC_neg (h : w.clockC x < 0) : x ∈ w.E := by
  by_contra hx
  exact h.ne (ite_eq_right hx)

lemma paint_future (hx : x ∈ w.paint) (h : w.h.Causal w.W x y) : y ∈ w.paint := by
  intro T
  obtain ⟨q, hq, lt, c⟩ := hx T
  exact ⟨q, hq, lt, c.trans h⟩

lemma past_preC : w.h.PastSet w.W w.preC :=
  fun _ _ h hy => ⟨h.left_mem, fun hx => hy.2 (w.paint_future hx h)⟩

/-- Reachable from depth ≤ s. -/
def bandC (s : ℝ) := w.h.future w.W {x ∈ w.E | w.t x ≤ s}

lemma paint_bands : w.paint = ⋂ (s : Iio (0 : ℝ)), w.bandC s := by
  ext y
  rw [mem_iInter]
  constructor
  · intro hy s
    obtain ⟨x, hx, lt, c⟩ := hy s
    exact ⟨x, ⟨hx, lt.le⟩, c⟩
  · intro h T
    obtain ⟨s, hs⟩ := exists_lt (min 0 T)
    obtain ⟨h0, hT⟩ := lt_min_iff.mp hs
    obtain ⟨x, ⟨hx, ht⟩, c⟩ := h ⟨s, h0⟩
    exact ⟨x, hx, lt_of_le_of_lt ht hT, c⟩

namespace Good
variable {w} (g : w.Good)
include g

lemma sectorC_W : w.sectorC ⊆ w.W := union_subset g.e_W w.upper_W

lemma ring_sectorC (hx : x ∈ w.sectorC) : 0 ≤ w.ring x := by
  rcases hx with hx | hx
  · exact g.ring_of_E hx
  · exact g.ring_of_upper hx

lemma clockC_upper (hx : x ∈ w.Upper) : w.clockC x = 0 := by
  by_cases he : x ∈ w.E
  · exact (w.clockC_E he).trans ((g.upper_iff he).mp hx)
  · exact ite_eq_right he

private lemma cont_t : ContinuousOn w.t w.E :=
  (continuous_apply 0).comp_continuousOn g.ebox.continuousOn

lemma cont_clockC : ContinuousOn w.clockC w.sectorC :=
  (g.cont_t.congr (fun _ => w.clockC_E)).union_of_isClosed
    (continuousOn_const.congr (fun _ => g.clockC_upper)) g.ebox.closed g.closed_upper

lemma compact_sliceC (s : ℝ) : IsCompact {x ∈ w.E | w.t x = s} :=
  g.ebox.isCompact (K := {s}) isCompact_singleton

lemma sectorC_future (hx : x ∈ w.sectorC) (h : w.h.Causal w.W x y) : y ∈ w.sectorC :=
  g.E_or_upper h.right_mem (g.ring_crossing.future_nonneg h (g.ring_sectorC hx))

lemma ring_paint (hx : x ∈ w.paint) : 0 < w.ring x := by
  obtain ⟨q, hq, lt, h⟩ := hx (w.t x)
  exact lt_of_not_ge fun le => lt.ne
    (congrArg w.t (g.ring_crossing.eq h (g.ring_of_E hq) le))

lemma paint_sectorC : w.paint ⊆ w.sectorC := by
  intro x hx
  obtain ⟨q, hq, _, h⟩ := hx 0
  exact g.sectorC_future (.inl hq) h

lemma clockC_lt [Lor.PathTheory] (hx : x ∈ w.sectorC) (h : w.h.Causal w.W x y)
    (hne : x ≠ y) (lt : w.clockC y < 0) : w.clockC x < w.clockC y := by
  have ye := w.clockC_neg lt
  have xe := g.past_E h ye (g.ring_sectorC hx)
  rw [w.clockC_E xe, w.clockC_E ye]
  exact (g.convex_E.causal h xe ye).temporal_lt (g.good_W.mono g.e_W) g.temporal_t hne

lemma split_clockC {s : ℝ} (hs : s < 0) (h : w.h.Causal w.W x y)
    (hx : x ∈ w.E) (hle : w.t x ≤ s) (hge : s ≤ w.clockC y) :
    ∃ z ∈ w.E, w.t z = s ∧ w.h.Causal w.W x z ∧ w.h.Causal w.W z y := by
  obtain ⟨p, hp, m, rfl, rfl⟩ := h
  have left {u} (hu : u ∈ Icc (0 : ℝ) 1) : w.h.Causal w.W (p 0) (p u) :=
    let sub := Icc_subset_Icc (le_refl (0 : ℝ)) hu.2
    (hp.mono sub).causal hu.1 (m.mono_left sub)
  have m' : MapsTo p (Icc 0 1) w.sectorC :=
    fun _ hu => g.sectorC_future (.inl hx) (left hu)
  rw [← w.clockC_E hx] at hle
  obtain ⟨u, hu, e⟩ := intermediate_value_Icc zero_le_one
    (g.cont_clockC.comp hp.continuousOn m') ⟨hle, hge⟩
  have hz := w.clockC_neg (e.trans_lt hs)
  have sub := Icc_subset_Icc hu.1 (le_refl (1 : ℝ))
  exact ⟨_, hz, (w.clockC_E hz).symm.trans e, left hu, (hp.mono sub).causal hu.2 (m.mono_left sub)⟩

variable [Lor.LimitAPI] {K L : Set w.N}

/-- Any ray from the sector would be trapped in E. -/
lemma noRay_sectorC (p : ℝ → w.N) (hp : w.h.Ray w.W p) : p 0 ∉ w.sectorC := by
  intro hx
  have early (a : ℝ) (ha : 0 ≤ a) : p a ∈ w.E := by
    rcases g.sectorC_future hx (hp.causal le_rfl ha) with he | hu
    · exact he
    · exact (g.upper_noRay _ ((hp.shift ha).mono w.upper_W fun _ hb =>
        g.upper (hp.causal ha (le_add_of_nonneg_left hb)) hu)).elim
  let K := {x ∈ w.E | w.t x ∈ Icc (w.t (p 0)) 0}
  have k : IsCompact K := g.ebox.isCompact isCompact_Icc
  have hp' := hp.mono g.e_W (fun _ => early _)
  have good := g.good_W.mono g.e_W
  obtain ⟨a, ha, out⟩ := ((eventually_ge_atTop 0).and
    (hp'.escapes (g.temporal_t.stronglyCausal good) k (fun _ h => h.1))).exists
  have he := early a ha
  exact out ⟨he, (hp'.causal le_rfl ha).temporal_le g.temporal_t, g.t_nonpos he⟩

lemma compact_futureC (hK : K ⊆ w.sectorC) (k : IsCompact K) :
    IsCompact (w.h.future w.W K) :=
  g.good_W.isCompact_future_of_no_ray g.closed_W.isLocallyClosed k (hK.trans g.sectorC_W)
    fun p hp hx => g.noRay_sectorC p hp (hK hx)

lemma compact_pastC (hK : K ⊆ w.sectorC) (k : IsCompact K) (l : IsClosed L) :
    IsCompact (K ∩ w.h.past w.W L) := by
  have c := g.good_W.isCompact_causal_of_no_ray g.closed_W.isLocallyClosed k
    (hK.trans g.sectorC_W) fun p hp hx => g.noRay_sectorC p hp (hK hx)
  convert (c.inter_right (l.preimage continuous_snd)).image continuous_fst using 1
  ext x
  constructor
  · rintro ⟨hk, y, hl, h⟩
    exact ⟨(x, y), ⟨⟨hk, h⟩, hl⟩, rfl⟩
  · rintro ⟨p, ⟨⟨hk, h⟩, hl⟩, rfl⟩
    exact ⟨hk, _, hl, h⟩

variable {s : ℝ}

lemma closed_bandC (hs : s < 0) : IsClosed (w.bandC s) := by
  -- Below s these points are just E up to time s. To get above,
  -- we must split at the compact slice s.
  have e : w.bandC s =
      {x ∈ w.E | w.t x ≤ s} ∪ w.h.future w.W {x ∈ w.E | w.t x = s} := by
    ext y
    constructor
    · rintro ⟨x, ⟨hx, ht⟩, h⟩
      rcases le_total (w.clockC y) s with le | ge
      · have hy := w.clockC_neg (le.trans_lt hs)
        rw [w.clockC_E hy] at le
        exact .inl ⟨hy, le⟩
      obtain ⟨z, hz, e, _, zy⟩ := g.split_clockC hs h hx ht ge
      exact .inr ⟨z, ⟨hz, e⟩, zy⟩
    · rintro (hy | ⟨x, ⟨hx, e⟩, h⟩)
      · exact ⟨y, hy, .refl (g.e_W hy.1)⟩
      · exact ⟨x, ⟨hx, e.le⟩, h⟩
  rw [e]
  exact (g.cont_t.preimage_isClosed_of_isClosed g.ebox.closed isClosed_Iic).union
    (g.compact_futureC (fun _ hx => .inl hx.1) (g.compact_sliceC s)).isClosed

lemma closed_paint : IsClosed w.paint := by
  rw [w.paint_bands]
  exact isClosed_iInter fun s => g.closed_bandC s.2

/-- Paint prefix property. -/
lemma paint_prefix (hy : y ∈ w.paint) (hs : s < 0) (le : s ≤ w.clockC y) :
    ∃ z ∈ w.E, w.t z = s ∧ z ∈ w.paint ∧ w.h.Causal w.W z y := by
  let K := {z ∈ w.E | w.t z = s} ∩ w.h.past w.W {y}
  have k : IsCompact K :=
    g.compact_pastC (fun _ hz => .inl hz.1) (g.compact_sliceC s) isClosed_singleton
  suffices (K ∩ w.paint).Nonempty by
    obtain ⟨z, ⟨⟨hz, e⟩, _, rfl, h⟩, hpaint⟩ := this
    exact ⟨z, hz, e, hpaint, h⟩
  -- To meet finitely many bands, start deeper than all of them.
  rw [w.paint_bands]
  refine k.inter_iInter_nonempty _ (fun a => g.closed_bandC a.2) ?_
  intro u
  obtain ⟨t, b⟩ := (u.finite_toSet.image Subtype.val).bddBelow
  obtain ⟨x, hx, lt, h⟩ := hy (min s t)
  obtain ⟨hxs, hxt⟩ := le_min_iff.mp lt.le
  obtain ⟨z, hz, e, xz, zy⟩ := g.split_clockC hs h hx hxs le
  refine ⟨z, ⟨⟨hz, e⟩, y, rfl, zy⟩, mem_biInter fun a ha => ?_⟩
  exact ⟨x, ⟨hx, hxt.trans (b ⟨a, ha, rfl⟩)⟩, xz⟩

end Good
end World.Workspace

namespace Crease

/-- Additional geometry in the creased construction (placement input).

* The whole closed E rectangle through the stop is used, with spatial
  coordinate normalized to run on our fixed annulus; before its top
  and away from the stop it is physical.
* Past-set properties correspond to If2.1. In the intended application,
  use the margins as a two-sided ambient neighborhood. For `past_W`,
  at each point of closed W a short past portion ending there must stay
  in W. For `past_D`, in W, use the analogous forward assertion on the
  (closed) temporary boundaries. Details for checking those conditions:
  - At strict future exits (stop or uncovered fold, also their
    intersection), use the local temporal inequalities; at the stop
    seam, If1.2 "Signals" gives piecewise temporal with agreement.
  - Side: u nondecreasing. At its intersection with the covered fold,
    all the earlier side of the spacelike fold is included locally;
    on/future of the fold we have the u inequality for paths, also in
    a margin across the side.
  - Scri: y nonincreasing; at the corner, combine both optical
    inequalities. Use two-sided metrics preserving these barriers
    (cf. `Causal.Edge.Defs`, freezing for y ≤ 0).
-/
structure Geometry (w : Workspace) : Prop where
  ann : w.ann = eCoords
  past_W : w.h.PastSet univ w.W
  past_D : w.h.PastSet w.W w.D
  phys : ∀ ⦃x⦄, x ∈ w.E → x ∉ w.Upper → rad (sp (w.ec x)) ≠ stop → x ∈ w.P

/-- Timelike tests for inclusion (Ii1.1). -/
def Hot (w : Workspace) : Prop :=
  ∀ ⦃x⦄, (x ∈ w.W \ w.D ∨ (x ∈ w.E ∧ rad (sp (w.ec x)) = stop)) →
    ∃ q ∈ w.paint, w.h.Chron w.W q x

namespace Geometry
variable {w : Workspace} (G : Geometry w) (g : w.Good) {x y : w.N}
include G g

lemma temp (hx : x ∈ w.W \ w.D) :
    x ∈ w.Upper ∨ (x ∈ w.E ∧ rad (sp (w.ec x)) = stop) := by
  have hn : x ∉ w.P := fun hp => hx.2 (g.PD hp)
  rcases g.cover hx.1 with h | h | h | h
  · exact (hn (g.past_subset h)).elim
  · exact (hn (g.i_subset h)).elim
  · refine or_iff_not_imp_left.mpr fun hu => ⟨h, ?_⟩
    exact of_not_not fun ne => hn (G.phys h hu ne)
  · exact .inl h

lemma past_P : w.h.PastSet w.W w.P :=
  fun _ _ c hy => g.past_P (G.past_D.causal c (g.PD hy)) hy

variable [Lor.PathTheory]

lemma not_closure_preC (hx : x ∈ w.paint) (h : w.h.Chron w.W x y) :
    y ∉ closure w.preC := by
  -- Chronological relation open in ambient spacetime.
  have ev := (h.mono (subset_univ _)).eventually_right g.good isOpen_univ
  intro hy
  obtain ⟨z, hz, hz'⟩ := ((mem_closure_iff_frequently.mp hy).and_eventually ev).exists
  exact hz.2 (w.paint_future hx (G.past_W.causal (hz'.causal g.good) hz.1))

lemma avoid_stop (hot : Hot w) (he : x ∈ w.E) (hr : rad (sp (w.ec x)) = stop) :
    x ∉ closure w.preC := by
  obtain ⟨_, hq, h⟩ := hot (.inr ⟨he, hr⟩)
  exact G.not_closure_preC g hq h

variable [Lor.LimitAPI]

omit [Lor.PathTheory] in
lemma ancestor_D {s : ℝ} (hx : x ∈ w.D \ w.P) (hp : x ∈ w.paint) (hs : s < 0) :
    ∃ q ∈ w.E, w.t q = s ∧ q ∈ w.P ∧ q ∈ w.paint ∧ w.h.Causal w.D q x := by
  have le : s ≤ w.clockC x :=
    le_of_not_gt fun lt => hx.2 (g.e_phys ⟨w.clockC_neg (lt.trans hs), hx.1⟩)
  obtain ⟨q, hq, e, hpaint, h⟩ := g.paint_prefix hp hs le
  have c := G.past_D.causal h hx.1
  exact ⟨q, hq, e, g.e_phys ⟨hq, c.left_mem⟩, hpaint, c⟩

theorem pre (hot : Hot w) : w.Pre w.preC where
  closure_subset := by
    intro x hx
    have hw : x ∈ w.W := closure_minimal sdiff_subset g.closed_W hx
    by_contra hn
    obtain ⟨_, hq, h⟩ := hot (.inl ⟨hw, hn⟩)
    exact G.not_closure_preC g hq h hx
  nhds_W _ hx := inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
    (g.closed_paint.isOpen_compl.mem_nhds hx.2))
  pastSet := w.past_preC
  past_subset := fun _ hx => ⟨hx.1, fun hp => (g.ring_paint hp).not_ge (g.ring_of_past hx)⟩
  i_subset := fun _ hx => ⟨g.i_W hx, fun hp => (g.ring_paint hp).not_ge (g.ring_of_I hx)⟩
  finite_E := by
    intro p hp
    by_contra! h
    apply hp.1.2
    intro T
    obtain ⟨q, c, lt⟩ := h T
    exact ⟨q, c.left_mem, lt, c.mono g.e_W⟩

end Geometry
end Crease

/-! ## Physical horizon interface -/

namespace World.Workspace
abbrev HC (w : Workspace) := w.P ∩ frontier (w.preC ∩ w.P)

lemma HC_closure (w : Workspace) : w.HC ⊆ closure w.preC :=
  inter_subset_right.trans
    (frontier_subset_closure.trans (closure_mono inter_subset_left))
end World.Workspace

namespace Crease.Geometry

private lemma stop_ne {z : V 3} (hz : z ∈ interior annulus) : rad z ≠ stop := by
  have h : Tendsto (fun a : ℝ => a • z) (𝓝[>] 1) (𝓝 z) := by
    simpa only [one_smul, id_eq] using
      (show Tendsto id (𝓝[>] (1 : ℝ)) (𝓝 1) from tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).smul
        (tendsto_const_nhds (x := z))
  obtain ⟨a, ha, ha'⟩ := (eventually_mem_nhdsWithin.and
    (h.eventually_mem (mem_interior_iff_mem_nhds.mp hz))).exists
  have le := ha'.2
  change 1 < a at ha
  intro e
  rw [rad_smul, abs_of_pos (one_pos.trans ha), e] at le
  exact (lt_mul_of_one_lt_left stop_pos ha).not_ge le

variable {w : Workspace} (G : Geometry w) (g : w.Good) {x y : w.N}
include G g

lemma chamber_phys {p : V 4} (ht : p 0 < 0) (hp : p ∈ w.ann)
    (hne : rad (sp p) ≠ stop) : w.ec.symm p ∈ w.P := by
  have he := g.ebox.mapsTo_symm hp
  apply G.phys he
  · rw [g.upper_iff he, Workspace.t, g.ebox.right_inv hp]
    exact ht.ne
  · rwa [g.ebox.right_inv hp]

variable [Lor.PathTheory]

lemma chron_past_H (hy : y ∈ w.HC) (h : w.h.Chron w.P x y) :
    x ∈ w.preC ∩ w.P := by
  have sub := g.PD.trans g.DW
  exact ⟨⟨sub h.left_mem, fun hp =>
    G.not_closure_preC g hp (h.mono sub) (w.HC_closure hy)⟩, h.left_mem⟩

/-- No escape along a painted path ending on the physical horizon.
Timelike push-up is used only in P. -/
lemma before_H [Lor.PushAPI] (hx : x ∈ w.paint) (hy : y ∈ w.HC)
    (h : w.h.Causal w.P x y) : x ∈ w.HC := by
  have push : w.h.PushUp w.P :=
    (g.regular.of_le (by decide)).pushUp.change g.same
  have good := g.good.mono (subset_univ w.P)
  have freq := (good.frequent_chron (g.regular.isOpen.mem_nhds h.left_mem)).2
  refine ⟨h.left_mem, mem_closure_iff_frequently.mpr ?_, fun hi => (interior_subset hi).1.2 hx⟩
  exact freq.mono fun _ c => G.chron_past_H g hy (push.left c h)

variable [Lor.LimitAPI] (hot : Hot w)
include hot

lemma H_paint : w.HC ⊆ w.paint := by
  rintro x ⟨hp, hf⟩
  rw [((G.pre g hot).open_M g).frontier_eq] at hf
  exact of_not_not fun hn => hf.2 ⟨⟨g.DW (g.PD hp), hn⟩, hp⟩

lemma interior_of_H (hx : x ∈ w.HC) (he : x ∈ w.E) :
    sp (w.ec x) ∈ interior annulus := by
  have pos := g.ring_paint (G.H_paint g hot hx)
  have lo := mt (g.ring_e he).mpr pos.ne'
  have hi : rad (sp (w.ec x)) ≠ stop :=
    fun e => G.avoid_stop g hot he e (w.HC_closure hx)
  have ha := (g.ann_sub (g.ebox.mapsTo he)).2
  exact mem_interior_iff_mem_nhds.mpr (continuous_rad.continuousAt
    (Icc_mem_nhds (ha.1.lt_of_ne (Ne.symm lo)) (ha.2.lt_of_ne hi)))

lemma slice {s : ℝ} (hs : s < 0) : IsCompact {z ∈ w.HC | w.clockC z = s} := by
  -- On this slice the P condition in HC is automatic.
  have e : {z ∈ w.HC | w.clockC z = s} =
      {z ∈ w.E | w.t z = s} ∩ frontier (w.preC ∩ w.P) := by
    ext z
    constructor
    · rintro ⟨hz, ec⟩
      have he := w.clockC_neg (ec.trans_lt hs)
      exact ⟨⟨he, (w.clockC_E he).symm.trans ec⟩, hz.2⟩
    · rintro ⟨⟨he, ec⟩, hf⟩
      have hd := (G.pre g hot).closure_subset (closure_mono inter_subset_left hf.1)
      exact ⟨⟨g.e_phys ⟨he, hd⟩, hf⟩, (w.clockC_E he).trans ec⟩
  rw [e]
  exact (g.compact_sliceC s).inter_right isClosed_frontier

lemma diamond ⦃K L : Set w.N⦄ (k : IsCompact K) (hK : K ⊆ w.HC)
    (l : IsCompact L) (hL : L ⊆ w.HC) :
    IsCompact (w.g.future w.P K ∩ w.g.past w.P L) := by
  have sub : w.h.future w.W K ∩ w.h.past w.W L ⊆ w.P := by
    rintro _ ⟨_, _, hy, h⟩
    exact G.past_P g h (hL hy).1
  have hK' := (hK.trans (G.H_paint g hot)).trans g.paint_sectorC
  rw [g.same.future, g.same.past, ← Lor.diamond_restrict_eq sub (g.PD.trans g.DW)]
  apply g.compact_pastC _ (g.compact_futureC hK' k) l.isClosed
  rintro _ ⟨_, hx, h⟩
  exact g.sectorC_future (hK' hx) h

lemma ancestor [Lor.PushAPI] (hy : y ∈ w.HC) {s : ℝ} (hs : s < 0)
    (le : s ≤ w.clockC y) :
    ∃ x ∈ w.HC, w.clockC x = s ∧ w.g.Causal w.P x y := by
  obtain ⟨x, he, e, hx, h⟩ := g.paint_prefix (G.H_paint g hot hy) hs le
  have c := (G.past_P g).causal h hy.1
  rw [g.same.causal_rel]
  exact ⟨x, G.before_H g hx hy c, (w.clockC_E he).trans e, c⟩

open scoped ContDiff

/-- Horizon interface for the compact families of generators argument. -/
theorem family [Lor.PushAPI] {m : V 4 → Mat 4 4} (reg : w.g.Regular ∞ w.P)
    (box : BoxMatch w.g w.ec w.ann m) (sliced : ∀ p ∈ eCoords, Sliced (m p)) :
    Family.Input w.g w.P w.HC w.ec annulus m w.clockC where
  regular := reg
  strong := by
    rw [g.same.stronglyCausal]
    exact g.strong.mono (g.PD.trans g.DW)
  chamber p ht hx := by
    have hp : p ∈ w.ann := G.ann.symm ▸ (show p ∈ eCoords from ⟨ht.le, interior_subset hx⟩)
    exact ⟨g.ebox.target hp, G.chamber_phys g ht hp (stop_ne hx),
      box hp, sliced _ (g.ann_sub hp)⟩
  chart := g.ebox.chart
  sub := inter_subset_left
  achronal := by
    rw [g.same.chron]
    exact fun _ _ hx hy h => (G.chron_past_H g hy h).1.2 (G.H_paint g hot hx)
  convex := by
    rw [g.same.causal_rel]
    intro x y z hx hz hxy hyz
    have hp := w.paint_future (G.H_paint g hot hx) (hxy.mono (g.PD.trans g.DW))
    exact G.before_H g hp hz hyz
  diamond := G.diamond g hot
  cont := g.cont_clockC.mono ((G.H_paint g hot).trans g.paint_sectorC)
  early _ hy hty := by
    have he := w.clockC_neg hty
    exact ⟨g.ebox.source he, (w.clockC_E he).symm, G.interior_of_H g hot hy he⟩
  strict := by
    rw [g.same.causal_rel]
    exact fun _ _ hx _ h => g.clockC_lt (g.paint_sectorC (G.H_paint g hot hx))
      (h.mono (g.PD.trans g.DW))
  slice _ := G.slice g hot
  ancestor _ hy _ hs lt := G.ancestor g hot hy hs lt.le

/-- The obstruction can be applied on a fixed spatial slice of E. -/
theorem exists_crease [ObstructionAPI] (par : Param w.g w.P w.HC) :
    ∃ x ∈ w.HC, w.g.CreaseAt w.HC x := by
  obtain ⟨s, hs⟩ := exists_lt (0 : ℝ)
  let f (z : V 3) := w.ec.symm (tx s z)
  have ta : MapsTo (tx s) annulus w.ann := by
    rw [G.ann]
    exact fun _ hz => tx_mem_eCoords.mpr ⟨hs.le, hz⟩
  have fe : MapsTo f annulus w.E := g.ebox.mapsTo_symm.comp ta
  have fs {z} (hz : z ∈ annulus) : sp (w.ec (f z)) = z := by
    rw [show w.ec (f z) = _ from g.ebox.right_inv (ta hz), sp_tx]
  have ft {z} (hz : z ∈ annulus) : w.t (f z) = s :=
    congrArg (· 0) (g.ebox.right_inv (ta hz))
  have hp := G.pre g hot
  refine Exists.elim (ObstructionAPI.exists_crease par Subset.rfl (hp.open_M g)
    f ?_ ?_ ?_ ?_ ?_) (fun _ hc => ⟨_, hc.2.mem, hc.2⟩)
  · have ct : Continuous (tx s : V 3 → _) :=
      (txCLE 3).continuous.comp (continuous_const.prodMk continuous_id)
    exact g.ebox.continuousOn_symm.comp ct.continuousOn ta
  · intro z hr
    have hz := mem_annulus_of_rim hr
    apply hp.i_M g
    rwa [g.rim_E (fe hz), fs hz]
  · intro z hr h
    have hz : z ∈ annulus := ⟨rim_lt_stop.le.trans hr.ge, hr.le⟩
    exact G.avoid_stop g hot (fe hz) (by rwa [fs hz]) (closure_mono inter_subset_left h)
  · intro z hz
    exact G.chamber_phys g hs (ta ⟨hz.1.le, hz.2.le⟩) (by rw [sp_tx]; exact hz.2.ne)
  · -- No return on a temporal slice.
    rw [g.same.causal_rel]
    intro a ha _ b hb _ h
    have ha' : a ∈ annulus := ⟨ha.1.le, ha.2.le⟩
    have hb' : b ∈ annulus := ⟨hb.1.le, hb.2.le⟩
    suffices e : f a = f b by rw [← fs ha', ← fs hb', e]
    by_contra ne
    have c := g.convex_E.causal (h.mono (g.PD.trans g.DW)) (fe ha') (fe hb')
    have lt := c.temporal_lt (g.good_W.mono g.e_W) g.temporal_t ne
    exact lt.ne ((ft ha').trans (ft hb').symm)

end Crease.Geometry

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
