module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GraphBarrier
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.KBound
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Setup.Address
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Setup.Input
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GeometryTube
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorCone
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGeoPath
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpace
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpaceBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpaceChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSpaceIso
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCd
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricNatural

/-!
# Signals, curvature and first measurements
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Setup

set_option autoImplicit false
noncomputable section

open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix
open _root_.Filter _root_.Set SmoothBranching.World SmoothBranching.World.Panel Pulse Pulse.Old
open scoped Topology _root_.ContDiff _root_.Matrix
variable {a : Hearth} {beacon : Law.Beacon} {b : Ferry}

namespace Input
variable {u : Setup a beacon b} {f : News} {m : V 4 → Mat 4 4}
variable (h : u.Input f m) {x y : u.X.N} {p q : V 4}
include h

section

variable [Lor.PathTheory] [AddressAPI]

lemma incidence [Lor.PushAPI] [Finale.API] : u.Incidence where
  eq_edge := h.eq_edge
  eq_front := by rw [h.eq_edge]; exact h.front_eq
  reach_front := by
    rw [h.eq_edge]
    intro _ k
    obtain ⟨_, hn, _, _, _, _, c⟩ := h.itinerary k
    refine ⟨_, ⟨c.right_mem, ?_⟩, c.mono fun _ e => .inl (h.edge_in e)⟩
    exact h.top_seam (h.top_iff.mpr ⟨h.edge_sub c.right_mem, _, h.edge_in_deck hn, rfl⟩)
  roomE _ hp := h.chamber_scene ⟨_, hp, rfl⟩
  chamber := h.rear_E0
  futureE _ hp := h.stairs_scene ⟨_, hp, rfl⟩
  future := h.future_E0
  pulseE := h.pulseE
  pulse := h.pulse_E0
  at_top := h.at_top

end

/-!
## Signals

We use the chamber signal tests as in World.SignalFinal: go out
to the rim, then flash through the E chamber. Use the radial barrier
to restrict the chronology to the actually placed chamber.

Here we keep explicit both timing inequalities (through-path length
and remaining time) to get the lower bound used for measurement. In
using the same lemma for communication to the Cauchy horizon, follow
a horizon ruling to get arbitrarily great through-path length.
-/

section

lemma chamber_AW : u.chamber ⊆ u.scene.A ∩ u.scene.W :=
  fun _ k => ⟨.inl (h.chamber_scene k).1.1, h.positive_chamber k⟩

lemma edge_AW : u.edge ⊆ u.scene.A ∩ u.scene.W :=
  fun _ k => ⟨.inl (h.edge_in k), h.positive_edge k⟩

lemma push_AW [Lor.PushAPI] : u.X.h.PushUp (u.scene.A ∩ u.scene.W) :=
  (h.reg.mono h.openAW (subset_univ _)).pushUp

lemma radio : CoreOut.Radio a.c.gi a.c.ge a.c.T :=
  let ⟨_, _, cert⟩ := h.cert; cert.chatter

lemma i_temp : (Lor.ofSlice a.c.gi).TemporalOn (fun p : V 4 => p 0) iCoords := by
  have v := h.radio.itube.temporal
  rw [Signal.tube_i] at v
  exact v

lemma i_good : (Lor.ofSlice a.c.gi).GoodOn iCoords := by
  have v := h.radio.itube.good
  rw [Signal.tube_i] at v
  exact v

omit h in
lemma ann_graph : a.trim.ann ⊆ Graph.chamber univ := fun _ hp => ⟨trivial, hp.1.2⟩

lemma e_temp : (Lor.ofSlice a.c.ge).TemporalOn (fun p : V 4 => p 0) a.trim.ann :=
  fun _ hp => h.radio.etube.temporal _ (ann_graph hp)

lemma rim_cross (hp : p ∈ iCoords) (r : rad (sp p) = rim) :
    switch p ∈ a.trim.phys ∧ switch p 0 = -(p 0) ∧
    u.rear (switch p) = u.seat.panel p := by
  have e : switch p 0 = -(p 0) := by
    change radClock (sp p) - p 0 = _
    rw [radClock_eq_zero.mpr r, zero_sub]
  have t := e.trans_le (neg_nonpos.mpr hp.1)
  have r' : rad (sp (switch p)) = rim := by rw [sp_switch, r]
  exact ⟨⟨⟨t, r'.ge, r'.le.trans rim_lt_stop.le⟩,
    h.horizon.gap_neg_of_rim t r'.le⟩, e, congrArg _ (switch_switch p)⟩

variable [Lor.PathTheory] [Graph.BarrierAPI]

open scoped Matrix.Norms.Elementwise in
omit [Lor.PathTheory] in
lemma past_ann : (Lor.ofSlice a.c.ge).PastSet (Graph.chamber univ) a.trim.ann := by
  intro x y c hy
  have c' : (Lor.ofSlice a.c.ge).Causal eCoords x y :=
    c.restrict fun z _ d => ⟨(d.temporal_le h.radio.etube.temporal).trans hy.1.1, d.left_mem.2⟩
  obtain ⟨_, _, cert⟩ := h.cert
  exact ⟨c'.left_mem, cert.null_ge.outflow.causal_nonpos h.horizon.reg
    (fun z t _ => ⟨(cert.reg_ge z t).1.of_le (by decide), (cert.reg_ge z t).2⟩)
    (fun _ hz => hz.1) c' hy.2⟩

/-- Catch q from chamber I. -/
lemma catchThrough {r}
    (c : (Lor.ofSlice a.c.ge).Causal a.trim.ann p q)
    (hr : r ∈ iCoords) (lo : a.c.T - q 0 ≤ r 0) (hi : r 0 ≤ -(p 0) - 2 * a.c.T) :
    u.X.h.Chron u.chamber (u.seat.panel r) (u.rear q) := by
  have t := h.radio.pos
  have rim_case {z} (hz : z ∈ iCoords) (e : rad (sp z) = rim)
      (l : r 0 ≤ z 0) (v : z 0 ≤ r 0 + a.c.T) :
      u.X.h.Chron u.chamber (u.seat.panel z) (u.rear q) := by
    obtain ⟨k, eq, ch⟩ := h.rim_cross hz e
    rw [← ch]
    refine (h.e_portal.chron_fwd
      (h.past_ann.chron h.radio.etube.good ?_ c.right_mem)).mono u.second_sub
    refine h.radio.flash.send (ann_graph (a.trim.phys_subset k)) ?_ (c.mono ann_graph) ?_ ?_
    · rw [sp_switch, e]
      norm_num [rim]
    · rw [eq]
      linarith only [hi, v]
    · rw [eq]
      linarith only [lo.trans l]
  rcases (mem_disk.mp hr.2).eq_or_lt with e | lt
  · exact rim_case hr e le_rfl (le_add_of_nonneg_right t.le)
  obtain ⟨z, e, v, w⟩ := h.radio.release hr lt (add_nonneg hr.1 t.le)
  exact ((h.i_portal.chron_fwd w).mono u.first_sub).trans
    (rim_case w.right_mem e ((w.causal h.i_good).temporal_le h.i_temp) v.le)

lemma send [Lor.PushAPI] [AddressAPI] (hx : x ∈ u.edge) :
    ∃ t : ℝ, (x ∈ u.scene.G → t = a.c.T) ∧
      ∀ p ∈ iCoords, t ≤ p 0 →
        u.X.h.Chron (u.scene.A ∩ u.scene.W) (u.seat.panel p) x := by
  obtain ⟨_, hn, s, hs, k, c, _⟩ := h.itinerary hx
  refine ⟨a.c.T - s, fun g => by rw [k g, sub_zero], fun p hp t => ?_⟩
  let z := p 0 + 2 * a.c.T
  have le : -z ≤ s := by dsimp [z]; linarith only [t, h.radio.pos]
  have hi : p 0 ≤ -(-z) - 2 * a.c.T := by
    rw [neg_neg]
    exact (add_sub_cancel_right _ _).ge
  have e := h.travelE (h.fold_unit hn) hs le
  exact h.push_AW.left ((h.catchThrough (e.mono horizonE_sub) hp t hi).mono h.chamber_AW)
    (c.mono h.edge_AW)

end

/-!
## The emitters in the scene
-/

section

lemma raw_emission : Emission (Lor.ofSlice a.c.gi) (interior iCoords) beacon.a beacon.γ :=
  ⟨h.live.emitter, h.live.plus, h.live.minus⟩

variable [Lor.PathTheory] {d : Bool} {s t : ℝ}

lemma emit_causal (hs : s ∈ u.scene.I d) (ht : t ∈ u.scene.I d) (le : s ≤ t) :
    u.X.h.Causal (u.scene.A ∩ u.scene.W) (u.scene.emit d s) (u.scene.emit d t) := by
  have r := h.raw_emission.emits d
  have c : (Lor.ofSlice a.c.gi).Causal iCoords (beacon.emit d s) (beacon.emit d t) :=
    (r.geo.causalOn r.causal).causal_of_le (fun _ hs => h.emit_i hs) le
      (fun _ k => ⟨hs.1.trans_le k.1, k.2.trans_lt ht.2⟩)
  exact (h.i_portal.causal_fwd c).mono (u.first_sub.trans h.chamber_AW)

variable [Lor.PushAPI] [Finale.API]

lemma reg_dawn : u.X.g.Regular 40 u.scene.dawn :=
  h.vacuum.toRegular.mono h.open_dawn inter_subset_right

lemma emission [EmissionAPI] :
    Emission u.scene.g u.scene.R u.scene.a u.scene.γ := by
  have j := h.isoI.of_le (show (2 : ℕ∞ω) ≤ 40 by decide)
  have r := h.reg_dawn.of_le (show (2 : ℕ∞ω) ≤ 40 by decide)
  have k := EmissionAPI.map h.raw_emission (j.toLocalIso.regular r reg_flat) r j
  exact k.mono (fun _ _ ht => h.shape.emit_R _ ht)

lemma reaches [Graph.BarrierAPI] [AddressAPI] (ht : t ∈ u.scene.I d)
    (hx : x ∈ u.scene.CH) :
    u.X.h.Chron (u.scene.A ∩ u.scene.W) (u.scene.emit d t) x := by
  obtain ⟨v, _, k⟩ := h.send (h.eq_edge.le hx)
  obtain ⟨s, l, j⟩ := ((h.live.tip d).eventually (eventually_ge_atTop v) |>.and
    (Ioo_mem_nhdsLT ht.2)).exists
  have hs : s ∈ u.scene.I d := ⟨ht.1.trans j.1, j.2⟩
  exact h.push_AW.right (h.emit_causal ht hs j.1.le) (k _ (h.emit_i hs) l)

end

end Input

/-!
## Transport and bounds for Kretschmann curvature

The chamber can carry unbounded curvature. For everything else in
the early stage we need one bound (uniform across the family outside
of the new pulse). Quiet past goes up to past Scri, so we use a
conformal-coordinate bound there.
-/

open scoped Matrix.Norms.Elementwise
sb_fix_matrix

private lemma jet_norm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : V 4 → F} {x} (h : ContDiffAt ℝ 2 g x) :
    ContinuousAt (fun y => ‖fderiv ℝ g y‖) x ∧
    ContinuousAt (fun y => ‖fderiv ℝ (fderiv ℝ g) y‖) x :=
  let d : ContDiffAt ℝ 1 (fderiv ℝ g) x := h.fderiv_right (by decide)
  ⟨d.continuousAt.norm, (d.fderiv_right (m := 0) (by decide)).continuousAt.norm⟩

lemma compact_conformal_bound [KBoundAPI]
    {g : V 4 → Mat 4 4} {Ω : V 4 → ℝ} {K : Set (V 4)}
    (hk : IsCompact K) (hg : ∀ x ∈ K, Coord.IsMetricAt 2 g x)
    (ho : ∀ x ∈ K, ContDiffAt ℝ 2 Ω x) :
    ∃ C, ∀ x ∈ K, 0 < Ω x →
      |Coord.K (fun y => ((Ω y) ^ 2)⁻¹ • g y) x| ≤ C := by
  let f x := max (max (max ‖g x‖ ‖(g x)⁻¹‖)
    (max (Ω x * ‖fderiv ℝ g x‖) ((Ω x) ^ 2 * ‖fderiv ℝ (fderiv ℝ g) x‖)))
    (max ‖fderiv ℝ Ω x‖ (Ω x * ‖fderiv ℝ (fderiv ℝ Ω) x‖))
  have cf : ContinuousOn f K := by
    intro x hx
    have g1 := (hg x hx).contDiffAt
    have g2 := (g1.matrix_inv (hg x hx).det_ne).continuousAt
    obtain ⟨a, b⟩ := jet_norm g1
    obtain ⟨d, e⟩ := jet_norm (ho x hx)
    have o := (ho x hx).continuousAt
    apply ContinuousAt.continuousWithinAt
    exact ((g1.continuousAt.norm.max g2.norm).max
      ((o.mul a).max ((o.pow 2).mul b))).max (d.max (o.mul e))
  obtain ⟨M, m⟩ := (hk.image_of_continuousOn cf).bddAbove
  obtain ⟨C, w⟩ := K_bound M
  refine ⟨C, fun x hx p => ?_⟩
  have h : f x ≤ M := m (mem_image_of_mem _ hx)
  simp only [f, max_le_iff] at h
  exact w (hg x hx) (ho x hx) p h.1.1.1 h.1.1.2 h.1.2.1 h.1.2.2 h.2.1 h.2.2

private lemma iso_val [KAPI] {g : Lor (flat 4)} {M : Mfd 4} {h : Lor M}
    {U K W} {f : V 4 → M} (j : g.IsoEmb h 40 U W f)
    (r : h.Regular 2 K) {x} (hx : x ∈ U) (k : f x ∈ K) :
    h.kretsch (f x) = g.kretsch x := by
  let V := interior (f ⁻¹' K)
  have j' := j.mono (show IsOpen (U ∩ V) from j.isOpen.inter isOpen_interior)
    inter_subset_left
    (show MapsTo f (U ∩ V) K from fun _ hy => (interior_subset (s := f ⁻¹' K)) hy.2)
  exact (j'.of_le (by decide)).toLocalIso.kretsch_iso r
    ⟨hx, mem_interior_iff_mem_nhds.mpr ((j.cdAt_one hx).continuousAt (r.isOpen.mem_nhds k))⟩

private lemma cont_val [KAPI] {g : V 4 → Mat 4 4} {p}
    (h : ContDiffAt ℝ 2 g p) (s : ∀ᶠ q in 𝓝 p, Sliced (g q)) :
    ContinuousAt (Lor.ofSlice g).kretsch p := by
  obtain ⟨_, k, o, m⟩ := mem_nhds_iff.mp ((h.eventually (by decide)).and s)
  exact (Lor.regular_ofSlice (fun _ h => (k h).2) o
    (fun _ h => (k h).1.contDiffWithinAt)).kretsch_continuousAt m

namespace Input
variable {u : Setup a beacon b} {f : News} {m : V 4 → Mat 4 4}
variable (h : u.Input f m) {x y : u.X.N} {p q : V 4}
include h

section

lemma bound_past [KBoundAPI] :
    ∃ B, ∀ p ∈ a.b.past.K ∩ NP.inside, |a.pastG.kretsch p| ≤ B := by
  have g : ∀ p ∈ a.b.past.K, Coord.IsMetricAt 2 a.f.g p := by
    intro p hp
    have m := h.hearth.past.margin p hp
    obtain ⟨r, s, _⟩ := m.self_of_nhds
    exact ⟨r.of_le (by decide), m.mono (fun _ h => h.2.1.isSymm), s.det_ne⟩
  have o : ∀ p ∈ a.b.past.K, ContDiffAt ℝ 2 a.oldΩ p := fun _ hp =>
    (((h.hearth.past.margin _ hp).self_of_nhds.2.2.1).of_le (by decide)).div_const _
  obtain ⟨B, w⟩ := compact_conformal_bound h.hearth.shape.past.compact g o
  refine ⟨B, fun p hp => ?_⟩
  have s := ((h.hearth.past.margin _ hp.1).self_of_nhds.2.2.2.2 hp.2).1
  rw [Lor.kretsch, Mfd.riemann_flat]
  change |Coord.K (fun y => (a.oldΩ y)⁻¹ ^ 2 • a.f.g y) p| ≤ B
  simp only [inv_pow]
  exact w p hp.1 (div_pos s h.hearth.mass)

lemma reg_phys : u.X.g.Regular 2 u.physical := h.vacuum.toRegular.of_le (by decide)

variable [KAPI]

lemma cont_k (hx : x ∈ u.physical) : ContinuousAt u.X.g.kretsch x :=
  h.reg_phys.kretsch_continuousAt hx

lemma bound_k {K} (hk : IsCompact K) (hs : K ⊆ u.physical) :
    ∃ B, ∀ x ∈ K, |u.X.g.kretsch x| ≤ B := by
  obtain ⟨B, w⟩ := (hk.image_of_continuousOn
    (show ContinuousOn (fun x => |u.X.g.kretsch x|) K from
      fun _ k => (h.cont_k (hs k)).abs.continuousWithinAt)).bddAbove
  exact ⟨B, fun _ k => w (mem_image_of_mem _ k)⟩

lemma past_k (hp : p ∈ a.b.past.K) (i : p ∈ NP.inside) :
    u.X.g.kretsch (u.seat.past p) = a.pastG.kretsch p :=
  iso_val h.seat.iso_past h.reg_phys ⟨h.src_past hp, i⟩ ((h.past_sides hp).1.mpr i)

lemma future_k (hp : p ∈ a.b.late.K) :
    u.X.g.kretsch (u.seat.future p) = a.futureG.kretsch p :=
  iso_val h.seat.iso_future h.reg_phys (h.src_future hp) (h.positive_stairs ⟨_, hp, rfl⟩)

lemma panel_k (hp : p ∈ a.room) :
    u.X.g.kretsch (u.seat.panel p) = a.fire.kretsch p :=
  iso_val h.seat.iso_panel h.reg_phys (h.src_room hp) (h.positive_chamber ⟨_, hp, rfl⟩)

lemma i_k (hp : p ∈ iCoords) :
    u.X.g.kretsch (u.seat.panel p) = (Lor.ofSlice a.c.gi).kretsch p := by
  obtain ⟨_, s, j⟩ := h.i_margin
  exact iso_val j h.reg_phys (s hp) (h.first_dawn ⟨_, hp, rfl⟩).2

omit [KAPI] in
lemma phys_dense (hp : p ∈ a.trim.phys) : p ∈ closure (interior a.trim.phys) := by
  have k := (h.trim.continuousOn_gap p hp.1).eventually (gt_mem_nhds hp.2)
  rw [eventually_nhdsWithin_iff] at k
  obtain ⟨U, s, o, m⟩ := mem_nhds_iff.mp k
  let f (t : ℝ) := tx (p 0 - t) ((1 + t) • sp p)
  have cf : Continuous f := (continuous_const.sub continuous_id).tx
    ((continuous_const.add continuous_id).smul continuous_const)
  have e : f 0 = p := by dsimp only [f]; rw [sub_zero, add_zero, one_smul, tx_sp]
  have t : Tendsto f (𝓝[>] 0) (𝓝 p) := e ▸ cf.continuousWithinAt
  have r : Continuous (fun q : V 4 => rad (sp q)) := continuous_rad.comp continuous_sp
  apply mem_closure_of_tendsto t
  filter_upwards [self_mem_nhdsWithin, t (o.mem_nhds m),
    t (r.continuousAt (gt_mem_nhds (h.trim.phys_lt_stop hp)))] with x hx v b
  have z : 0 < x := hx
  have j : f x 0 < 0 := sub_neg.mpr (hp.1.1.trans_lt z)
  have l : rim < rad (sp (f x)) := by
    dsimp only [f]; rw [sp_tx, rad_smul, abs_of_pos (add_pos one_pos z)]
    have a := hp.1.2.1
    exact a.trans_lt (lt_mul_of_one_lt_left (rim_pos.trans_le a) (lt_add_of_pos_right _ z))
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [o.mem_nhds v, (continuous_apply (0 : Fin 4)).continuousAt (gt_mem_nhds j),
    r.continuousAt (Icc_mem_nhds l b)] with _ v j r
  exact ⟨⟨le_of_lt j, r⟩, s v ⟨le_of_lt j, r⟩⟩

/-- In E the placed metric agrees on a margin with the *repaired*
metric, and agrees on the interior with the original one. Carry the
Kretschmann comparison with the original metric up to seams by density. -/
lemma e_k [Lor.PathTheory] (hp : p ∈ a.trim.phys) :
    u.X.g.kretsch (u.rear p) = (Lor.ofSlice a.c.ge).kretsch p := by
  obtain ⟨_, _, cert⟩ := h.cert
  obtain ⟨r, s⟩ := cert.reg_ge p hp.1.1
  have incl := interior_subset.trans a.trim.phys_subset
  have j : (Lor.ofSlice a.c.ge).IsoEmb u.X.g 40 (interior a.trim.phys) u.scene.dawn u.rear :=
    h.isoE.congr_cone
      (fun _ hx => congrArg Cone.ofSlice (cert.agrees (incl hx).1 (incl hx).2).symm)
      (fun _ _ => rfl)
  have t := (h.cont_k (h.rear_dawn hp).2).comp
    (u.rearChart.continuousAt (h.src_e (a.trim.phys_subset hp)))
  exact tendsto_nhds_unique_of_frequently_eq t (cont_val (r.of_le (by decide)) s)
    ((mem_closure_iff_frequently.mp (h.phys_dense hp)).mono
      (fun _ hx => iso_val j h.reg_phys hx (h.rear_dawn (interior_subset hx)).2))

variable [KBoundAPI]

lemma Kmax_holds : a.BoundedBy a.Kmax := by
  obtain ⟨B, p⟩ := h.bound_past
  obtain ⟨C, w⟩ := h.bound_k (h.compact_rounding.union h.compact_stairs)
    (union_subset (u.rounding_sub.trans h.positive_chamber) h.positive_stairs)
  apply Classical.epsilon_spec (p := a.BoundedBy)
  refine ⟨max B C, fun _ k => le_max_of_le_left (p _ k), fun q k => ?_, fun q k => ?_⟩
  · rw [← h.panel_k (bump_core _ k)]
    exact le_max_of_le_right (w _ (.inl ⟨_, k, rfl⟩))
  · rw [← h.future_k k]
    exact le_max_of_le_right (w _ (.inr ⟨_, k, rfl⟩))

lemma bound_high {B} (old : a.Kmax ≤ B) (new : b.Kmax ≤ B)
    (hx : x ∈ u.scene.E0 ∩ u.scene.W) :
    x ∈ u.first ∪ u.second ∨ |u.X.g.kretsch x| ≤ B := by
  rcases hx.1.1.1 with ((q | c) | f) | s
  · obtain ⟨p, hp, rfl⟩ := q
    have i := (h.past_sides hp).1.mp hx.2
    right
    rw [h.past_k hp i]
    exact (h.Kmax_holds.1 p ⟨hp, i⟩).trans old
  · rcases u.chamber_eq.le c with c | ⟨p, hp, rfl⟩
    · exact .inl c
    · right
      rw [h.panel_k (bump_core _ hp)]
      exact (h.Kmax_holds.2.1 p hp).trans old
  · obtain ⟨p, hp, rfl⟩ := f
    right
    rw [h.future_k hp]
    exact (h.Kmax_holds.2.2 p hp).trans old
  · exact .inr ((h.foot.curvature s hx.2).trans new)

lemma bound {K : Set u.X.N} (hk : IsCompact K) (hs : K ⊆ u.scene.E0) :
    ∃ B, ∀ x ∈ K ∩ u.physical, |u.X.g.kretsch x| ≤ B := by
  obtain ⟨B, w⟩ := h.bound_k (hk.inter_right h.closed_chamber)
    (inter_subset_right.trans h.positive_chamber)
  refine ⟨max B (max a.Kmax b.Kmax), fun x hx => ?_⟩
  rcases h.bound_high (le_max_left _ _) (le_max_right _ _) ⟨hs hx.1, hx.2⟩ with c | k
  · exact le_max_of_le_left (w _ ⟨hx.1, union_subset u.first_sub u.second_sub c⟩)
  exact le_max_of_le_right k

end

/-!
## Timelike signal paths for the early measurement

Exit a tile at its allowed exit face using timelike flags.
No path need be perturbed. For the lower bound, use the chamber flash
path.
-/

lemma no_target (hx : x ∈ u.scene.D \ u.scene.R) : x ∉ u.chamber :=
  fun c => hx.2 ⟨hx.1, h.positive_chamber c⟩

lemma goodD : u.X.h.GoodOn u.scene.D := h.tab.good.mono (subset_univ _)

lemma rear_pre (hp : p ∈ a.trim.ann) (k : u.rear p ∈ u.scene.D) : p ∈ a.trim.phys :=
  ⟨hp.1, (h.rear_E0 hp).mp
    ((u.scene.D_early (h.chamber_scene (u.second_sub ⟨_, hp, rfl⟩)).1.1).mp k)⟩

variable [Lor.PathTheory]

lemma liftE (hp : p ∈ a.trim.phys) (hx : x ∈ u.scene.D \ u.scene.R)
    (c : u.X.h.Chron u.scene.D (u.rear p) x) :
    ∃ q, (Lor.ofSlice a.c.ge).Causal a.trim.phys p q ∧ q 0 = 0 ∧
      u.X.h.Chron u.scene.D (u.rear q) x := by
  obtain ⟨_, ⟨q, hq, rfl⟩, d, g, o⟩ := c.exit_probe h.goodD h.closed_second
    ⟨_, a.trim.phys_subset hp, rfl⟩ (fun s => h.no_target hx (u.second_sub s))
  have v := h.rear_pre hq g.left_mem
  refine ⟨_, ((h.e_portal.mono a.trim.phys_subset).causal_iff hp v).mp (d.mono ?_), ?_, g⟩
  · rintro _ ⟨k, ⟨z, hz, rfl⟩⟩
    exact ⟨_, h.rear_pre hz k, rfl⟩
  · by_contra n
    have k := h.second_flags (p := switch q) (by rwa [switch_switch])
    unfold time at k
    rw [switch_switch] at k
    exact o (k.forward.mono fun _ hy => hy.mpr (not_or.mpr ⟨n, v.2.ne⟩))

lemma liftI (hp : p ∈ iCoords) (hx : x ∈ u.scene.D \ u.scene.R)
    (c : u.X.h.Chron u.scene.D (u.seat.panel p) x) :
    ∃ q ∈ a.trim.phys, q 0 ≤ -(p 0) ∧
      (Lor.ofSlice a.c.gi).Causal iCoords p (switch q) ∧
      u.X.h.Chron u.scene.D (u.rear q) x := by
  obtain ⟨_, ⟨q, hq, rfl⟩, d, g, o⟩ := c.exit_probe h.goodD h.closed_first
    ⟨_, hp, rfl⟩ (fun s => h.no_target hx (u.first_sub s))
  have e : radius q = 0 := by
    by_contra n
    exact o ((h.first_flags hq).forward.mono fun _ hy => hy.mpr n)
  obtain ⟨k, z, w⟩ := h.rim_cross hq (radClock_eq_zero.mp e)
  have t := (h.i_portal.causal_iff hp hq).mp (d.mono inter_subset_right)
  exact ⟨_, k, z.trans_le (neg_le_neg (t.temporal_le h.i_temp)),
    by rwa [switch_switch], by rw [w]; exact g⟩

lemma lower [Graph.BarrierAPI] [Lor.PushAPI] [Finale.API] {r}
    (c : (Lor.ofSlice a.c.ge).Causal a.trim.phys p q) (z : q 0 = 0)
    (g : u.X.h.Chron u.scene.D (u.rear q) x)
    (hr : r ∈ iCoords) (lo : a.c.T ≤ r 0) (hi : r 0 ≤ -(p 0) - 2 * a.c.T) :
    u.X.h.Chron u.scene.D (u.seat.panel r) x := by
  have w := h.catchThrough (c.mono a.trim.phys_subset) hr (by rwa [z, sub_zero]) hi
  exact (h.shape.pastD.chron h.geometry.goodOn
    (w.mono (h.chamber_AW.trans inter_subset_left)) g.left_mem).trans g

lemma record [Graph.BarrierAPI] [Lor.PushAPI] [Finale.API] [KAPI] [KBoundAPI]
    {K} (old : a.Kmax ≤ K) (new : b.Kmax ≤ K) :
    Law.EarlyRecord u.scene a.c u.seat.panel a.c.T 1 K where
  liftE := h.liftE
  liftArrowI := h.liftI
  pushI c := (h.i_portal.causal_fwd c).mono
    (fun _ k => (u.scene.dawnR (h.first_dawn k)).1)
  pushE c := ((h.e_portal.mono a.trim.phys_subset).causal_fwd c).mono (by
    rintro _ ⟨p, hp, rfl⟩; exact (u.scene.dawnR (h.rear_dawn hp)).1)
  lower c z _ := h.lower c z
  rangeI _ hp := u.scene.dawnR (h.first_dawn ⟨_, hp, rfl⟩)
  kretschI _ hp := by rw [Lor.scale_one]; exact h.i_k hp
  kretschE _ hp := by rw [Lor.scale_one]; exact h.e_k hp
  bounded hx ni ne := (h.bound_high old new hx).resolve_left (by
    rintro (c | ⟨p, hp, rfl⟩)
    · exact ni c
    · exact ne ⟨_, h.rear_pre hp (u.scene.E0D hx.1), rfl⟩)

end Input

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Setup
