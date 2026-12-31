module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Crease.Through
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Crease.Tests
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Middle.DeckAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GlueLayout
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.BoxPath
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Geometry

/-!
# From through-tests to exterior tests

We join paths across closed slabs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section
noncomputable section

open Glue Filter Set Topology

namespace Glue.TileChain.Ok

variable {M : Mfd 4} {g : Lor M} {ι : Type} [LinearOrder ι] [Finite ι]
  {c : TileChain M ι} (h : c.Ok g) {i j : ι} {x y : M}
include h

lemma within_tile (a : g.Causal c.W x y)
    (hx : x ∈ (c.tile i).W) (hy : y ∈ (c.tile i).W) :
    g.Causal (c.tile i).W x y := by
  apply a.restrict
  intro z b d
  obtain ⟨j, hz⟩ := b.right_mem
  rcases lt_trichotomy j i with lt | rfl | gt
  · exact (h.order b hx hz lt) ▸ hx
  · exact hz
  · exact (h.order d hz hy gt) ▸ hy

lemma pass_exit (a : g.Causal c.W x y) (hx : x ∈ (c.tile i).W)
    (hy : y ∈ (c.tile j).W) (lt : i < j) :
    ∃ z ∈ (c.tile i).exit, g.Causal (c.tile i).W x z ∧ g.Causal c.W z y := by
  obtain ⟨z, he, b, d⟩ := (h.crossing i).split a
    ((h.nonpos a.left_mem).mpr ⟨_, le_rfl, hx⟩)
    ((h.nonneg a.right_mem).mpr ⟨_, lt, hy⟩)
  obtain ⟨k, (hk : k ≤ i), hz⟩ := (h.nonpos b.right_mem).mp he.le
  have e : z ∈ (c.tile i).W :=
    hk.eq_or_lt.elim (fun eq => eq ▸ hz) fun le => (h.order b hx hz le) ▸ hx
  exact ⟨_, (h.exit_iff e).mp he, h.within_tile b hx e, d⟩

end Glue.TileChain.Ok

lemma Glue.Tile.Ok.continue_to_exit {M : Mfd 4} [Lor.LimitAPI] [Lor.PathTheory] {g : Lor M}
    {T : Tile M} (h : T.Ok g) (hg : g.GoodOn univ) (hc : IsClosed T.W)
    (hs : T.StrongSweep g) (all : T.P = T.W) {x} (hx : x ∈ T.W) :
    ∃ y ∈ T.exit, g.Causal T.W x y := by
  obtain ⟨y, hy, a, last⟩ := (hg.mono (subset_univ _)).exists_latest hc.isLocallyClosed hx
    (fun _ hp => (hs.noRay _ hp).elim) hc hx
  refine ⟨_, ?_, a⟩
  by_contra hn
  have step := h.next y ⟨all.symm ▸ hy, hn⟩
  rw [← Lor.reverse_before] at step
  obtain ⟨_, ne, b⟩ := ((Lor.PathTheory.good_reverse hg).before_frequently_ne.and_eventually
    (Lor.before_causal step)).exists
  exact ne (last _ b.left_mem b.of_reverse)

lemma Glue.Tab.Patch.causal_of [Lor.PathCalc] {X Y : Tab} {k K e}
    (p : X.Patch Y k K e) {x y} (hx : x ∈ K) (hy : y ∈ K)
    (a : Y.h.Causal (e '' K) (e x) (e y)) :
    X.h.Causal K x y := by
  rw [← e.left_inv (p.source hx), ← e.left_inv (p.source hy)]
  refine p.toCopy.symm.iso.map_causal' ?_ ?_ a
  · rintro _ ⟨z, hz, rfl⟩; exact e.map_source (p.source hz)
  · rintro _ ⟨z, hz, rfl⟩; rwa [e.left_inv (p.source hz)]

namespace Glue.Canopy.Ok
open SmoothBranching.Extensions
variable [Far.FrameAPI] {c : Canopy} {k} (h : c.Ok k)
include h

set_option backward.isDefEq.respectTransparency.types false in
lemma far_le {p q : V 4} (a : c.farTab.h.Causal c.far.W p q) :
    Far.t p ≤ Far.t q := by
  apply a.test_le
  intro x hx
  refine ⟨(cdAt_iff_contDiffAt (flat 4) line).mpr (Far.contDiffAt_t hx.1), ?_⟩
  intro v hv
  change 0 ≤ (Matrix.mulVec (jac (flat 4) line Far.t x) v) 0
  rw [jac_mulVec]
  change 0 ≤ fderiv ℝ Far.t x v
  rw [Far.fderiv_t]
  exact (h.ready.dn h.len_pos x hx).self_of_nhds.mono_dt v hv

lemma axial' [Lor.PathCalc] {z : V 3} (hz : z ≠ 0) (hl : Middle.L z ≤ c.last)
    {s t} (hs : s ∈ Icc 0 t) (htg : t ≤ c.G) :
    c.farTab.h.Causal c.far.W (tx t z) (tx s z) := by
  let q (t : ℝ) := tx (-t) z
  have m : MapsTo q (Icc (-t) (-s)) c.far.W := fun _ ht =>
    ⟨by simpa [q], ⟨hs.1.trans (le_neg_of_le_neg ht.2),
      (neg_le.mp ht.1).trans htg⟩, by simpa [q, Middle.t_eq_L]⟩
  have d t : HasDerivAt q (-Pi.single 0 1) t := by
    have e : (-Pi.single 0 1 : V 4) = tx (-1) 0 := by
      ext i
      cases i using Fin.cases <;> simp
    exact e.symm ▸ (hasDerivAt_id' t).neg.tx (hasDerivAt_const _ z)
  suffices c.farTab.h.Causal c.far.W (q (-t)) (q (-s)) by simpa [q]
  refine .of_deriv (neg_le_neg hs.2) (fun _ _ => (d _).differentiableAt) m ?_
  intro t ht
  rw [(d t).deriv]
  exact (h.ready.dn h.len_pos _ (m ht)).self_of_nhds.causal_neg_Y

lemma axial [Lor.PathCalc] {z : V 3} (hz : z ≠ 0) (hl : Middle.L z ≤ c.last)
    {s} (hs : s ∈ Icc 0 c.G) :
    c.farTab.h.Causal c.far.W (tx c.G z) (tx s z) :=
  h.axial' hz hl hs le_rfl

end Glue.Canopy.Ok

namespace Crease
open Attach Middle World World.Panel Lor

def tune (B : Middle.Base) (c : Canopy) : Canopy :=
  { c with last := B.last, side := B.A ∘ sp, Z := B.Z }

/-- Geometry for reading paths through consecutive tiles, particularly
from the E region to the far tile. -/
structure Survey where
  B : Middle.Base
  L : Layout
  k : ℕ
  gi : Metric
  ge : Metric
  c : Canopy
  d : Data
  ok : L.Ok k gi ge Trim.full (tune B c) d
  geom : Geometry (L.world (tune B c) Trim.full)

namespace Survey
variable (v : Survey)

abbrev C := tune v.B v.c
abbrev w := v.L.world v.C Trim.full
abbrev r := v.L.roof
abbrev chain := (v.L.outline v.C).chain Trim.full

lemma push [PathTheory] : v.w.h.PushUp v.w.W :=
  v.geom.past_W.pushUp (subset_univ _) v.ok.completed.ok.good
    (v.ok.completed.ok.push.pushUp isOpen_univ)

lemma good : v.w.Good := v.ok.ready.toGood

lemma ebox : IsBox v.w.E eCoords v.w.ec := v.geom.ann ▸ v.good.ebox

lemma matchE : BoxMatch v.w.g v.w.ec eCoords v.ge := v.geom.ann ▸ v.ok.base.match_e

lemma chain_ok [PathTheory] [LowerAPI] : v.chain.Ok v.w.h :=
  v.ok.flat.outline.chain_ok

variable {x z : V 3} {p q : V 4}

lemma high_of_radius (hr : 0.135 ≤ rad x) :
    1 / 20 ≤ radClock x := by
  rw [le_radClock_iff (by norm_num)]
  refine le_trans ?_ hr
  unfold radiusAt rim
  have h := Real.add_one_le_exp (-(1/20/100))
  rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)] at h
  linarith only [h]

lemma foot_mem (hx : tx 0 x ∈ eCoords) :
    invert x ∈ v.C.start :=
  v.ok.start.symm ▸ invert_mem_labels (Trim.full_ann.symm ▸ hx)

lemma foot (hx : tx 0 x ∈ eCoords) (hr : 1 / 20 ≤ radClock x) :
    v.w.ec.symm (tx 0 x) = v.r.mid (tx 0 (invert x)) := by
  have ha := radClock_annulus (tx_mem_eCoords.mp hx).2
  have hz := radClock_invert (Ioo_subset_Icc_self ha)
  have hd : invert x ∈ baseDisk := le_trans hz.le (by linarith only [hr])
  refine (v.ok.base.ec_symm (Trim.full_ann.symm ▸ hx)).trans ?_
  refine Eq.trans ?_ (v.ok.match_eq (v.foot_mem hx)).symm
  rw [v.ok.base.mark_disk hd, mark_top (by linarith only [hz, ha.2])
    (by linarith only [hz, hr]), invert_invert (Ioo_subset_Icc_self ha)]

lemma mid_mem : MapsTo v.r.mid v.C.mid.W v.w.W := fun p hp =>
  ⟨Glue.Stage.inner, p, hp, rfl⟩

lemma far_mem : MapsTo v.r.far v.C.far.W v.w.W := fun p hp =>
  ⟨Glue.Stage.outer, p, hp, rfl⟩

lemma bridge (hp : tx 1 z ∈ v.C.mid.exit) :
    v.C.bridge (tx 1 z) = tx v.C.G (v.B.Z z) :=
  (v.ok.canopy.joins z hp.2).gate.self_of_nhds

variable [PathTheory]

lemma sing_mid (a : (ofSlice v.c.m).Chron v.B.hold p q) :
    v.w.h.Chron v.w.W (v.r.mid p) (v.r.mid q) :=
  v.ok.placed.mid.iso.map_chron' v.ok.placed.mid.source v.mid_mem a

lemma sing_E (a : (ofSlice v.ge).Chron eCoords p q) :
    v.w.h.Chron v.w.W (v.w.ec.symm p) (v.w.ec.symm q) := by
  rw [← v.good.same.chron]
  exact (v.matchE.chron_symm v.ebox a).mono fun _ hx => ⟨.slab, hx⟩

lemma sing_foot (a : (ofSlice v.ge).Chron eCoords p (tx 0 x))
    (hr : 1 / 20 ≤ radClock x) :
    v.w.h.Chron v.w.W (v.w.ec.symm p) (v.r.mid (tx 0 (invert x))) :=
  v.foot a.right_mem hr ▸ v.sing_E a

variable [LowerAPI]

/-- Pass through the floor (reported in E coordinates; see `foot`
for switching to middle coordinates). -/
lemma pass_floor {y z} {i : Glue.Stage} (lt : .slab < i)
    (hy : y ∈ v.w.E) (hz : z ∈ (v.chain.tile i).W) (a : v.w.h.Causal v.w.W y z) :
    ∃ x, (ofSlice v.ge).Causal eCoords (v.w.ec y) (tx 0 x) ∧
      v.w.h.Causal v.w.W y (v.w.ec.symm (tx 0 x)) ∧
      v.w.h.Causal v.w.W (v.w.ec.symm (tx 0 x)) z := by
  obtain ⟨u, hu, b, d⟩ := v.chain_ok.pass_exit (i := .slab) a hy hz lt
  have ue : u ∈ v.w.E := b.right_mem
  have ht : v.w.ec u 0 = 0 :=
    (v.good.fold_e ue).mp ((v.chain_ok.exit_iff (i := .slab) ue).mpr hu)
  refine ⟨sp (v.w.ec u), ?_⟩
  rw [← ht, tx_sp, v.ebox.left_inv ue]
  exact ⟨v.matchE.causal v.ebox (v.good.same.causal_rel.symm ▸ b), b.mono v.good.e_W, d⟩

lemma pass_gate (hp : p ∈ v.C.mid.W) (hq : q ∈ v.C.far.W)
    (a : v.w.h.Causal v.w.W (v.r.mid p) (v.r.far q)) :
    ∃ z, (ofSlice v.c.m).Causal v.B.hold p (tx 1 z) ∧
      v.C.farTab.h.Causal v.C.far.W (tx v.C.G (v.B.Z z)) q ∧
      v.w.h.Causal v.w.W (v.r.mid (tx 1 z)) (v.r.far q) := by
  obtain ⟨_, ⟨u, hu, rfl⟩, b, d⟩ := v.chain_ok.pass_exit (i := .inner) (j := .outer)
    a ⟨_, hp, rfl⟩ ⟨_, hq, rfl⟩ (by decide)
  change u ∈ v.C.mid.exit at hu
  obtain ⟨z, rfl⟩ : ∃ z, u = tx 1 z := ⟨_, by rw [← hu.1, tx_sp]⟩
  refine ⟨z, v.ok.placed.mid.causal_of hp (v.C.mid_exit hu) b, ?_, d⟩
  rw [← v.bridge hu]
  change v.w.h.Causal _ (v.r.mid _) _ at d
  rw [v.ok.placed.match_eq hu] at d
  have gate := v.ok.canopy.far_entry (v.ok.canopy.maps hu)
  exact v.ok.placed.far.causal_of gate hq
    (v.chain_ok.within_tile (i := .outer) d ⟨_, gate, rfl⟩ ⟨_, hq, rfl⟩)

end Survey

structure Vista extends Survey where
  s : ℝ
  m : ℝ
  D : ℝ
  y : V 3
  shaft : Shaft
  probe : Probe ge c.m B shaft s m D y
  release : Signal.Release gi (Ici 0) D
  delay : 0 < D

namespace Vista

variable (v : Vista) {x z : V 3} {p q : V 4}

lemma high (hs : p 0 = v.s)
    (a : (ofSlice v.ge).Causal eCoords p (tx 0 x)) :
    1 / 20 ≤ radClock x :=
  Survey.high_of_radius (v.probe.early hs a).le

variable [PathTheory]

/-- The first part of an arrival in Far: went through E and hit
a through-foot. -/
lemma passage [LowerAPI] (hp : p ∈ v.C.far.W) (hr : v.r.far p ∈ reach v.w v.s) :
    ∃ q x, q 0 = v.s ∧
      (ofSlice v.ge).Causal eCoords q (tx 0 x) ∧
      v.w.h.Causal v.w.W (v.r.mid (tx 0 (invert x))) (v.r.far p) := by
  obtain ⟨y, hy, hs, a⟩ := hr
  obtain ⟨x, ca, -, d⟩ := v.pass_floor (i := .outer) (by decide) hy ⟨p, hp, rfl⟩ a
  rw [v.foot ca.right_mem (v.high hs ca)] at d
  exact ⟨_, x, hs, ca, d⟩

variable [Far.FrameAPI]

lemma gaze [LowerAPI] (hp : p ∈ v.C.far.W) (hr : v.r.far p ∈ reach v.w v.s) :
    v.m < Far.t p ∧
    ∃ z, Reached v.ge v.c.m v.B v.s z ∧
      v.w.h.Causal v.w.W (v.r.mid (tx 1 z)) (v.r.far p) := by
  obtain ⟨q, x, hs, ae, a⟩ := v.passage hp hr
  have hx := v.C.start_maps (v.foot_mem ae.right_mem)
  obtain ⟨z, b, far, d⟩ := v.pass_gate hx hp a
  have reached : Reached v.ge v.c.m v.B v.s z := ⟨_, _, hs, ae, b⟩
  have le := v.ok.canopy.far_le far
  rw [Middle.t_eq_L, sp_tx] at le
  exact ⟨(v.probe.exclude reached).trans_le le, z, reached, d⟩

open Far Far.SkyChart in
lemma early [LowerAPI] (θ) : ∃ u < (v.L.sky v.C).top,
    (v.L.sky v.C).e (u, θ) ∉ reach v.w v.s := by
  let p := (1 - Real.exp (-v.m), θ)
  have hp : p.1 < (v.L.sky v.C).top := strictMono_optical v.probe.low
  refine ⟨_, hp, fun hr => ?_⟩
  have h : skyCart v.C.h p ∈ v.C.far.W :=
    face_subset_core v.ok.canopy.G_pos (skyCart_mem hp)
  refine (v.gaze h hr).1.ne' ?_
  rw [skyCart, t_cart]
  exact logTime_optical _

def Lit (u : v.w.N) : Prop :=
  v.w.h.Chron v.w.W (v.w.ec.symm (tx v.s v.y)) u

omit [Far.FrameAPI] in
lemma light (a : (ofSlice v.ge).Chron eCoords (tx v.s v.y) (tx 0 x))
    (b : tx 0 (invert x) = p ∨ (ofSlice v.c.m).Chron v.B.hold (tx 0 (invert x)) p) :
    v.Lit (v.r.mid p) := by
  have base := v.matchE.chron_symm v.ebox a
  rw [v.good.same.chron] at base
  have ca := base.causal (v.good.good.mono (subset_univ _))
  rw [← v.good.same.causal_rel] at ca
  have high := v.matchE.causal v.ebox ca
  rw [v.ebox.right_inv a.left_mem, v.ebox.right_inv a.right_mem] at high
  have sing := v.sing_foot a (v.high rfl high)
  rcases b with rfl | b
  · exact sing
  · exact sing.trans (v.sing_mid b)

omit [Far.FrameAPI] in
lemma lit_mid (hp : p ∈ v.C.mid.W) (hn : p ∉ v.C.mid.D) :
    v.Lit (v.r.mid p) := by
  obtain ⟨x, a, b⟩ := v.probe.side hp
    (hp.2.eq_or_lt.resolve_right fun h => hn ⟨hp.1, h⟩)
  exact v.light a b

lemma lit_far (hp : p ∈ v.C.far.W) (hn : p ∉ v.C.far.D) :
    v.Lit (v.r.far p) := by
  obtain ⟨s, z, rfl⟩ : ∃ s z, p = tx s z := ⟨_, _, (tx_sp p).symm⟩
  have hz : z ≠ 0 := sp_tx s z ▸ hp.1
  have hl : Middle.L z ≤ v.C.last := by simpa only [t_eq_L, sp_tx] using hp.2.2
  have he : tx v.C.G z ∈ v.C.far.entry :=
    ⟨by simpa, rfl, by simpa [t_eq_L]⟩
  obtain ⟨p, hb, br⟩ := v.ok.canopy.seam.symm.subset he
  have light : v.Lit (v.r.mid p) := by
    refine v.lit_mid (v.C.mid_exit hb) fun h => hn ⟨hp.1, hp.2.1, ?_⟩
    have hd := (v.ok.canopy.regions _ hb).mp h
    rw [br] at hd
    simpa only [t_eq_L, sp_tx] using hd.2.2
  rw [v.ok.placed.match_eq hb, br] at light
  exact v.push.left light (v.ok.placed.far.iso.map_causal' v.ok.placed.far.source
    v.far_mem (v.ok.canopy.axial hz hl hp.2.1))

lemma side {u} (hu : u ∈ v.w.Upper) (hn : u ∉ v.w.D) : v.Lit u := by
  rw [v.ok.upper_eq] at hu
  rcases hu with h | ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
  · exact (hn ⟨.bump, h⟩).elim
  · exact v.lit_mid hp (hn ∘ (v.ok.mid_D hp).mpr)
  · exact v.lit_far hp (hn ∘ (v.ok.far_D hp).mpr)

/-! ## Success by gaze -/

def Wins (u : v.w.N) : Prop :=
  (∃ y ∈ v.w.D \ v.w.P, y ∉ reach v.w v.s ∧ v.w.h.Chron v.w.W u y) ∨
    ∀ y ∈ v.w.D \ v.w.P, y ∈ reach v.w v.s → v.w.h.Chron v.w.W u y

omit [Far.FrameAPI] in
lemma win_before {u u'} (a : v.w.h.Causal v.w.W u u') (h : v.Wins u') : v.Wins u := by
  rcases h with ⟨y, hy, hn, b⟩ | h
  · exact .inl ⟨_, hy, hn, v.push.right a b⟩
  · exact .inr fun _ hy hr => v.push.right a (h _ hy hr)

variable [LowerAPI]

lemma win_all {u}
    (h : ∀ z, Reached v.ge v.c.m v.B v.s z →
      v.w.h.Chron v.w.W u (v.r.mid (tx 1 z))) :
    v.Wins u := by
  right; intro y hy hr
  obtain ⟨p, hp, rfl⟩ := v.ok.completed.face.symm.subset hy
  obtain ⟨z, hz, b⟩ :=
    (v.gaze (Far.face_subset_core v.ok.canopy.G_pos hp) hr).2
  exact v.push.left (h z hz) b

lemma front (hz : z ∈ v.C.start) (hr : -1 ≤ radClock z) :
    v.Wins (v.r.mark z) := by
  have tz : v.B.A z ≤ v.B.last := by
    change v.B.A (sp (tx 0 z)) ≤ _ at hz
    rwa [sp_tx] at hz
  rcases v.probe.front tz hr with ⟨x, hx, b⟩ | all
  swap
  · exact v.win_all fun _ hu => v.sing_mid (all _ hu)
  -- Low-label option
  have hxg : tx 1 x ∈ v.C.mid.exit := ⟨rfl, b.right_mem.2⟩
  have hg := v.ok.canopy.maps hxg
  rw [v.bridge hxg] at hg
  let u := v.B.Z x
  have hu : u ≠ 0 := by simpa using hg.1
  have low : Far.t (tx 0 u) < v.m := by rwa [t_eq_L, sp_tx]
  have face : tx 0 u ∈ Far.face v.C.last :=
    ⟨by simpa, rfl, low.trans v.probe.low⟩
  left
  refine ⟨v.r.far (tx 0 u), v.ok.completed.face.subset ⟨_, face, rfl⟩,
    fun h => low.not_gt (v.gaze (Far.face_subset_core v.ok.canopy.G_pos face) h).1,
    v.push.left (v.sing_mid b) ?_⟩
  rw [v.ok.placed.match_eq hxg, v.bridge hxg]
  exact v.ok.placed.far.iso.map_causal' v.ok.placed.far.source v.far_mem
    (v.ok.canopy.axial hu (hx.trans v.probe.low).le ⟨le_rfl, v.ok.canopy.G_pos.le⟩)

variable [Lor.LimitAPI]

lemma win_bump (hp : p ∈ bump) : v.Wins (v.L.base.b p) := by
  have h := v.ok.base
  obtain ⟨_, ⟨q, ⟨⟨ht, ht', -, hr⟩, roof⟩, rfl⟩, a⟩ :=
    h.tiles.b_ok.continue_to_exit v.good.good h.closed_b h.tiles.b_sweep rfl
      (x := v.L.base.b p) ⟨p, hp, rfl⟩
  have small := hr.trans (by norm_num : (1 / 2 : ℝ) ≤ 75)
  have clock := radClock_label roof small
  rw [radius_eq] at hr
  have hz : -1 ≤ radClock (label q) := by linarith only [clock, ht', hr]
  have hd : label q ∈ baseDisk :=
    clock.le.trans (by linarith only [ht, hr])
  have start : label q ∈ v.C.start := v.ok.start.symm ▸ h.trim.extent.labels_of_small hz
  have win := v.front start hz
  rw [v.ok.match_eq start, h.mark_disk hd, mark_label roof small] at win
  exact v.win_before (a.mono fun _ hx => ⟨.bump, hx⟩) win

lemma top (hx : tx 0 x ∈ eCoords) (hr : radClock x < 1) :
    v.Wins (v.w.ec.symm (tx 0 x)) := by
  have ha := (tx_mem_eCoords.mp hx).2
  rcases le_or_gt (1/20) (radClock x) with h | h
  · rw [v.foot hx h]
    exact v.front (v.foot_mem hx) (by
      rw [radClock_invert (Ioo_subset_Icc_self (radClock_annulus ha))]
      exact neg_le_neg hr.le)
  have hxe : tx 0 x ∈ Trim.full.ann := Trim.full_ann.symm ▸ hx
  change v.Wins (v.L.base.ec.symm (tx 0 x))
  rw [v.ok.base.ec_symm hxe, switch_tx, sub_zero]
  have e : Panel.time (tx (radClock x) x) = 0 := by simp
  exact v.win_bump ⟨radClock_nonneg.mpr ha.1, e.ge, (roof_le_time _).trans e.le,
    by rw [radius_tx]; exact h.le.trans (by norm_num)⟩

lemma low_point (hp : p ∈ eCoords) (ht : -v.D ≤ p 0) (hrad : rad (sp p) ≤ 0.135) :
    v.Wins (v.w.ec.symm p) := by
  rcases v.probe.inner hp ht hrad with ⟨_, hr, h⟩ | all
  · rcases h with rfl | a
    · exact v.top hp hr
    · exact v.win_before ((v.sing_E a).causal (v.good.good.mono (subset_univ _)))
        (v.top a.right_mem hr)
  apply v.win_all
  intro z hz
  obtain ⟨_, hr, a, b⟩ := all z hz
  rcases a with rfl | a
  · rw [v.foot hp hr.le]
    exact v.sing_mid b
  · exact (v.sing_foot a hr.le).trans (v.sing_mid b)

lemma rim_point (hx : rad x = rim) {s} (hs : s ∈ Icc (-v.D) 0) :
    v.Wins (v.w.ec.symm (tx s x)) :=
  v.low_point
    (tx_mem_eCoords.mpr ⟨hs.2, hx.ge, hx.le.trans (by norm_num [rim, stop])⟩)
    hs.1 (by rw [sp_tx, hx]; norm_num [rim])

lemma interior_disk (hx : rad x < rim) : v.Wins (v.L.base.b (tx 0 x)) := by
  have hr : rad (sp (tx 0 x)) < rim := by simpa
  have hd : tx 0 x ∈ iCoords := ⟨le_rfl, hr.le⟩
  obtain ⟨q, hq, qt, a⟩ := v.release hd hr
    (by simpa only [tx_zero, mem_Ici, zero_add] using v.delay.le)
  rw [tx_zero, zero_add] at qt
  have h0 : 0 ≤ q 0 := a.right_mem.1
  have win := v.rim_point hq (s := -(q 0))
    ⟨neg_le_neg qt.le, neg_nonpos.mpr h0⟩
  rw [← (v.good.rim_eq h0 hq).2, tx_sp] at win
  rw [← v.ok.base.ic_symm (i_core _ hd)]
  refine v.win_before ?_ win
  apply Chron.causal _ (v.good.good.mono (subset_univ _))
  rw [← v.good.same.chron]
  exact (v.ok.base.match_i.boxMatch.chron_symm v.ok.base.ibox a).mono
    (fun _ hx => ⟨.core, hx⟩)

lemma vision (z) : v.Wins (v.w.σ z) := by
  rcases lt_or_ge (1 / 4) (radClock z) with hr | hr
  · rw [← (v.ok.mark_σ hr).eq_of_nhds]
    exact v.front (v.ok.leg hr) ((by norm_num : (-1 : ℝ) ≤ 1 / 4).trans hr.le)
  have hd : z ∈ baseDisk := hr.trans (by norm_num)
  rw [v.ok.σ_eq, v.ok.base.σ_disk hd]
  rcases lt_or_ge (rad z) rim with hx | hx
  · exact v.interior_disk hx
  exact v.win_bump ⟨le_rfl, by simpa using radClock_nonneg.mpr hx, roof_le_tau _,
    by rw [radius_tx]; exact hd⟩

end Vista

/-! ## Assembly -/

open Merger
open scoped Assembly.Target Assembly.Merger

attribute [local instance] rear fixedLabels fixedTrims makeWorlds makeSkies

lemma stationLabels [Run] [Chambers] [Deck] [Mids] [Fars] [Layouts] [LayoutsOK] (u) :
    Deck.ref.A u ≤ Deck.ref.last ↔ u ∈ labels eCoords := by
  obtain ⟨_, h⟩ := LayoutsOK.ok.exists
  rw [← Trim.full_ann]
  refine Iff.trans ?_ (h.bottom_le u)
  change _ ↔ Deck.ref.A (sp (tx 0 u)) ≤ Deck.ref.last
  rw [sp_tx]

theorem outerTests [BaseStation] [Run] [BaseOK] [Stride] [IField] [ITracks] [EField]
    [ETracks] [Bus] [Network] [ECore] [Orbital] [RestMass] [Deck] [DeckOK] [DeckStatic]
    [DeckTests] [Mids] [MidsOK] [Fars] [Layouts] [LayoutsOK] [OuterWalls]
    [ReferenceAPI] [SmoothBranching.Geometry.TubeAPI] [PathTheory] [PushAPI]
    [LowerAPI] [Far.FrameAPI] [LimitAPI] :
    OuterTests := by
  obtain ⟨w, _, k, hk, m, U, hu, tests⟩ := Through.actual (Orbital.mem 0)
    (DeckOK.geom.of_le (by omega) (by decide)) DeckStatic.tail stationLabels Chambers.period_pos
  refine ⟨U, hu, k, hk, ?_⟩
  filter_upwards [LayoutsOK.ok, OuterWalls.walls, Network.moves, tests]
    with n ok walls moves probes
  rw [pinTime, ← neg_mul]
  let v (y) (hy : y ∈ U) : Vista :=
    ⟨⟨Deck.ref, Layouts.L n, _, _, _, canopy n, _, ok, walls.1⟩, _, m, _, y, w, probes y hy,
      moves.1, Chambers.period_pos⟩
  let v₀ := v _ (mem_of_mem_nhds hu)
  refine ⟨fun _ hx y hy => (v y hy).side hx.1 hx.2, v₀.early, ?_⟩
  rintro _ ⟨z, rfl⟩
  exact v₀.vision z

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.C] attribute [instance] SmoothBranching.Crease.outerTests

end Crease

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
