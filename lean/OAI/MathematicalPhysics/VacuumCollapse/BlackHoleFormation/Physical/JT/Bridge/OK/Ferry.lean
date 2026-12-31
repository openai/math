module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.JT.Ride
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cone
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManScalar
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix

/-!
# Riding through the pulse

First verify soundness. We have a film along a series, giving
smooth dependence near each marker; in particular this controls
the metric and lag functions. Next get aboard from the lit Kerr
seed by verifying the seam (safety already verified in `Ride`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.JT.Bridge.OK

set_option autoImplicit false
noncomputable section

open Set Filter
open scoped Topology Matrix ContDiff Matrix.Norms.Elementwise

open SmoothBranching SmoothBranching.Cone.Extensions SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open Kerr Pulse
open Setup.Input (zero01 one01)

sb_fix_matrix
attribute [local irreducible] CdWithinAt

/-! ## From a series -/

/-- Monotone first coordinate fixes the orientation. -/
def Up (c : Cone 4) := c.Good ∧ ∀ w, c.causal w → 0 ≤ w 0

lemma up_limit {C : ℕ → Cone 4} {c : Cone 4} (hu : Up c)
    (ev : ∀ᶠ i in beam, Up (C i))
    (hg : Tendsto (fun i => (C i).g) beam (𝓝 c.g)) :
    Tendsto C beam (𝓝 c) := by
  obtain ⟨w, hw⟩ := hu.1.exists_time
  have hm : c.mono (Pi.single 0 1) := fun v hv => by simpa using hu.2 v hv
  have pos : 0 < w 0 := by simpa using hu.1.mono_dot_pos hm (by simp) hw
  refine (hu.1.tendsto_iff hw).mpr ⟨hg, ev.mono fun _ h => h.1, ?_⟩
  filter_upwards [ev, (hg.bil tendsto_const_nhds tendsto_const_nhds).eventually
    (gt_mem_nhds (hu.1.neg hw))] with i u neg
  refine (u.1.time_or_neg neg).resolve_right fun no => ?_
  exact (neg_lt_zero.mpr pos).not_ge (u.2 _ (u.1.causal_of_time no))

lemma box : (0.6:ℝ) < 2 := by norm_num

lemma nbd {p} (s : p ∈ Ferry.strip) : Ferry.strip ∈ 𝓝 p :=
  continuous_x.continuousAt.eventually (isOpen_Ioo.mem_nhds s)

variable {z : Bridge}

def scale (b : Ferry) (p) := ((x p / b.R)^2)⁻¹
def physical (b : Ferry) : Lor (flat 4) :=
  ⟨fun p => (b.hP.cone p).scale (scale b p)⟩

variable (h : z.OK) {i : ℕ} {p : V 4} {m : V 3} {t : ℝ}
include h

lemma shape (i) : (z.b i).Shape := (h.each i).foot.shape

lemma fixed (i) : (z.b i).R = (z.b 0).R ∧ (z.b i).toP = (z.b 0).toP ∧
    (z.b i).toF = (z.b 0).toF := by
  obtain ⟨_, _, _, s, _, m, e⟩ := h.series
  obtain ⟨a, b, c, _⟩ := s.stationary (m i) (m 0)
  rw [e]
  exact ⟨a, b, c⟩

lemma lag {y} (hp : p ∈ (z.b 0).ch) (hy : Tendsto y beam (𝓝 p)) :
    ∀ᶠ i in beam, ContinuousAt (z.b i).lag (y i) := by
  obtain ⟨_, _, t, s, ht, m, e⟩ := h.series
  rw [e] at hp ⊢
  filter_upwards [(ht.prodMk_nhds hy).eventually ((s.lag_cd (m _) hp).eventually (by decide))]
    with i cd
  exact cd.continuousAt.comp (continuousAt_const.prodMk continuousAt_id)

lemma raw {y} (hp : p ∈ (z.b 0).ch) (hy : Tendsto y beam (𝓝 p)) :
    ((z.b 0).hP.cone p).Good ∧ Tracks (fun i => (z.b i).hP) y (z.b 0).hP p := by
  obtain ⟨_, B, t, s, ht, m, e⟩ := h.series
  rw [e] at hp ⊢
  have jet := ((TendsJet.const (n := 1) ht).prodMk (TendsJet.id hy)).post
    ((s.h_cd (m _) hp).of_le (by decide))
  have n := s.inward_near (m _) hp
  have u : Up ((B (t 0)).hP.cone p) :=
    let ⟨g, _, m⟩ := n.self_of_nhds (m _); ⟨g, m⟩
  refine ⟨u.1, up_limit u ?_ jet.tendsto, jet⟩
  filter_upwards [(ht.prodMk_nhds hy).eventually n] with i w
  exact ⟨(w (m i)).1, (w (m i)).2.2⟩

lemma pos (i) (s : p ∈ Ferry.strip) : 0 < scale (z.b i) p :=
  inv_pos.mpr (sq_pos_of_pos (div_pos s.1 (h.shape i).Rpos))

lemma physical_limit {y} (hp : p ∈ (z.b 0).ch) (hy : Tendsto y beam (𝓝 p)) :
    Tracks (fun i => physical (z.b i)) y (physical (z.b 0)) p := by
  obtain ⟨good, c, g⟩ := h.raw hp hy
  have s := (h.shape 0).ch_strip hp
  have r := (h.shape 0).Rpos
  have ht : Tendsto (fun i => (z.b i).R) beam (𝓝 (z.b 0).R) :=
    tendsto_const_nhds.congr (fun i => (h.fixed i).1.symm)
  have j : TendsJet 1 beam (fun i => scale (z.b i)) y (scale (z.b 0)) p :=
    ((((contDiffAt_x (s.2.trans box)).tendsJet hy).div (TendsJet.const ht)
      r.ne').pow 2).inv (sq_pos_of_pos (div_pos s.1 r)).ne'
  exact ⟨c.cone_scale j.tendsto good (h.pos _ s), j.smul g⟩

lemma along {a u} (ha : Tendsto a beam (𝓝 m)) (hu : Tendsto u beam (𝓝 t))
    (hm : rad m = 1) (ht : t ∈ Icc 0 1) :
    Tendsto (fun i => (z.b i).ray (a i) (u i)) beam (𝓝 ((z.b 0).ray m t)) := by
  obtain ⟨_, _, _, s, hp, m, e⟩ := h.series
  rw [e]
  exact (s.path_cd (m _) hm ht).continuousAt.tendsto.comp (hp.prodMk_nhds (ha.prodMk_nhds hu))

/-! ## Footprint -/

lemma src (hp : p ∈ z.ferry.o.cell i) : p ∈ (z.u i).foot.pp.source :=
  (h.each i).foot.srcP (.inl hp.1)

lemma metric (hp : p ∈ z.ferry.o.cell i) :
    (z.ferry.o.met i).cone =ᶠ[𝓝 p] (physical (z.b i)).cone := by
  filter_upwards [nbd hp.2, (z.u i).foot.pp.open_source.mem_nhds (h.src hp)] with q s src
  let X := (z.u i).X
  let pp := (z.u i).foot.pp
  change ((X.g.cone (pp q)).pull (jac (flat 4) X.N pp q)) =
    ((z.b i).hP.cone q).scale _
  rw [X.g_cone, (h.each i).foot.omegaP src, ite_eq_left (div_pos s.1 (h.shape i).Rpos),
    Cone.pull_scale, ← (h.each i).foot.metricP src]
  rfl

lemma retained_iff (hp : p ∈ z.ferry.o.cell i) :
    z.ferry.o.e i p ∈ (z.film.S i).R ↔ 0 < (z.b i).lag p :=
  let a := (h.each i).incidence
  (retained (a.pulseE hp.1 hp.2.1)).trans (a.pulse hp.1 hp.2.1)

lemma mark (i) : z.ferry.o.mark i = (z.b i).ch := by
  ext p
  constructor
  · rintro ⟨hp, no⟩
    exact ⟨hp.1, le_antisymm (le_of_not_gt (mt (h.retained_iff hp).mpr no)) hp.1.2.2.1⟩
  · intro ch
    have hp : p ∈ z.ferry.o.cell i := ⟨ch.1, (h.shape i).ch_strip ch⟩
    exact ⟨hp, mt (h.retained_iff hp).mp ch.2.le.not_gt⟩

lemma cell (i) (s : p ∈ Ferry.strip) :
    p ∈ z.ferry.o.cell i ↔ p ∈ z.ferry.side ∧ 0 ≤ (z.b i).lag p := by
  change _ ↔ (z.a.b.v ≤ p 0 ∧ (z.b 0).toF p 0 ≤ 0) ∧ _
  rw [← (h.each i).seam, ← (h.fixed i).2.2]
  constructor
  · rintro ⟨⟨lo, _, lag, hi⟩, _⟩
    exact ⟨⟨lo, hi.resolve_left s.1.ne'⟩, lag⟩
  · rintro ⟨⟨lo, hi⟩, lag⟩
    exact ⟨⟨lo, ⟨s.1.le, s.2⟩, lag, .inr hi⟩, s⟩

lemma gate (s : p ∈ Ferry.strip) : ContinuousAt z.ferry.gate p :=
  (continuous_apply _).continuousAt.comp ((h.shape 0).toF_cd s).continuousAt

lemma closed (hp : p ∈ closure (z.ferry.o.cell i)) (s : p ∈ Ferry.strip)
    (ct : ContinuousAt (z.b i).lag p) :
    p ∈ z.ferry.o.cell i := by
  have parts ⦃q⦄ (m : q ∈ z.ferry.o.cell i) := (h.cell _ m.2).mp m
  apply (h.cell i s).mpr
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact isClosed_Ici.closure_subset ((continuous_apply 0).continuousWithinAt.mem_closure
      hp (fun _ m => (parts m).1.1))
  · exact isClosed_Iic.closure_subset ((h.gate s).continuousWithinAt.mem_closure
      hp (fun _ m => (parts m).1.2))
  · exact isClosed_Ici.closure_subset (ct.continuousWithinAt.mem_closure
      hp (fun _ m => (parts m).2))

/-! ## Geometry -/

lemma ray_mark (i) (hm : rad m = 1) (ht : t ∈ Icc 0 1) :
    (z.b i).ray m t ∈ z.ferry.o.mark i :=
  (h.mark i).symm ▸ (h.each i).markP hm ht

lemma ends (i) (hm : rad m = 1) (ht : t ∈ Icc 0 1) :
    Ends z.a.b.v z.ferry.gate t ((z.b i).ray m t) := by
  have hp := (h.ray_mark i hm ht).1
  exact
    { here := ((h.cell i hp.2).mp hp).1
      bot := by rw [← (h.each i).seam]; exact (h.shape i).ray_v hm ht
      top := by
        have t := (h.shape i).ray_t hm ht
        rw [(h.fixed i).2.2] at t
        exact t
      open_neg := fun lt => (h.gate hp.2).eventually (gt_mem_nhds lt) }

lemma dense (ch : p ∈ (z.b i).ch) :
    p ∈ closure (z.ferry.o.pre i) := by
  obtain ⟨⟨m, t⟩, ⟨hm, ht⟩, rfl⟩ := (h.shape i).ray_bij.surjOn ch
  refine Objective.dense_ends dense01 ((h.shape i).ray_path hm).continuousOn ?_ t ht
  intro u mid
  have r := interior_subset mid
  have ma := h.ray_mark i hm r
  have ch := h.mark i ▸ ma
  have freq : ∃ᶠ q in 𝓝 ((z.b i).ray m u), 0 < (z.b i).lag q := by
    rw [← ch.2]
    by_contra! max
    have d := (h.shape i).lag_inward ch
    rw [IsLocalMax.fderiv_eq_zero max] at d
    simp at d
  refine mem_closure_iff_frequently.mpr ((freq.and_eventually
    (inter_mem (nbd ma.1.2) ((h.ends i hm r).midst mid))).mono ?_)
  rintro q ⟨pos, s, side⟩
  have m := (h.cell i s).mpr ⟨side, pos.le⟩
  exact ⟨m, (h.retained_iff m).mpr pos⟩

lemma good (hp : p ∈ z.ferry.o.cell i) (ct : ContinuousAt (z.b i).lag p) :
    z.ferry.o.Good z.ferry.side i p where
  here := hp
  side_mem := ((h.cell i hp.2).mp hp).1
  maps :=
    let ⟨a, w⟩ := (h.each i).incidence.pulseE hp.1 hp.2.1
    ⟨.inl a, w⟩
  cd := ((h.each i).foot.chartP.symm_cdAt (h.src hp)).of_le (by decide)
  det := ((h.each i).foot.chartP.of_le (by decide)).det_jac_symm_ne (h.src hp)
  dense := by
    by_cases m : z.ferry.o.e i p ∈ (z.film.S i).R
    · exact subset_closure ⟨hp, m⟩
    exact h.dense ((h.mark i).subset ⟨hp, m⟩)
  nbd m := by
    have pos := (h.retained_iff hp).mp m
    refine eventually_nhdsWithin_iff.mpr ?_
    filter_upwards [nbd hp.2, ct.eventually (le_mem_nhds pos)] with q s lag side
    exact (h.cell i s).mpr ⟨side, lag⟩

public lemma ferry_sound : z.ferry.Sound where
  interval := ordConnected_Icc
  last := ⟨one01, fun _ m => m.2⟩
  unit := h.angle
  bij i := by rw [h.mark i]; exact (h.shape i).ray_bij
  cont
    | (_, _), ⟨hm, ht⟩ => ((h.shape 0).ray_cd ht hm).continuousAt.continuousWithinAt
  causal hm := by
    refine ((h.shape 0).ray_path hm).change ?_
    intro t ht v w
    have hp := (h.ray_mark 0 hm ht).1
    rw [Lor.causal, (h.metric hp).self_of_nhds]
    exact (Cone.scale_causal _ (h.pos _ hp.2)).mpr w
  along a u hm ht _ := h.along a u hm ht
  proper m _ := beam_limit isCompact_Icc (m.mono fun _ => And.right)
  end_val hm := (h.ends 0 hm one01).top.mpr rfl
  end_neg hm ht := (h.ends 0 hm ht).neg
  cap hm := (h.ends 0 hm one01).cap
  midst hm mid := (h.ends 0 hm (interior_subset mid)).midst mid
  good hp := h.good hp.1 ((h.shape _).lag_cd ((h.mark _).subset hp)).continuousAt
  fits hp := by
    intro y hy hm
    filter_upwards [hm, hy.eventually (nbd hp.1.2), h.lag ((h.mark _).subset hp) hy]
      with i m s ct
    exact h.good (h.closed m s ct) ct
  look hp _ hy hm :=
    (h.physical_limit ((h.mark _).subset hp) hy).congr
      (hm.mono fun _ m => (h.metric m).symm) (h.metric hp.1).symm

public lemma ferry_launch : z.ferry.Launch 0 z.a.b.v where
  first := ⟨zero01, fun _ m => m.1⟩
  lt := zero_lt_one
  val := (h.ends 0 h.angle zero01).bot.mpr rfl
  base := (h.ends 0 h.angle zero01).base

/-! ## The Kerr seam -/

open Optics

omit h in lemma strip (w : x p ∈ Ioo 0 wallX) : p ∈ Ferry.strip :=
  ⟨w.1, w.2.trans (by norm_num [wallX])⟩

lemma enter (i) (s : p ∈ Ferry.strip) : (z.b i).toP p ∈ Ferry.strip := by
  change x ((z.b i).toP p) ∈ Ioo 0 0.6
  rw [(h.shape i).toP_x s]
  exact s

lemma turn (s : p ∈ Ferry.strip) : Turn (z.b 0).toP p := by
  have cd := cdAt_flat_iff.mpr ((h.shape 0).toP_cd s)
  have cf := cdAt_flat_iff.mpr ((h.shape 0).toF_cd (h.enter 0 s))
  refine ⟨cd.of_le (by decide), Matrix.det_ne_zero_of_left_inverse
    (jac_left_inv (cd.of_le (by decide)) (cf.of_le (by decide)) ?_)⟩
  exact mem_of_superset (nbd s) fun _ => (h.shape 0).toF_toP

lemma base (lit : Lit z.deck z.n) (i) (w : x p ∈ Ioo 0 wallX) (zero : p 0 = 0) :
    ((z.b 0).toP p ∈ z.ferry.o.cell i ↔ p ∈ (late z.deck).cell i) ∧
    (p ∈ (late z.deck).cell i →
      z.ferry.o.e i ∘ (z.b 0).toP =ᶠ[𝓝 p] (late z.deck).e i) := by
  rw [← (h.fixed i).2.1]
  have s := strip w
  have d : p ∈ Ferry.deck := ⟨zero.ge, w.1.le, w.2.le⟩
  have iff : (z.b i).toP p ∈ z.ferry.o.cell i ↔ p ∈ (late z.deck).cell i := by
    rw [lit.base i p zero w]
    constructor
    · intro m
      have top := (h.shape i).earlyF_deck.subset ⟨⟨zero.le, .inr ⟨s, m.1⟩⟩, d⟩
      exact top.2.2
    · intro xle
      have ef := (h.shape i).earlyF_deck.symm.subset ⟨d, zero, xle⟩
      exact ⟨(ef.1.2.resolve_left w.1.ne').2, h.enter i s⟩
  refine ⟨iff, fun m => ?_⟩
  filter_upwards [nbd s, (z.u i).foot.ff.open_source.mem_nhds ((h.each i).foot.srcF (.inr d)),
    ((h.shape i).toP_cd s).continuousAt
      ((z.u i).foot.pp.open_source.mem_nhds (h.src (iff.mpr m)))] with q qs fq pq
  exact ((h.each i).foot.overlap pq fq).mpr ⟨h.enter i qs, (h.shape i).toF_toP qs⟩

lemma link (lit : Lit z.deck z.n) (hm : rad m = 1) :
    z.ferry.o.Link (late z.deck) z.ferry.gate 0 (z.ferry.ray 0 m z.ferry.top)
      (edgePt (z.b 0).f m) := by
  have w := (h.each 0).edge_x hm
  refine ⟨(z.b 0).toP, h.turn (strip w), ?_, ?_⟩
  · rw [← (h.shape 0).ray_one hm]
    exact (h.shape 0).toP_toF (h.ray_mark 0 hm one01).1.2
  filter_upwards [continuous_x.continuousAt (isOpen_Ioo.mem_nhds w)] with p pw
  have e : z.ferry.gate ((z.b 0).toP p) = p 0 :=
    congrFun ((h.shape 0).toF_toP (strip pw)) 0
  rw [e]
  exact ⟨.rfl, .rfl, fun zero i => h.base lit i pw zero⟩

variable [Lor.PathTheory] [Lor.PushAPI] [Barrier.LocalAPI]

public lemma ferry_ride (lit : Lit z.deck z.n) (safe : z.ferry.Safe) : z.ferry.Rolling := by
  obtain ⟨m, hm, sp⟩ := lit.start
  refine h.ferry_sound.roll h.valid safe (h.link lit hm) hm ?_
  exact
    { base := rfl
      focus := lit.focused m hm
      hit := sp
      forward := fun U u => (lit.stain m hm U u).mono fun _ k s => (k s).2 }

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.JT.Bridge.OK
