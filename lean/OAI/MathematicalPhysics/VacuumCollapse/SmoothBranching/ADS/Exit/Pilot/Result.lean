module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.APIPier
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.APIHits
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.Pilot.Metrics
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNearJet
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps

/-!
# Exit lane Pilot

Combine conic and body calculations through the lane.

* Parameter continuity: ordinary composition from calibrations
  and ambient fields. This also gets us the ∞-regularity clause,
  by applying it with a constant parameter and working through the
  point (finite jet calculations with external derivative counts
  wouldn't suffice).
* Open matrix conditions at lane points, from the metric estimates.
* Set up the two environments with the panel sizes used by Score,
  at an arbitrary lane point. `Flight` collects the hypotheses.
* Marker convergence: choose a separate conic environment for this
  at unit retarded-time scale; the marker placement on that panel
  includes a depth-dependent affine term in retarded time in the
  spatial slot, converging away, so composition of jets works.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.Pilot

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

open Filter Ultra
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix
open Sec Rate

section
open SmoothBranching.Extensions
open scoped Ultra.Grow

variable {e : Env}

/-! ### Parameter continuity -/

section
variable {ι : Type} {t : Filter ι} {F : ι → Rig} {f : Rig}

lemma dual_tends {q : V 4} (h : TendsCAt ∞ t (fun i => (F i).raw) f.raw q)
    (det : (cof f q).det ≠ 0) :
    TendsCAt ∞ t (fun i => dualMap (F i)) (dualMap f) q :=
  ((h.clm rawCof).post (contDiffAt_matrix_inv det)).clm mv

open Place

lemma cone_tends {p : V 4} {l : Sleeve} {a : ℝ}
    (curve : CalVaries l t F f (l.view p))
    (raw : TendsCAt ∞ t (fun i => (F i).raw) f.raw (pos l f p))
    (det : (cof f (pos l f p)).det ≠ 0) (nz : den l f p ≠ 0)
    (hs : sp p ≠ 0) (ht : Panel.scale l p ≠ 0)
    (sleeve : ContDiffAt ℝ ∞ (fun q => cut a (l.view q 0) • l.entry q) p) :
    TendsCAt ∞ t (fun i => cone l a (F i)) (cone l a f) p := by
  have v : TendsCAt ∞ t (fun _ => l.view) l.view p :=
    (Panel.cd_view _ hs ht).tendsCAt
  have state := v.andThen curve.1
  have frame := v.andThen curve.2
  have point : TendsCAt ∞ t (fun i => pos l (F i)) (pos l f) p := state.fst
  have vel := state.snd.snd
  have vv := v.apply 0
  have half : TendsCAt ∞ t (fun _ _ => (1 / 2 : ℝ)) (fun _ => 1 / 2) p := tendsCAt_fixed
  have K : TendsCAt ∞ t (fun i => target l (F i)) (target l f) p :=
    ((vv.smul frame.snd.snd.snd.fst).add (half.smul vel)).sub frame.snd.snd.fst
  have H : TendsCAt ∞ t (fun i => Place.dir l (F i)) (Place.dir l f) p :=
    (point.andThen (dual_tends raw det)).clm_apply (K.clm mid)
  have solder : TendsCAt ∞ t (fun i => solder (F i)) (solder f) _ := raw.clm rawSolder
  have θ := (point.andThen solder).clm_apply H
  have A := (point.andThen ((raw.clm rawConn).clm actCL)).clm_apply H
  have d := point.andThen (solder.fderiv_right (m := ∞) (by simp))
  have second := ((d.clm_apply H).clm_apply H).add (A.clm_apply θ)
  have b : TendsCAt ∞ t (fun i => beta l (F i)) (beta l f) p :=
    (half.mul ((second.clm pairCL).clm_apply vel)).neg
  have rr : ContDiffAt ℝ ∞ (rad ∘ sp) p :=
    (contDiffAt_rad hs).comp p contDiff_sp.contDiffAt
  have c : TendsCAt ∞ t (fun i => den l (F i)) (den l f) p :=
    (state.snd.fst.mul (rr.tendsCAt.add (half.mul (Panel.cd_scale _ hs).tendsCAt))).add
      ((K.sub θ).apply 1)
  have k := c.inv nz
  have step : TendsCAt ∞ t (fun i => step l (F i)) (step l f) p :=
    (k.mul ((tendsCAt_fixed (c := (1 : ℝ))).sub (k.mul b))).smul H
  have gate := vv.post (cut_cd a le_rfl).contDiffAt
  unfold cone patch
  simp only [smul_sub]
  exact point.add (step.add ((sleeve.tendsCAt.sub (gate.smul point)).sub (gate.smul step)))

lemma center_tends {p : V 4} {l : Sleeve}
    (curve : ∀ n i, CalVaries l t F f (rod n i))
    (raw : TendsCAt ∞ t (fun j => (F j).raw) f.raw ((f.cal l).pos Lace.pole))
    (det : (cof f ((f.cal l).pos Lace.pole)).det ≠ 0)
    (lam : (f.cal l).lam Lace.pole ≠ 0) (nz : D l p ≠ 0) :
    TendsCAt ∞ t (fun i => center l (F i)) (center l f) p := by
  have a := tendsto_alignment fun n i => (curve n i).1.tendsto_apply tendsto_const_nhds
  have state := (tendsCAt_fixed (x := p) (c := Lace.pole)).andThen (curve false 0).1
  exact state.fst.add ((state.snd.fst.inv lam).smul
    ((state.fst.andThen (dual_tends raw det)).clm_apply
      (((tendsCAt_const a).clm mv).clm_apply (cd_invert nz).tendsCAt)))

end

def Stays (m : Model) (ρ : ℝ) (f : Rig) (X : Rig → V 4 → V 4) (p : V 4) : Prop :=
  ∀ {ι : Type} {t : Filter ι} {F : ι → Rig}, Varies m ρ t F f →
    TendsCAt ∞ t (fun i => X (F i)) (X f) p

lemma Stays.congr {m : Model} {ρ : ℝ} {f : Rig} {X Y : Rig → V 4 → V 4} {p : V 4}
    (h : Stays m ρ f X p) (eq : ∀ᶠ q in 𝓝 p, ∀ g, X g q = Y g q) :
    Stays m ρ f Y p :=
  fun w => (h w).congr
    ((tendsto_snd.eventually eq).mono fun _ hx => hx _) (eq.mono fun _ hx => hx _)

variable {y : Hy (V 4)}

lemma Light.cd_gate_entry (l : Light e) (high : e.k = ∞) (hy : e.Nbh y) :
    Ev (ContDiffAt ℝ ∞ (fun q => cut e.a (e.l.view q 0) • e.l.entry q) (e.p y)) := by
  rcases l.dichotomy with n | a
  · filter_upwards [n.finish_collar hy, l.space hy, l.time hy] with i hc hs ht
    have g := e.pad.sleeve hc
    have d : ContDiffAt ℝ ∞ e.l.map _ := g.2.2.1.cd_map.of_le high.ge
    have t : ContDiffAt ℝ ∞ (fun p => p 0) (e.p y) :=
      (contDiff_apply ℝ ℝ 0).contDiffAt
    have r : ContDiffAt ℝ ∞ (rad ∘ sp) (e.p y) :=
      (contDiffAt_rad hs).comp _ contDiff_sp.contDiffAt
    have input : ContDiffAt ℝ ∞
        (fun p => plot (slip p) (rad (sp p))⁻¹ (sp p)) (e.p y) :=
      (t.sub r).tx ((contDiffAt_const.add (r.inv (rad_pos_iff.mpr hs).ne')).smul
        ((contDiffAt_dir hs).comp _ contDiff_sp.contDiffAt))
    have v := (contDiff_apply ℝ ℝ (0 : Fin 4)).contDiffAt.comp _
      (Panel.cd_view (k := ∞) e.l hs ht.ne')
    exact ((cut_cd _ le_rfl).contDiffAt.comp _ v).smul (d.comp (e.p y) input)
  · filter_upwards [a.sep hy, l.space hy, l.time hy] with i gap hs ht
    have v : ContinuousAt (fun q => |e.l.view q 0 - 1|) (e.p y) :=
      (((continuous_apply 0).continuousAt.comp
        (Panel.cd_view (k := ∞) e.l hs ht.ne').continuousAt).sub continuousAt_const).abs
    apply (contDiffAt_const (c := 0)).congr_of_eventuallyEq
    filter_upwards [v.eventually (lt_mem_nhds gap)] with q h
    rw [cut_zero e.a_pos h.le, zero_smul]

variable [CurveAPI]

lemma Env.varies (high : e.k = ∞) {c : Hy (V 4)} (hc : Close e.arcs c) :
    Ev (∀ {ι : Type} {t : Filter ι} {F : ι → Rig}, Varies e.m e.ρ t F e.f →
      CalVaries e.l t F e.f c) :=
  CurveAPI.varies (z := e.z) (δ := e.δ) (high ▸ e.blend) (high ▸ e.pad) hc

lemma Light.stays (l : Light e) (high : e.k = ∞) (hy : e.Nbh y) :
    Ev (Stays e.m e.ρ e.f (Place.cone e.l e.a) (e.p y)) := by
  filter_upwards [e.varies high (l.c.close hy), l.cd_gate_entry high hy, l.space hy, l.time hy,
    e.det (l.seat.close hy), e.mem (l.seat.close hy), l.scale_den.nz hy]
    with i v sleeve hs ht det mem nz
  rw [l.den_run] at nz
  intro _ _ _ w
  exact cone_tends (v w) (w _ mem).1 det nz hs ht.ne' sleeve

lemma Body.center_stays [CoastAPI] (b : Body e) (high : e.k = ∞) (hy : e.Nbh y) :
    Ev (Stays e.m e.ρ e.f (Place.center e.l) (e.p y)) := by
  have varies := eventually_all.mpr fun n =>
    eventually_all.mpr fun i => e.varies high (b.close_rod n i)
  filter_upwards [varies, e.det (b.star.close hy), e.mem (b.star.close hy),
    b.scale_lam.nz hy, b.scale_D.nz hy] with j v det mem lam nz
  intro _ _ _ w
  exact center_tends (fun n i => v n i w) (w _ mem).1 det lam nz

lemma Conic.stays (l : Conic e) (high : e.k = ∞) (hy : e.Nbh y) :
    Ev (Stays e.m e.ρ e.f (chart e.m e.a) (e.p y)) := by
  filter_upwards [l.toLight.stays high hy, l.ratio_big hy] with i h gap
  exact h.congr (((Place.cd_ratio (k := ∞) gap.1.ne').continuousAt.eventually
    (lt_mem_nhds gap.2)).mono fun _ hh g => (chart_cone hh.le _ g).symm)

lemma Body.stays [CoastAPI] (b : Body e) (high : e.k = ∞) (hy : e.Nbh y) :
    Ev (Stays e.m e.ρ e.f (chart e.m e.a) (e.p y)) := by
  rcases b.dichotomy with c | l
  · filter_upwards [b.center_stays high hy, c y hy, b.scale_T.nz hy] with i h gap nz
    rw [b.T_run] at nz
    exact h.congr (((Place.cd_ratio (k := ∞) nz).continuousAt.eventually
      (gt_mem_nhds gap)).mono fun _ hh g => (chart_center hh.le _ g).symm)
  · filter_upwards [b.center_stays high hy, l.stays high hy, b.scale_T.nz hy] with i h k nz
    rw [b.T_run] at nz
    exact fun w => (k w).add
      ((centerCut_cd.contDiffAt.comp _ (Place.cd_ratio nz)).tendsCAt.smul ((h w).sub (k w)))

omit [CurveAPI] in
lemma Env.cd_top (high : e.k = ∞)
    (h : Ev (Stays e.m e.ρ e.f (chart e.m e.a) (e.p y))) :
    Ev (ContDiffAt ℝ ∞ e.Xmap (e.p y)) := by
  have all : Ev (∀ q ∈ e.m.Room e.ρ, e.f.Regular e.k q) :=
    ev_forall.mpr fun q => ev_imp.mpr fun hq => (e.blend.regular q hq).mono fun g => g.self_of_nhds
  rw [high] at all
  filter_upwards [h, all] with i s r
  have v : Varies e.m e.ρ (pure ()) (fun _ => e.f) e.f :=
    fun q hq => ⟨(r q hq).cd_raw.tendsCAt, (r q hq).cd_B.tendsCAt⟩
  exact (s v).contDiffAt

def Regime (e : Env) := Conic e ∨ Body e

namespace Regime
variable [CoastAPI] (r : Regime e)
include r

lemma stays (high : e.k = ∞) (hy : e.Nbh y) :
    Ev (Stays e.m e.ρ e.f (chart e.m e.a) (e.p y)) :=
  r.elim (fun l => l.stays high hy) fun b => b.stays high hy

omit [CurveAPI] [CoastAPI] in
lemma through {P : Hy (V 4 → Prop)} (h : ∀ y : Hy (V 4), e.Nbh y → Ev (P (e.p y))) :
    Ev (∀ᶠ q in 𝓝 (e.p e.x), P q) := by
  have a := e.through (P := P ∘ e.p) h e.here
  rcases r with l|b
  · filter_upwards [a, l.panel, e.z.positive, e.pos] with i k eq hr hu
    rw [eq] at k ⊢
    have t := (Panel.continuous_out e.l e.z.R e.u).tendsto (Panel.into e.l e.z.R e.u e.x)
    rw [Panel.out_into _ hr.ne' hu.ne'] at t
    simpa only [Function.comp_apply, Panel.into_out _ hr.ne' hu.ne'] using t.eventually k
  · filter_upwards [a, b.iso, e.z.positive] with i k eq hr
    rw [eq] at k ⊢
    have t : Tendsto (fun y : V 4 => e.z.R⁻¹ • y) (𝓝 (e.z.R • e.x)) (𝓝 e.x) := by
      simpa only [inv_smul_smul₀ hr.ne'] using
        (show Continuous (fun y : V 4 => e.z.R⁻¹ • y) from by fun_prop).tendsto
          (e.z.R • e.x)
    simpa only [Function.comp_apply, smul_inv_smul₀ hr.ne'] using t.eventually k

variable [ScriAPI]

lemma through_cd {j : ℕ∞ω} (order : j ≤ e.n ∨ (j ≤ ∞ ∧ e.k = ∞)) :
    Ev (∀ᶠ q in 𝓝 (e.p e.x), ContDiffAt ℝ j e.Xmap q) := by
  refine r.through fun y hy => ?_
  rcases order with low | top
  · exact (r.elim (fun l => l.cd hy) (fun b => b.cd hy)).mono fun d =>
      d.of_le (low.trans (Nat.cast_le.mpr (Nat.le_succ _)))
  · exact (e.cd_top top.2 (r.stays top.2 hy)).mono fun d => d.of_le top.1

variable [AngularAPI]

lemma near_metric (h : e.Extra) : Near (𝓝 (eta 4)) (e.g (e.p e.x)) := by
  refine near_move (x := eta 4) tendsto_const_nhds ?_
  have c : ‖e.g (e.p e.x) - eta 4‖ ≲[e.z.cheap] e.z.R⁻¹ :=
    (r.elim (fun l => l.offset h) (fun b => b.offset h)).val
  ugrow [c, depth_gap e.z]

end Regime

def Certified (m : Model) (j : ℕ∞ω) (ρ R : ℝ) (f : Rig) (X : V 4 → V 4) (p : V 4) : Prop :=
  let G := Coord.pullback X f.phys p
  X p ∈ interior (m.Room ρ) ∧ R⁻¹ ^ 3 ≤ f.Ω (X p) ∧
    (∀ᶠ q in 𝓝 p, ContDiffAt ℝ j X q) ∧ (jacmat X p).det ≠ 0 ∧ Sliced G ∧ G 0 0 < 0

lemma Regime.certified [ScriAPI] [CoastAPI] [AngularAPI] (r : Regime e) (h : e.Extra)
    {j : ℕ∞ω} (order : j ≤ e.n ∨ (j ≤ ∞ ∧ e.k = ∞)) :
    Ev (Certified e.m j e.ρ e.z.R e.f e.Xmap (e.p e.x)) := by
  obtain ⟨D⟩ : Nonempty (Plot e) := r.elim (fun l => ⟨l.plot⟩) (fun b => ⟨b.plot⟩)
  have sl := (r.near_metric h).ev (isOpen_sliced.mem_nhds (fun _ => sliced_eta _))
  have neg := (tendsto_matrix.mp (r.near_metric h) 0 0).eventually
    (gt_mem_nhds (show eta 4 0 0 < 0 from neg_one_lt_zero))
  have reg := e.blend.regular _ ((D.inside e.here).mono fun g => interior_subset g)
  filter_upwards [sl, neg, reg, D.inside e.here, D.floor e.here, r.through_cd order]
    with i s n reg m z cd
  have phys : Matrix.IsSymm (e.f.phys (e.Xmap (e.p e.x))) :=
    reg.self_of_nhds.sliced.isSymm.smul _
  have slic := s (phys.pull _)
  refine ⟨m, z, cd, ?_, slic, n⟩
  have det := slic.det_ne
  rw [Env.g, Coord.pullback, det_pull] at det
  exact fun hz => det (by rw [hz]; simp)

/-! ### Position limits -/

omit [CurveAPI] in
lemma tip_eq [CoastAPI] (quiet : e.m.quiet = true)
    {c : V 4} (hc : c ∈ e.arcs) (t : c 0 = 0) : e.m.line.pos c = e.m.v := by
  have coast := CoastAPI.coast e.blend.valid
  have face : c ∈ e.m.Face := ⟨hc.1, by rw [t, (coast.edge_zero hc.1).mpr quiet]; simp⟩
  exact ((coast.tip face).mpr t).2

section

variable [ScriAPI]

lemma Conic.near (l : Conic e) {c} (hc : c ∈ e.arcs)
    (near : Near (𝓝 c) (e.l.view (e.p e.x))) :
    Near (𝓝 (e.m.line.pos c)) (e.Xmap (e.p e.x)) := by
  refine near_move (x := l.seat.pos.run e.x)
    ((e.near hc near).map continuousAt_fst) ?_
  have eq : Ev (‖e.Xmap (e.p e.x) - l.seat.pos.run e.x‖ = ‖l.patch.run e.x‖) := by
    filter_upwards [l.plot.read e.here] with i h
    change _ = (l.seat.pos.run e.x + l.patch.run e.x) at h
    rw [h, add_sub_cancel_left]
  ugrow [eq, l.cost_patch.small e.here]

lemma Conic.bounded (l : Conic e) :
    ‖e.Xmap (e.p e.x) - e.m.line.pos (e.l.view (e.p e.x))‖ ≺ 1 := by
  obtain ⟨c, hc, n⟩ := close_iff_near.mp l.arc
  have m : Near (𝓝 (e.m.line.pos c)) (e.m.line.pos (e.l.view (e.p e.x))) :=
    n.map (e.pad.margin hc).cd.fst.continuousAt
  apply near_zero_iff.mp
  simpa only [sub_self, norm_zero] using! ((l.near hc n).tendsto.sub m.tendsto).norm

lemma Regime.late [CoastAPI] (r : Regime e) (long : 1 ≺ e.u) :
    ‖e.Xmap (e.p e.x) - e.m.v‖ ≺ 1 := by
  simp only [← dist_eq_norm, ← near_nhds_iff]
  rcases r with l|b
  · obtain ⟨c, hc, n⟩ := close_iff_near.mp l.arc
    have t : c 0 = 0 := tendsto_nhds_unique
      (n.map (continuous_apply 0).continuousAt) (near_zero_iff.mpr (l.small_s long e.here))
    rw [← tip_eq (l.quiet long) hc t]
    exact l.near hc n
  · have hp : Lace.pole ∈ e.arcs := b.mem_rod false 0
    rw [← tip_eq b.quiet hp rfl]
    apply near_move (x := b.star.pos.run e.x)
      ((e.near hp tendsto_const_nhds).map continuousAt_fst)
    exact b.cost_delta.small e.here

end

/-! ### Apply on lane -/

structure Flight where
  m : Model
  k : ℕ∞ω
  j : ℕ∞ω
  ρ : ℝ
  δ : ℝ
  z : Depth
  f : Hy Rig
  blend : Blend m k ρ z f
  pad : m.Pad k ρ δ
  low : j + 100 ≤ k

namespace Flight
omit [CurveAPI]

variable (d : Flight)

abbrev a := padding d.δ
abbrev l := d.m.sl
abbrev rank := {n : ℕ // (n : ℕ∞ω) ≤ d.j}
variable (n : d.rank)

lemma room {w : ℕ} (le : w ≤ n.1 + 100 := by omega) :
    (w : ℕ∞ω) ≤ d.k :=
  (Nat.cast_le.mpr le).trans
    (by push_cast; exact (add_le_add_left n.2 _).trans d.low)

lemma order : ∃ n : d.rank, d.j ≤ n.val ∨ (d.j ≤ ∞ ∧ d.k = ∞) := by
  have le : d.j ≤ d.k := le_self_add.trans d.low
  have high := d.blend.valid.high
  by_cases u : d.k = ∞
  · exact ⟨⟨0, by simp⟩, .inr ⟨le.trans high, u⟩⟩
  obtain ⟨j, h⟩ : ∃ j : ℕ, d.j = j := by
    have lt := le.trans_lt (lt_of_le_of_ne high u)
    generalize d.j = j at *
    cases j with
    | top => simp at lt
    | coe j => cases j with
      | top => simp at lt
      | coe j => exact ⟨j, rfl⟩
  exact ⟨⟨j, h.ge⟩, .inl h.le⟩

lemma pos : 0 < d.a := div_pos d.pad.pos (by norm_num)
lemma small : d.a < 1 / 640 := by unfold a padding; linarith [d.pad.small]
lemma gap : 4 * d.a < d.δ / 2 := by unfold a padding; linarith [d.pad.pos]
lemma half : d.a ≤ 1 / 2 := by linarith [d.small]

def X : Hy (V 4 → V 4) := chart d.m d.a d.f

variable {p : Hy (V 4)}

def Good (p : Hy (V 4)) := Ev (p ∈ d.m.Lane d.a d.z.R)

lemma range (hp : d.Good p) : Panel.Range d.l d.z.R p :=
  Panel.range_of_lane d.half hp

def env (hp : d.Good p) (map : Hy (V 4 → V 4)) (x : Hy (V 4)) : Env :=
  ⟨d.m, d.k, d.ρ, d.δ, d.z, d.f, d.blend, d.pad, map, x, Panel.scale d.l p,
    (d.range hp).scale_pos, (d.range hp).scale_lower, (d.range hp).scale_rate, n, d.room n⟩

lemma extra (hp : d.Good p) (map x) : (d.env n hp map x).Extra :=
  d.room n (w := (n.1 + 1) + 16)

def panel (hp : d.Good p) :=
  d.env n hp (Panel.into d.l d.z.R (Panel.scale d.l p)) (Panel.center d.z.R p)

def iso (hp : d.Good p) := d.env n hp (fun y => d.z.R • y) (d.z.R⁻¹ • p)

lemma base_panel (hp : d.Good p) : Ev ((d.panel n hp).p (d.panel n hp).x = p) :=
  d.z.positive.mono fun h => Panel.into_center d.l h.ne' p

lemma base_iso (hp : d.Good p) : Ev ((d.iso n hp).p (d.iso n hp).x = p) :=
  d.z.positive.mono fun h => smul_inv_smul₀ h.ne' _

variable [CoastAPI]

lemma coast : d.m.Coast d.k := CoastAPI.coast d.blend.valid

lemma quiet (hp : d.Good p) (h : 1 ≺ Panel.scale d.l p) : d.m.quiet = true := by
  cases eq : d.m.quiet with
  | true => rfl
  | false =>
    obtain ⟨C, hc⟩ := d.coast.late_bounded eq
    have k : Ev (Panel.scale d.l p ≤ C + d.a - d.l.early + 1) :=
      hp.mono fun hx => add_le_add_left (sub_le_sub_right ((hx.2.2 eq).trans
        (add_le_add_left (abs_le.mp (hc _)).2 _)) _) _
    exfalso
    ugrow [h, k, (d.range hp).scale_pos]

lemma arc (hp : d.Good p) (ne : Ev (sp p ≠ 0)) :
    Close (d.m.Arcs d.δ) (d.l.view p) := by
  refine d.coast.arc_of_unit (s := d.δ / 2) ?_ (by linarith [d.pad.pos]) ?_
  · filter_upwards [hp, ne] with i hi nz
    have hx : angle p ≠ 0 := rad_pos_iff.mp (by rw [angle, rad_dir nz]; exact zero_lt_one)
    exact d.coast.strip_arcs hx hi.2 d.pos.le d.half d.gap
  filter_upwards [ne] with i nz
  rw [Sleeve.view, sp_tx]
  exact rad_dir nz

lemma cone (hp : d.Good p) (near : slip p ≺ d.z.R) :
    Conic (d.panel n hp) := by
  have light := (d.range hp).light near
  refine conic (Eventually.of_forall fun _ => rfl) light.normal
    (light.scale_near near) (d.arc ?_ ?_) (d.quiet hp)
  · filter_upwards [d.base_panel n hp, hp] with i eq hi
    rwa [eq]
  · filter_upwards [d.base_panel n hp, light.nonzero] with i eq hi
    rwa [eq]

lemma body (hp : d.Good p) (far : d.z.R ≲ slip p) :
    Body (d.iso n hp) := by
  have u := (d.range hp).scale_far far
  have g : d.Good ((d.iso n hp).p (d.iso n hp).x) := by
    filter_upwards [d.base_iso n hp, hp] with i eq hi
    rwa [eq]
  exact ⟨(Eventually.of_forall fun _ => rfl), d.range g,
    (d.base_iso n hp).mono (fun eq => (congrArg (Panel.scale d.l) eq).symm), u,
    d.quiet hp (by ugrow [u, depth_large d.z]),
    fun hz => d.arc g (Panel.Light.nonzero ⟨d.range g, hz⟩)⟩

lemma cover (hp : d.Good p) :
    ∃ (map : Hy (V 4 → V 4)) (x : Hy (V 4)), Ev (map x = p) ∧ Regime (d.env n hp map x) := by
  by_cases h : slip p ≺ d.z.R
  · exact ⟨_, _, d.base_panel n hp, .inl (d.cone n hp h)⟩
  · exact ⟨_, _, d.base_iso n hp, .inr (d.body n hp (by ugrow [h]))⟩

omit [CoastAPI] in
lemma entry {p : V 4} (hr : 10 < Place.T d.l p)
    (h : |slip p - d.l.early| ≤ d.a) (f : Rig) :
    chart d.m d.a f =ᶠ[𝓝 p] d.l.entry := by
  have b : Continuous (fun p => |slip p - d.l.early|) :=
    (((continuous_apply 0).sub (continuous_rad.comp continuous_sp)).sub continuous_const).abs
  filter_upwards [
    (Place.cd_T (k := ∞)).continuousAt.eventually (lt_mem_nhds hr),
    b.continuousAt.eventually
      (gt_mem_nhds (show |slip p - d.l.early| < 3 * d.a / 2 by linarith only [h, d.pos]))]
    with q t g
  obtain ⟨lo, up⟩ := abs_lt.mp g
  have r : Place.T d.l q / 2 < rad (sp q) := by
    unfold slip at up; unfold Place.T at t ⊢
    linarith only [up, t, d.small]
  rw [chart_cone]
  · refine Place.cone_entry d.pos ?_ f
    rw [Sleeve.view, tx_zero, Sleeve.tick]
    have v : 3 / 4 < slip q - d.l.early + 1 := by linarith only [lo, d.small]
    have pos : 0 < slip q - d.m.sl.early + 1 := by linarith only [v]
    rw [abs_le, ← one_div, le_sub_iff_add_le, sub_le_iff_le_add,
      le_div_iff₀ pos, div_le_iff₀ pos]
    constructor <;> linarith only [lo, up, mul_lt_mul_of_pos_left v d.pos]
  · rw [Place.ratio, Place.sq_eq, ← div_eq_mul_inv, le_div_iff₀]
    · nlinarith only [t, r]
    · exact sq_pos_of_pos (by linarith only [t])

end Flight
namespace Flight
variable (d : Flight) {p : Hy (V 4)} [CoastAPI]
variable [ScriAPI]

lemma bounded (hp : d.Good p) (short : slip p ≲ 1) :
    ‖d.X p - d.m.line.pos (d.l.view p)‖ ≺ 1 := by
  let n : d.rank := ⟨0, by simp⟩
  let e := d.panel n hp
  let err : Hy (V 4 → ℝ) := fun q => ‖d.X q - d.m.line.pos (d.l.view q)‖
  have k : err (e.p e.x) ≺ 1 :=
    (d.cone n hp (by ugrow [short, depth_large d.z])).bounded
  have eq : Ev (err (e.p e.x) = err p) := (d.base_panel n hp).mono fun hx => congrArg _ hx
  change err p ≺ 1
  ugrow [k, eq]

lemma late (hp : d.Good p) (long : 1 ≺ slip p) : ‖d.X p - d.m.v‖ ≺ 1 := by
  obtain ⟨map, x, eq, r⟩ := d.cover ⟨0, by simp⟩ hp
  have u : 1 ≺ Panel.scale d.l p := by unfold Panel.scale; ugrow [long]
  have k : ‖d.X (map x) - d.m.v‖ ≺ 1 := r.late u
  have eq : Ev (‖d.X (map x) - d.m.v‖ = ‖d.X p - d.m.v‖) := eq.mono fun h => by rw [h]
  ugrow [k, eq]

omit [ScriAPI] in
lemma varies (high : d.k = ∞) :
    Ev (∀ p ∈ d.m.Lane d.a d.z.R, Stays d.m d.ρ d.f (chart d.m d.a) p) := by
  refine ev_forall.mpr fun p => ev_imp.mpr fun hp => ?_
  obtain ⟨map, x, eq, r⟩ := d.cover ⟨0, by simp⟩ hp
  filter_upwards [eq, r.stays high (Env.here _)] with i h s
  rw [← h]
  exact s

variable [AngularAPI]

lemma score (hp : d.Good p) : Panel.Score d.l d.j d.z d.f
    (Coord.pullback d.X d.f.phys) p where
  cone near n low :=
    let l := d.cone ⟨n, low⟩ hp near
    ⟨l.offset (d.extra _ _ _ _), l.remainder (d.extra _ _ _ _)⟩
  body far n low := (d.body ⟨n, low⟩ hp far).offset (d.extra _ _ _ _)

lemma ok : Ev (PierOK d.m d.j d.ρ d.a d.z.R d.f d.X) := by
  have k : Ev (∀ p ∈ d.m.Lane d.a d.z.R, Certified d.m d.j d.ρ d.z.R d.f d.X p) := by
    refine ev_forall.mpr fun p => ev_imp.mpr fun hp => ?_
    obtain ⟨n, order⟩ := d.order
    obtain ⟨map, x, eq, r⟩ := d.cover n hp
    filter_upwards [eq, r.certified (d.extra _ _ _ _) order] with i h s
    rw [← h]
    exact s
  have huge : Ev (d.l.early + 10 < d.z.R) := by
    ugrow [depth_large d.z, d.z.positive]
  filter_upwards [k, huge] with i h r
  exact ⟨h, fun p t e => d.entry (by unfold Place.T; linarith [t.1]) e d.f⟩

end Flight

/-! ### Strong regime on bounded retarded times -/

lemma Conic.comparison [ScriAPI] (l : Conic e) (firm : Firm e.m e.k e.ρ e.f)
    {x₀ : V 4} {c : V 4 → V 4} (hy : e.Nbh y) (hc : c x₀ ∈ e.arcs)
    (j : NearJet e.n (e.l.view ∘ e.p) c y x₀) :
    NearJet e.n (e.Xmap ∘ e.p) (e.m.line.pos ∘ c) y x₀ := by
  have n : NearJet e.n e.cal.state e.m.line.state (e.l.view (e.p y)) (c x₀) := by
    have h := e.curve (l.c.close hy)
    refine NearJet.of_jnorm_sub j.near
      (h.cost.cd.mono fun hd => hd.of_le e.low)
      ((e.pad.margin hc).cd.of_le e.low) ?_
    exact near_zero_iff.mpr (h.firm firm e.n e.low)
  have zero : NearJet e.n l.patch.run (fun _ => 0) y x₀ := by
    have k := l.cost_patch.jet hy
    refine NearJet.of_jnorm j.point k.cd (near_zero_iff.mpr ?_)
    ugrow [k.bound, amount_small (e := e)]
  exact ((j.andThen n.fst).add zero).congr
    ((l.plot.read_germ hy).mono fun h => h.symm)
    (Eventually.of_forall fun _ => add_zero _)

namespace Mark
omit [CurveAPI]

def view (x : V 4) := tx (x 0)⁻¹ (angle x)

lemma cd_view {x : V 4} {k : ℕ∞ω} (hs : sp x ≠ 0) (ht : 0 < x 0) :
    ContDiffAt ℝ k view x :=
  ((contDiff_apply ℝ ℝ 0).contDiffAt.inv ht.ne').tx (Panel.cd_angle hs)

/-- Marker reset in normalized panel (`r` = inverse exit depth). -/
def reset (l : Sleeve) (r : ℝ) (q : V 4) :=
  tx (q 0 - l.early + 1) ((2 - r * q 0) • angle q)

lemma reset_sp (l : Sleeve) (q) : sp (reset l 0 q) = (2 : ℝ) • angle q := by
  simp [reset]

lemma view_reset (l : Sleeve) (q) :
    view (reset l 0 q) = tx (l.tick (q 0)) (angle q) := by
  rw [view, angle, reset_sp]
  congr 1
  exact (dir_smul (by norm_num) _).trans (dir_dir _)

lemma track_view (m : Model) {q} (h : sp q ≠ 0) :
    m.line.pos (view (reset m.sl 0 q)) = m.track q := by
  rw [view_reset, Model.track, angle, dir, ← stretch_tx]
  exact m.pos_stretch (inv_pos.mpr (rad_pos_iff.mpr h)) _

lemma into_reset (l : Sleeve) {R : ℝ} (hr : R ≠ 0)
    {q} (h : sp q ≠ 0) (ht : q 0 < 2 * R) :
    Panel.into l R 1 (reset l R⁻¹ q) = pierAt R q := by
  have eq : R * (2 - R⁻¹ * q 0) = 2 * R - q 0 := by field_simp
  simp only [reset, Panel.into, sp_tx, tx_zero, smul_smul, eq, rad_smul,
    angle, rad_dir h, abs_of_pos (sub_pos.mpr ht), pierAt]
  congr 1; ring

lemma reset_tends (l : Sleeve) (z : Depth) (k : ℕ∞ω) {q} (h : sp q ≠ 0) :
    TendsCAt k uf (fun i => reset l (@z.R i)⁻¹) (reset l 0) q := by
  have inv : Near (𝓝 0) z.R⁻¹ := near_zero_iff.mpr (by ugrow [depth_large z])
  have x : TendsCAt k uf (fun _ q => q 0) (fun q => q 0) q :=
    (contDiff_apply ℝ ℝ 0).contDiffAt.tendsCAt
  have w := ((tendsCAt_fixed (c := (2 : ℝ))).sub ((tendsCAt_const inv.tendsto).mul x)).smul
    (Panel.cd_angle h).tendsCAt
  exact ((((x.sub (tendsCAt_fixed (c := l.early))).add (tendsCAt_fixed (c := (1 : ℝ)))).prodMk
    w).clm (txCLE 3).toContinuousLinearMap)

end Mark

namespace Flight
open Ultra.NearJet.Extensions
open Mark
variable (d : Flight)

def unitEnv (n : d.rank) (x : V 4) : Env :=
  ⟨d.m, d.k, d.ρ, d.δ, d.z, d.f, d.blend, d.pad, Panel.into d.l d.z.R 1, x, 1,
    Eventually.of_forall fun _ => zero_lt_one, .rfl, by ugrow [depth_large d.z],
    n, d.room n⟩

variable [ScriAPI]

lemma panel_tends (firm : Firm d.m d.k d.ρ d.f) {x : V 4}
    (hs : sp x ≠ 0) (ht : 0 < x 0) (hc : view x ∈ d.m.Arcs d.δ) :
    TendsCAt d.j uf (fun i => @d.X i ∘ Panel.into d.l (@d.z.R i) 1)
      (d.m.line.pos ∘ view) x := by
  have lt : d.j ≤ ∞ := le_self_add.trans (d.low.trans d.blend.valid.high)
  refine TendsCAt.of_forall_nat lt fun n le => ?_
  let e := d.unitEnv ⟨n, le⟩ x
  have eq : Ev (e.l.view ∘ e.p = view) :=
    d.z.positive.mono fun h => funext fun y => by
      change d.l.view (Panel.into d.l d.z.R 1 y) = _
      rw [Panel.view_into _ h, one_mul]
      rfl
  have near : Near (𝓝 (view x)) (e.l.view (e.p e.x)) :=
    tendsto_const_nhds.congr' (eq.mono fun h => (congrFun h x).symm)
  have l : Conic e := by
    refine conic (Eventually.of_forall fun _ => rfl) ⟨x, ht, hs, tendsto_const_nhds⟩
      (depth_large d.z) (close_iff_near.mpr ⟨_, hc, near⟩) ?_
    intro h
    change (1 ≺ 1) at h
    exfalso; ugrow [h]
  refine TendsCAt.of_nearJet fun y hy => l.comparison firm ?_ hc ?_
  · exact (show ‖y - x‖ ≺ 1 from by
      simpa only [near_nhds_iff, dist_eq_norm] using hy)
  exact ((cd_view hs ht).nearJet hy).congr
    (eq.mono fun h => Eventually.of_forall (congrFun h.symm)) .rfl

lemma tends [CoastAPI] (firm : Firm d.m d.k d.ρ d.f) :
    PierTends d.m d.j d.a d.z d.X := by
  intro q hs strip
  let x := reset d.l 0 q
  have ang : angle q ≠ 0 := rad_pos_iff.mp (by rw [angle, rad_dir hs]; exact zero_lt_one)
  have hx : sp x ≠ 0 := by
    rw [reset_sp]
    exact smul_ne_zero (by norm_num) ang
  have tx : 0 < x 0 := by change 0 < q 0 - d.l.early + 1; linarith [strip.1, d.small]
  have hc : view x ∈ d.m.Arcs d.δ := by
    rw [view_reset]
    exact d.coast.strip_arcs ang ((d.m.strip_dir ..).mpr strip) d.pos.le d.half
      (by linarith [d.gap, d.pad.pos])
  have nz : ∀ᶠ q in 𝓝 q, sp q ≠ 0 := continuous_sp.continuousAt.eventually_ne hs
  refine ((reset_tends d.l d.z d.j hs).andThen (d.panel_tends firm hx tx hc)).congr ?_
    (nz.mono fun _ h => track_view d.m h)
  have high : Ev (q 0 + 1 < 2 * d.z.R) := by ugrow [d.z.positive, depth_large d.z]
  have low : ∀ᶠ p in 𝓝 q, p 0 < q 0 + 1 :=
    (continuous_apply 0).continuousAt.eventually (gt_mem_nhds (lt_add_one (q 0)))
  filter_upwards [tendsto_snd.eventually low, tendsto_snd.eventually nz,
    tendsto_fst.eventually high, tendsto_fst.eventually d.z.positive] with z t n r pos
  exact congrArg (@d.X z.1) (into_reset d.l pos.ne' n (lt_trans t r))

end Flight

end

public theorem makePilot [CurveAPI] [ScriAPI] [CoastAPI] [AngularAPI] : PilotAPI where
  works := by
    refine ⟨chart, ?_⟩
    intro m k ρ z f j δ blend pad low _
    let d : Flight := ⟨m, k, j, ρ, δ, z, f, blend, pad, low⟩
    exact
      { pier := { ok := d.ok, bounded := fun _ => d.bounded, late := fun _ => d.late }
        tends := d.tends, varies := d.varies, score := fun _ => d.score }

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Exit.Pilot.makePilot

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.Pilot
