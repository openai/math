module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.APIPrimerBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.March
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNearJet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.CartanBridgeAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UltraMove
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.APIHits

/-!
# Compactified calibration curves

The analytic part of calibration (`CurveAPI` for ADd2 and ADS aexit).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.Curve

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open SmoothBranching.Extensions Ultra.Extensions
open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow

open Ultra _root_.Filter _root_.Set Cartan Ultra.March Billing
open scoped _root_.Matrix Matrix.Norms.Elementwise _root_.ContDiff Topology
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

section Tracking

/-!
## Tracking: C⁰ stability of compact calibration curves

Track the full perturbed state across the vertices and endpoints. First get
zeroth order stability, by continuation in a tube around the *standard*
calibration curves. There is no useful bound yet on derivatives of the
perturbed connection. Then we also have tangential (tick) derivative tracking,
and can exploit that, unlike the full frame, part of the algebra of these
curves is exact under perturbation.
-/

structure Journey (m : Model) (k : ℕ∞ω) (ρ δ : ℝ) (z : Depth)
    (f : Hy Rig) (c : Hy (V 4)) (c₀ : V 4) : Prop where
  blend : Blend m k ρ z f
  pad : m.Pad k ρ δ
  coast : m.Coast k
  arc : c₀ ∈ m.Arcs δ
  near : Near (𝓝 c₀) c

section
variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
variable {x y : Hy E} {x₀ : E}

lemma close (hx : Near (𝓝 x₀) x) (hy : Near (𝓝 x₀) y) : ‖x - y‖ ≺ 1 := by
  apply near_zero_iff.mp
  simpa only [sub_self, norm_zero] using (hx.sub hy).norm

lemma near_close (hx : Near (𝓝 x₀) x) (hy : ‖y - x‖ ≺ 1) : Near (𝓝 x₀) y := by
  apply hx.trans_dist
  exact (near_zero_iff.mpr hy).congr (.of_forall (by intro; rw [dist_comm, dist_eq_norm]))

lemma limd (hx : Near (𝓝 x₀) x) : ‖x‖ ≲ 1 := by
  obtain ⟨C, hp, hb⟩ := hx.bounded
  exact ⟨C, hp, hb.mono fun h => by simpa only [abs_norm, abs_one, mul_one] using h.le⟩

lemma limr {a : Hy ℝ} {a₀ : ℝ} (ha : Near (𝓝 a₀) a) : a ≲ 1 := by
  simpa only [Bound, Real.norm_eq_abs, abs_abs] using limd ha

lemma lip [NormedSpace ℝ E] [NormedSpace ℝ F] {g : E → F} (hg : ContDiffAt ℝ 1 g x₀)
    (hx : Near (𝓝 x₀) x) (hy : Near (𝓝 x₀) y) : ‖g x - g y‖ ≲ ‖x - y‖ := by
  obtain ⟨K, S, hS, gl⟩ := hg.exists_lipschitzOnWith
  have hl := ((hx.mem hS).and (hy.mem hS)).mono fun h => gl.norm_sub_le h.1 h.2
  ugrow [hl]

end

def readout (s : Fiber × ℝ × V 6) := velocity s.1 s.2.1 s.2.2
def slots (f : Rig) (y : State) := (f.B y.1, y.2)

lemma readout_cd {k : ℕ∞ω} {f : Rig} {y : State} (hy : f.Regular k y.1) (hne : y.2.1 ≠ 0) :
    ContDiffAt ℝ ω readout (slots f y) :=
  cd_velocity contDiffAt_id.fst contDiffAt_id.snd.fst contDiffAt_id.snd.snd
    hy.det_coframe_B hne

lemma stop_near {t b : Hy ℝ} {b₀ : ℝ} (hb : Near (𝓝 b₀) b) (ht : Stop 1 b t) :
    ∃ t₀ ∈ uIcc 1 b₀, Near (𝓝 t₀) t := by
  have hl := (Near.const 1).min hb
  have hu := (Near.const 1).max hb
  obtain ⟨L, hL⟩ := exists_lt (min 1 b₀)
  obtain ⟨U, hU⟩ := exists_gt (max 1 b₀)
  have mem : Ev (t ∈ Icc L U) := by
    filter_upwards [ht, (Near.const L).ev_lt hl hL, hu.ev_lt (.const _) hU]
      with _ h l u using ⟨l.le.trans h.1, h.2.trans u.le⟩
  obtain ⟨t₀, -, hn⟩ := isCompact_Icc.exists_near mem
  exact ⟨t₀, ⟨hl.le hn ht.left, hn.le hu ht.right⟩, hn⟩

namespace Journey
variable {z : Depth} {m : Model} {k : ℕ∞ω} {ρ δ : ℝ} {f : Hy Rig}
variable {c : Hy (V 4)} {c₀ : V 4} {s t : Hy ℝ} {p : Hy (V 4)}
variable (h : Journey m k ρ δ z f c c₀)
include h

lemma angle : Near (𝓝 (sp c₀)) (sp c) :=
  h.near.map_nhds continuous_sp.continuousAt

lemma seg (ht : Stop 1 (c 0) t) :
    ∃ c₁, Journey m k ρ δ z f (tx t (sp c)) c₁ := by
  obtain ⟨t₀, h₀, hn⟩ := stop_near (h.near.apply 0) ht
  rw [uIcc_comm] at h₀
  exact ⟨_, { h with
    arc := h.coast.arcs_seg h.pad.pos h.arc h₀
    near := (hn.prodMk h.angle).map_nhds (continuous_fst.tx continuous_snd).continuousAt }⟩

lemma low : 1 ≤ k := h.blend.valid.low_one

lemma ev_arc : Ev (c ∈ m.Arcs δ) := h.near.open (h.coast.isOpen_arcs δ) h.arc

lemma margin : m.Margin k c₀ := h.pad.margin h.arc

lemma wheel₀ : Ev (m.f.Wheel m.sl k c) :=
  h.ev_arc.mono fun hc => h.pad.wheel h.blend.valid h.coast hc

lemma room' (hp : Near (𝓝 (m.line.pos c₀)) p) : Ev (p ∈ interior (m.Room ρ)) :=
  hp.open isOpen_interior (h.pad.mem h.arc)

lemma room (hp : Near (𝓝 (m.line.pos c₀)) p) : Ev (p ∈ m.Room ρ) :=
  (h.room' hp).mono fun hm => interior_subset hm

lemma regular (hp : Near (𝓝 (m.line.pos c₀)) p) : Ev (f.Regular k p) :=
  (h.blend.regular p (h.room hp)).mono fun he => he.self_of_nhds

lemma state₀ : Near (𝓝 (m.line.state c₀)) (m.line.state c) :=
  h.near.map_nhds h.margin.cd.continuousAt

lemma I (hp : Near (𝓝 (m.line.pos c₀)) p) :
    Near (𝓝 (m.line.I m.f c₀)) (f.I p) :=
  near_close (hp.map_nhds h.margin.field.cd_I.continuousAt) (h.blend.near_I p (h.room hp))

lemma B (hp : Near (𝓝 (m.line.pos c₀)) p) :
    Near (𝓝 (m.f.B (m.line.pos c₀))) (f.B p) :=
  near_close (hp.map_nhds h.margin.field.cd_B.continuousAt) (h.blend.near_B p (h.room hp))

variable {y : Hy State}

lemma input (hy : Near (𝓝 (m.line.state c₀)) y) :
    Near (𝓝 (slots m.f (m.line.state c₀))) (slots f y) :=
  (h.B hy.fst).prodMk hy.snd

lemma lam (hy : Near (𝓝 (m.line.state c₀)) y) : Ev (y.2.1 ≠ 0) :=
  hy.snd.fst.ev_ne (.const _) h.margin.lam.ne'

lemma cdV : ContDiffAt ℝ ω readout (slots m.f (m.line.state c₀)) :=
  readout_cd h.margin.field.toRegular h.margin.lam.ne'

/-! ## Velocity comparison

The standard readout is locally Lipschitz, as is B of the reference.
So there's a uniform infinitesimal slack plus cost of displacing the state
from the reference curve; this argument doesn't try to use convergence of
derivatives of the mild connection.
-/

private def slack (m : Model) (ρ : ℝ) (f : Rig) (d : ℝ) : Prop :=
  ∀ p ∈ m.Room ρ, ‖f.I p - m.f.I p‖ ≤ d ∧ ‖f.B p - m.f.B p‖ ≤ d

private lemma slack_exists : ∃ d : Hy ℝ, d ≺ 1 ∧ Ev (slack m ρ f d) := by
  let q (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  have e (n : ℕ) : Ev (slack m ρ f (q n)) := by
    have hq : 0 < q n := by unfold q; positivity
    refine ev_forall.mpr fun p => ev_imp.mpr fun hp => Ev.and ?_ ?_
    · exact ((near_zero_iff.mpr (h.blend.near_I p hp)).ev_lt (.const _) hq).mono fun e => e.le
    · exact ((near_zero_iff.mpr (h.blend.near_B p hp)).ev_lt (.const _) hq).mono fun e => e.le
  obtain ⟨N, hn, he⟩ := overspill (fun n => slack m ρ f (q n)) e
  exact ⟨_, near_zero_iff.mp (hn.map tendsto_one_div_add_atTop_nhds_zero_nat), he⟩

private lemma speed {d : Hy ℝ} (e : Ev (slack m ρ f d)) (hc : ‖y - m.line.state c‖ ≺ 1) :
    Ev (ContDiffAt ℝ 1 f.rhs y) ∧
    ‖f.rhs y - m.f.rhs (m.line.state c)‖ ≲ ‖y - m.line.state c‖ + |d| := by
  have hy := near_close h.state₀ hc
  refine ⟨((h.regular hy.fst).and (h.lam hy)).mono fun a => (a.1.cd_rhs a.2).of_le h.low, ?_⟩
  have in₀ := (h.state₀.fst.map_nhds h.margin.field.cd_B.continuousAt).prodMk h.state₀.snd
  apply (lip (h.cdV.of_le le_top) (h.input hy) in₀).trans
  have lb := lip (h.margin.field.cd_B.of_le h.low) hy.fst h.state₀.fst
  have slack' := (e.and (h.room hy.fst)).mono fun a => (a.1 _ a.2).2
  have tri := triangle (f.B y.1) (m.f.B y.1) (m.f.B (m.line.state c).1)
  have hp : Ev (‖y.1 - (m.line.state c).1‖ ≤ ‖y - m.line.state c‖) :=
    .of_forall (le_max_left ..)
  have cmp : Ev (‖slots f y - (m.f.B (m.line.state c).1, (m.line.state c).2)‖ ≤
      ‖f.B y.1 - m.f.B (m.line.state c).1‖ + ‖y - m.line.state c‖) :=
    .of_forall (max_le (le_add_of_nonneg_right (norm_nonneg _))
      ((le_max_right ..).trans (le_add_of_nonneg_left (norm_nonneg _))))
  ugrow [lb, slack', tri, hp, cmp]

lemma rim : Ev (m.sl.rim (sp c) ∈ m.sl.Collar δ) :=
  h.ev_arc.mono fun hc => m.sl.rim_mem_collar hc.1 h.pad.pos

lemma rim_mem : Ev (m.sl.map (m.sl.rim (sp c)) ∈ m.Room ρ) :=
  h.rim.mono fun hr => interior_subset (h.pad.sleeve hr).1

private lemma initial {d : Hy ℝ} (e : Ev (slack m ρ f d)) :
    ‖f.start m.sl (sp c) - m.line.state (tx 1 (sp c))‖ ≲ d := by
  have step : Ev (‖f.start m.sl (sp c) - m.line.state (tx 1 (sp c))‖ ≤ d) := by
    filter_upwards [e, h.rim_mem] with _ he hm
    have hi := (he _ hm).1
    have hpos := (norm_nonneg _).trans hi
    rw [Model.line, Rig.state_tx, Evolution.flow_self]
    simp only [Rig.start, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero,
      sub_sub_sub_cancel_left, max_le_iff]
    exact ⟨hpos, hpos, (norm_sub_rev ..).trans_le hi⟩
  ugrow [step]

private lemma guide : Route 1 (c 0) (fun t => m.line.state (tx t (sp c)))
    (fun t => m.f.rhs (m.line.state (tx t (sp c)))) := by
  intro t ht
  obtain ⟨_, g⟩ := h.seg ht
  exact g.wheel₀.mono fun hw =>
    (hasDerivAt_tx_left hw.diff).congr_deriv hw.pd_state

def system (f : Rig) (p : ℝ × State) := f.rhs p.2

lemma duration : c 0 - 1 ≲ 1 := limr ((h.near.apply 0).sub (.const _))

lemma track : Ev (f.Lives m.sl c) ∧ ‖(f.cal m.sl).state c - m.line.state c‖ ≺ 1 := by
  obtain ⟨d, hd, e⟩ := h.slack_exists
  obtain ⟨life, follow⟩ := h.guide.follow (W := system f) hd (h.initial e) (by
    intro t y ht hy
    obtain ⟨_, g⟩ := h.seg ht
    obtain ⟨reg, bound⟩ := g.speed e hy
    refine ⟨reg.mono (fun hw => hw.comp (f := Prod.snd) (t, y) contDiffAt_id.snd), ?_⟩
    change |c 0 - 1| * ‖f.rhs y - _‖ ≲ _
    ugrow [bound, h.duration])
  refine ⟨life, ?_⟩
  have e := follow _ stop_right
  simp only [tx_sp] at e
  exact e.trans_strict hd

lemma state : Near (𝓝 (m.line.state c₀)) ((f.cal m.sl).state c) :=
  near_close h.state₀ h.track.2

lemma pos : Near (𝓝 (m.line.pos c₀)) ((f.cal m.sl).pos c) := h.state.fst

lemma wheel : Ev (f.Wheel m.sl k c) := by
  have through : Ev (∀ t ∈ uIcc 1 (c 0),
      (f.cal m.sl).lam (tx t (sp c)) ≠ 0 ∧ f.Regular k ((f.cal m.sl).pos (tx t (sp c)))) := by
    refine ev_forall.mpr fun t => ev_imp.mpr fun ht => ?_
    obtain ⟨_, g⟩ := h.seg ht
    exact (g.lam g.state).and (g.regular g.pos)
  filter_upwards [h.track.1, through, h.blend.sleeve, h.ev_arc] with _ live reg sl hc
  obtain ⟨g, -, seed⟩ := sl _ (m.sl.rim_mem_collar hc.1 h.blend.pos)
  exact ⟨h.low, h.blend.valid.high, hc.1, g,
    (seed (m.sl.zed_rim hc.1)).self_of_nhds, live, reg⟩

lemma rhs_lim : Near (𝓝 (m.f.rhs (m.line.state c₀)))
    (f.rhs ((f.cal m.sl).state c)) :=
  (h.input h.state).map_nhds h.cdV.continuousAt

lemma rhs₀_lim : Near (𝓝 (m.f.rhs (m.line.state c₀))) (m.f.rhs (m.line.state c)) :=
  h.state₀.map_nhds ((h.margin.field.cd_rhs (z := m.line.state c₀)
    h.margin.lam.ne').continuousAt)

lemma near_d : ‖pd 0 (f.cal m.sl).state c - pd 0 m.line.state c‖ ≺ 1 :=
  close (h.rhs_lim.congr (h.wheel.mono fun w => w.pd_state.symm))
    (h.rhs₀_lim.congr (h.wheel₀.mono fun w => w.pd_state.symm))

lemma tick_pos : Near (𝓝 (m.f.rhs (m.line.state c₀)).1) (pd 0 (f.cal m.sl).pos c) :=
  h.rhs_lim.fst.congr (h.wheel.mono fun w => congrArg Prod.fst w.velocity_eq)

lemma tick_pos₀ : Near (𝓝 (m.f.rhs (m.line.state c₀)).1) (pd 0 m.line.pos c) :=
  h.rhs₀_lim.fst.congr (h.wheel₀.mono fun w => congrArg Prod.fst w.velocity_eq)

lemma i_lim : Near (𝓝 (m.line.I m.f c₀)) ((f.cal m.sl).I f c) :=
  h.I h.pos

lemma nonzero : m.line.I m.f c₀ ≠ 0 := h.margin.i_ne h.low

lemma lace : Ev ((f.cal m.sl).Regular f k c) :=
  (h.wheel.and (h.i_lim.ev_ne (.const _) h.nonzero)).mono fun p =>
    ⟨p.1.hx, p.1.cd, p.1.field, p.2⟩

lemma i_ne : 1 ≲ ‖(f.cal m.sl).I f c‖ := by
  obtain ⟨a, ha, ha'⟩ := exists_between (norm_pos_iff.mpr h.nonzero)
  have he := (Near.const a).ev_lt h.i_lim.norm ha'
  ugrow [ha, he]

end Journey
end Tracking

section Convergence

/-!
## Convergence: Smooth convergence test

Used twice. We have ordinary smooth dependence on the data through the
available order at any wheel, provided the data themselves converge with
derivatives along the actual trajectory (and I does not vanish when using
the frame).
-/

structure Test {ι : Type*} (k : ℕ∞ω) (l : Filter ι) (F : ι → Rig) (f : Rig)
    (s : Sleeve) (c : V 4) : Prop where
  wheel : f.Wheel s k c
  ne : (f.cal s).I f c ≠ 0
  through (t) (ht : t ∈ uIcc 1 (c 0)) :
    let p := (f.cal s).pos (tx t (sp c))
    TendsCAt k l (fun i => (F i).raw) f.raw p ∧ TendsCAt k l (fun i => (F i).B) f.B p

namespace Test

variable {ι : Type*} {k j : ℕ∞ω} {l : Filter ι} {F : ι → Rig} {f : Rig}
variable {s : Sleeve} {c : V 4}

section
variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]

lemma stuck (x : G) : TendsCAt k l (fun _ _ => x) (fun _ => x) c :=
  contDiffAt_const.tendsCAt

@[elab_without_expected_type]
lemma deriv {g : ι → V 4 → G} {g₀ : V 4 → G}
    (e : TendsCAt k l g g₀ c) (low : j + 1 ≤ k) (d : Fin 4) :
    TendsCAt j l (fun i => pd d (g i)) (pd d g₀) c :=
  (e.fderiv_right low).clm_apply (stuck (Pi.single d 1))

variable {g v : ι → V 4 → V 6} {g₀ v₀ : V 4 → V 6}

@[elab_without_expected_type]
lemma paired (e : TendsCAt k l g g₀ c) (t : TendsCAt k l v v₀ c) :
    TendsCAt k l (fun i x => Cartan.pair (g i x) (v i x))
      (fun x => Cartan.pair (g₀ x) (v₀ x)) c :=
  (e.prodMk t).post (cd_pair contDiffAt_id.fst contDiffAt_id.snd)

@[elab_without_expected_type]
lemma cov {A : ι → Conn} {A₀ : Conn}
    (a : TendsCAt j l A A₀ c) (t : TendsCAt k l v v₀ c) (low : j + 1 ≤ k) (d : Fin 4) :
    TendsCAt j l (fun i x => D (A i) (v i) x d) (fun x => D A₀ v₀ x d) c :=
  (deriv t low d).add (((a.apply d).prodMk (t.of_le (le_self_add.trans low))).post
    (contDiffAt_id.fst.matrix_mulVec contDiffAt_id.snd))

end

variable (h : Test k l F f s c)
include h

lemma kick : TendsCAt k l (fun i d => (F i).start s (sp d)) (fun d => f.start s (sp d)) c := by
  have tr := (s.cd_rim h.wheel.hx).tendsCAt (n := k) (l := l)
  have rim := contDiff_sp.contDiffAt.tendsCAt.andThen tr
  have tp := rim.post h.wheel.gauge.cd_map
  have tq := rim.post h.wheel.gauge.cd_factor
  have raw := (h.through 1 left_mem_uIcc).1
  rw [Rig.pos_one] at raw
  exact tp.prodMk (tq.prodMk ((tq.smul (stuck X)).sub
    ((tp.andThen raw).fst.clm CEFE.Tcr.vecCL)))

open Journey (system)

lemma rhs (t) (ht : t ∈ uIcc 1 (c 0)) : TendsCAt k l (fun i => system (F i)) (system f)
    (t, f.evo.flow 1 (f.start s (sp c)) t) := by
  rw [← Rig.state_tx]
  have y := (contDiffAt_id.tendsCAt (n := k) (l := l)
    (x := (t, (f.cal s).state (tx t (sp c))))).snd
  have u := h.wheel.seg ht
  have cd := readout_cd (y := (f.cal s).state (tx t (sp c))) u.field u.lam
  exact ((y.fst.andThen (h.through t ht).2).prodMk y.snd).post (cd.of_le le_top)

lemma state : TendsCAt k l (fun i => ((F i).cal s).state) (f.cal s).state c := by
  have tv := (f.good.tendsCAt_flowMap (D := f.evo.domain) (v := system f)
    (w := fun i => system (F i))
    (D' := fun i => (F i).evo.domain) h.wheel.lives (.of_forall fun i => (F i).good)
    h.wheel.low (h.wheel.high.trans_lt (WithTop.coe_lt_top _)).ne
    (fun t ht => (h.rhs t ht).eventually_contDiffAt h.wheel.low (by decide)) h.rhs).1
  exact ((stuck (1 : ℝ)).prodMk (h.kick.prodMk (contDiffAt_id.tendsCAt.apply 0))).andThen tv

lemma pos : TendsCAt k l (fun i => ((F i).cal s).pos) (f.cal s).pos c := h.state.fst
lemma vel : TendsCAt k l (fun i => ((F i).cal s).vel) (f.cal s).vel c := h.state.snd.snd

lemma raw : TendsCAt k l (fun i x => (F i).raw (((F i).cal s).pos x))
    (fun x => f.raw ((f.cal s).pos x)) c := by
  have t := (h.through _ right_mem_uIcc).1
  rw [tx_sp] at t
  exact h.pos.andThen t

lemma I : TendsCAt k l (fun i => ((F i).cal s).I (F i)) ((f.cal s).I f) c :=
  h.raw.fst.clm CEFE.Tcr.vecCL

lemma pulled (lo : j + 1 ≤ k) :
    TendsCAt j l (fun i => ((F i).cal s).A (F i)) ((f.cal s).A f) c :=
  .pi fun a => .sum (s := Finset.univ) fun d _ =>
    ((deriv h.pos lo a).apply d).smul
      ((((h.raw.of_le (le_self_add.trans lo)).snd.fst.apply d).clm CEFE.TAlg.matCL))

lemma angular (lo : j + 1 ≤ k) (a) :
    TendsCAt j l (fun i x => ((F i).cal s).E (F i) x a) (fun x => (f.cal s).E f x a) c :=
  cov (h.pulled lo) h.vel lo a.succ

lemma frame (lo : j + 2 ≤ k) :
    TendsCAt j l (fun i => ((F i).cal s).frame (F i)) ((f.cal s).frame f) c := by
  have lo' : j + 1 + 1 ≤ k := by rw [add_assoc]; exact lo
  have ll : j + 1 ≤ k := le_self_add.trans lo'
  have ee := h.angular ll
  have x := contDiff_sp.contDiffAt.tendsCAt (x := c) (l := l) (n := j)
  have r := x.post contDiff_sq_rad.contDiffAt
  have sc := x.post (cd_screen h.wheel.hx)
  have jj (a b) : TendsCAt j l (fun i d => ((F i).cal s).J (F i) d a b)
      (fun d => (f.cal s).J f d a b) c := by
    have der := cov (h.pulled ll) (h.angular lo' b) le_rfl a.succ
    exact ((r.smul der).add ((x.apply a).smul (ee b))).add ((x.apply b).smul (ee a))
  have nj : TendsCAt j l (fun i => ((F i).cal s).N (F i)) ((f.cal s).N f) c :=
    (stuck (-(1 / 2 : ℝ))).smul (.sum (s := Finset.univ) fun a _ => jj a a)
  have v := h.vel.of_le (le_self_add.trans lo)
  have ij := h.I.of_le (le_self_add.trans lo)
  have ne : (f.cal s).I f c ⬝ᵥ (f.cal s).I f c ≠ 0 := by
    rw [← rad_sq]
    exact pow_ne_zero _ (rad_pos_iff.mpr h.ne).ne'
  have lj : TendsCAt j l (fun i => ((F i).cal s).L (F i)) ((f.cal s).L f) c := by
    have w := ij.post (((contDiffAt_id.dotProduct contDiffAt_id).inv ne).smul
      ((contDiffAt_const (c := tau)).matrix_mulVec contDiffAt_id))
    have zn := r.smul (.sum (s := Finset.univ) fun i _ => (paired w (ee i)).smul (ee i))
    have zz := ((w.sub ((paired w v).smul (nj.sub v))).sub ((paired w nj).smul v)).sub zn
    exact zz.sub (((paired zz zz).post (contDiffAt_id.div_const 2)).smul ij)
  have tf (a b) := (jj a b).add (((sc.apply a).apply b).smul nj)
  refine ij.prodMk (.prodMk (.pi ee) (.prodMk nj (.prodMk lj (.prodMk ?_ ?_))))
  · exact .pi fun a => .pi fun b => paired nj (tf a b)
  · exact .pi fun a => .pi fun b => paired lj (tf a b)

end Test

section
variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {k : ℕ∞ω} {u : Hy (V 4 → G)} {u₀ : V 4 → G} {x₀ : V 4}

lemma test_of_close (hi : k ≤ ∞) (cd : ContDiffAt ℝ k u₀ x₀)
    (h : ∀ x : Hy (V 4), Near (𝓝 x₀) x → Ev (ContDiffAt ℝ k u x) ∧ CloseJet k u u₀ x) :
    TendsCAt k uf @u u₀ x₀ := by
  have fin (n : ℕ) (lo : (n : ℕ∞ω) ≤ k) : TendsCAt n uf @u u₀ x₀ :=
    .of_nearJet fun x hn =>
      .of_jnorm_sub hn ((h x hn).1.mono (fun e => e.of_le lo)) (cd.of_le lo)
        (near_zero_iff.mpr ((h x hn).2 n lo))
  match k with
  | ⊤ => exact ((WithTop.coe_lt_top _).not_ge hi).elim
  | (some ⊤) => exact .infty fun n => fin n (WithTop.coe_le_coe.mpr le_top)
  | (some (some n)) => exact fin n le_rfl

lemma close_of_test {x : Hy (V 4)} (hn : Near (𝓝 x₀) x)
    (t : TendsCAt k uf @u u₀ x₀) : CloseJet k u u₀ x :=
  fun _ lo => near_zero_iff.mp ((t.of_le lo).nearJet hn).jnorm_sub

end

namespace Journey
variable {z : Depth} {m : Model} {k : ℕ∞ω} {ρ δ : ℝ} {f : Hy Rig}
variable {c : Hy (V 4)} {c₀ : V 4} {s t : Hy ℝ} {p : Hy (V 4)}
variable (h : Journey m k ρ δ z f c c₀)
include h

/-- The Firm upgrade: convergence on every position halo gives the ordinary
local smooth convergence test for the ultrafilter. -/
lemma test (more : Firm m k ρ f) : Test k uf @f m.f m.sl c₀ where
  wheel := h.pad.wheel h.blend.valid h.coast h.arc
  ne := h.nonzero
  through t' ht := by
    rw [uIcc_comm] at ht
    let d := tx t' (sp c₀)
    have j : Journey m k ρ δ z f d d :=
      { h with arc := h.coast.arcs_seg h.pad.pos h.arc ht, near := .const _ }
    have field := j.margin.field
    have hi := h.blend.valid.high
    exact ⟨test_of_close hi field.cd_raw fun x hn =>
      ⟨(j.regular hn).mono (fun a => a.cd_raw), more.raw x (j.room hn)⟩,
      test_of_close hi field.cd_B fun x hn =>
        ⟨(j.regular hn).mono (fun a => a.cd_B), more.B x (j.room hn)⟩⟩

lemma firm (more : Firm m k ρ f) : CloseJet k (f.cal m.sl).state m.line.state c :=
  close_of_test h.near (h.test more).state

lemma firm_frame (more : Firm m k ρ f) {j : ℕ∞ω} (lo : j + 2 ≤ k) :
    CloseJet j ((f.cal m.sl).frame f) (m.line.frame m.f) c :=
  close_of_test h.near ((h.test more).frame lo)

omit h in
/-- Ordinary continuity in parameter families; here the *perturbed* rig
is the limit in the smooth convergence test. -/
lemma varies (j : Journey m ∞ ρ δ z f c c₀) :
    Ev (∀ {ι : Type} {l : Filter ι} {F : ι → Rig}, Varies m ρ l F f →
      CalVaries m.sl l F f c) := by
  have inside : Ev (∀ t' ∈ uIcc 1 (c 0), (f.cal m.sl).pos (tx t' (sp c)) ∈ m.Room ρ) := by
    refine ev_forall.mpr fun u => ev_imp.mpr fun hu => ?_
    obtain ⟨_, g⟩ := j.seg hu
    exact g.room g.pos
  filter_upwards [j.wheel, j.lace, inside] with _ w r e
  intro ι l F hv
  have a : Test ∞ l F f m.sl c :=
    ⟨w, r.i_ne, fun t' ht => hv _ (e t' ht)⟩
  exact ⟨a.state, a.frame (by decide)⟩

end Journey
end Convergence

section Receipt

/-!
## Receipt: Integrated charge for the calibration ODE

Thanks to the C⁰ comparison (and hence tick C¹ comparison), the perturbed
track is itself eligible for the L¹ bound on derivatives of B. Thus linearized
propagation has no cost at all, in either direction of travel, the key to
polynomial (instead of exponential) losses for higher derivatives.
-/

section Transport
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def debt (V : ℝ × E → E) (s : ℝ) (x : E) (t : ℝ) :=
  ‖fderiv ℝ V (t, (odeC V).flow s x t)‖

lemma slope_cont {V : ℝ × E → E} {s t : ℝ} {x : E} (hl : (odeC V).Lives s x t) :
    ContinuousOn (fun u => fderiv ℝ V (u, (odeC V).flow s x u)) (uIcc s t) := by
  intro u hu
  have g := odeC_good V
  have a := g.uIcc_life hl hu
  have e : ContDiffAt ℝ 1 V (u, _) := g.finish a
  exact ((e.continuousAt_fderiv one_ne_zero).comp (f := fun w => (w, (odeC V).flow s x w))
    (continuousAt_id.prodMk_nhds (g.continuousAt_flow a))).continuousWithinAt

lemma debt_rate {V : ℝ × E → E} {s t : ℝ} {x : E} (hl : (odeC V).Lives s x t) :
    Rate s t (debt V s x) := .norm (slope_cont hl)

lemma debt_le {V : ℝ × E → E} {s t : ℝ} {x : E} (hl : (odeC V).Lives s x t) :
    ‖(odeC V).stateDeriv s x t‖ ≤ Real.exp (charge s t (debt V s x)) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le fun v => ?_
  let A u := fderiv ℝ V (u, (odeC V).flow s x u)
  let F u := (odeC V).stateDeriv s x u v
  let F' u := A u (0, F u)
  have hd (u) (hu : u ∈ uIcc s t) : HasDerivAt F (F' u) u := by
    have g := odeC_good V
    have a := g.uIcc_life hl hu
    exact g.hasDerivAt_stateDeriv_apply' a (fun _ hw => g.finish (g.uIcc_life a hw)) _
  have hc : ContinuousOn F' (uIcc s t) :=
    (slope_cont hl).clm_apply (continuousOn_const.prodMk fun u hu =>
      (hd u hu).continuousAt.continuousWithinAt)
  have sol (u) (hu : u ∈ uIcc s t) : ‖F u‖ ≤ ‖v‖ + charge s u (fun w => ‖F' w‖) := by
    have sub := uIcc_subset_uIcc left_mem_uIcc hu
    have e : F s = v := by simp only [F, Evolution.stateDeriv_self]; rfl
    rw [← e, add_comm]
    exact (norm_le_norm_sub_add _ _).trans (add_le_add_left
      (norm_sub_le_charge (fun _ hw => hd _ (sub hw)) (hc.mono sub)) _)
  have hb := Billing.gronwall (h := fun u => ‖F u‖) hc.norm sol (debt_rate hl)
    (Rate.const s t (@le_refl ℝ _ 0)) (fun u _ => by
      rw [add_zero]
      refine ((A u).le_opNorm _).trans ?_
      rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
      exact le_rfl)
  rwa [charge_const, mul_zero, add_zero] at hb

lemma leg {V : Hy (ℝ × E → E)} {s t : Hy ℝ} {x : Hy E} (hl : Ev ((odeC V).Lives s x t))
    (hd : t - s ≲ 1) (hb : Bill Budget.base 1 s t (debt V s x)) (b : Budget) :
    Move.Leg b (odeC V).domain V s x t where
  good := .of_forall (odeC_good V)
  lives := hl
  duration := b.of_bound hd
  transport u w hu hw := by
    obtain ⟨K, _, hk⟩ := Budget.bound_base.mp (hb.part hu (stop_of_right hu hw)).bound
    refine b.of_bound ⟨Real.exp K, Real.exp_pos K, ?_⟩
    filter_upwards [hl, hu, stop_of_right hu hw, hk] with _ hl hu hw hk
    rw [abs_norm, abs_one, mul_one]
    rw [abs_one, mul_one] at hk
    have g := odeC_good V
    have e := g.uIcc_life hl hu
    refine (debt_le ((g.lives_flow e).mpr (g.uIcc_life hl hw))).trans (Real.exp_le_exp.mpr ?_)
    apply le_trans _ (le_trans (le_abs_self _) hk)
    exact le_of_eq (charge_congr fun v hv => by
      unfold debt
      rw [g.flow_flow e (g.uIcc_life hl (uIcc_subset_uIcc hu hw hv))])

end Transport

namespace Journey

/-- The Blend integrand along the curve. -/
def speedCost (f : Rig) (l : Sleeve) (x : V 3) (t : ℝ) :=
  let p := (f.cal l).pos (tx t x)
  ‖fderiv ℝ f.B p‖ + ‖f.A p‖

variable {z : Depth} {m : Model} {k : ℕ∞ω} {ρ δ : ℝ} {f : Hy Rig}
variable {c : Hy (V 4)} {c₀ : V 4} {s t : Hy ℝ} {p : Hy (V 4)}
variable (h : Journey m k ρ δ z f c c₀)
include h

lemma rate : Ev (Rate 1 (c 0) (speedCost f m.sl (sp c))) := by
  filter_upwards [h.wheel] with _ w
  refine ⟨?_, fun _ _ => add_nonneg (norm_nonneg _) (norm_nonneg _)⟩
  intro t ht
  have g := w.seg ht
  have hp : ContinuousAt (fun u => (f.cal m.sl).pos (tx u (sp c))) t :=
    g.diff_pos.continuousAt.comp (f := fun u => tx u (sp c)) (continuous_id.tx
      continuous_const).continuousAt
  apply ContinuousAt.continuousWithinAt
  exact (((g.field.cd_B.continuousAt_fderiv w.not_zero).tendsto.comp hp.tendsto).norm).add
    (g.field.cd_A.continuousAt.tendsto.comp hp.tendsto).norm

/-- On a fixed segment the actual curve qualifies as a shadow for the
standard-part Journey, even with an angle shift. -/
lemma tracks :
    Shadow m ρ c₀ (fun t => (f.cal m.sl).pos (tx t (sp c))) := by
  refine ⟨m.arcs_mono h.pad.lt.le h.arc, fun t ht => ?_⟩
  obtain ⟨t₀, h₀, hn⟩ := isCompact_uIcc.exists_near ht
  have j : Journey m k ρ δ z f (tx t (sp c)) (tx t₀ (sp c₀)) :=
    { h with
      arc := h.coast.arcs_seg h.pad.pos h.arc h₀
      near := (hn.prodMk h.angle).map_nhds (continuous_fst.tx continuous_snd).continuousAt }
  have j₀ : Journey m k ρ δ z f (tx t (sp c₀)) (tx t₀ (sp c₀)) :=
    { j with near := hn.map_nhds (continuous_id.tx continuous_const).continuousAt }
  refine ⟨(j.room j.pos).and ?_, close j.pos j₀.state₀.fst, close ?_ j₀.tick_pos₀⟩
  · exact j.wheel.mono fun w =>
      (w.cd.fst.of_le w.low).comp t (contDiffAt_id.tx contDiffAt_const)
  · exact j.tick_pos.congr (j.wheel.mono fun w => (hasDerivAt_tx_left w.diff_pos).deriv.symm)

lemma prolong : ∃ T : ℝ, tx T (sp c₀) ∈ m.Arcs δ ∧ Stop 1 T (c 0) := by
  have hn := h.near.apply 0
  have h₀ := h.arc.2
  rcases ev_or.mp (.of_forall (le_total (c 0) 1)) with q | q
  · obtain ⟨T, h₁, h₂⟩ := exists_between h₀.1
    refine ⟨_, Model.arcs_tx.mpr ⟨h.arc.1, h₁, h₂.trans h₀.2⟩, ?_⟩
    exact (q.and ((Near.const T).ev_lt hn h₂)).mono fun a =>
      ⟨min_le_of_right_le a.2.le, le_max_of_le_left a.1⟩
  · obtain ⟨T, h₁, h₂⟩ := exists_between h₀.2
    refine ⟨_, Model.arcs_tx.mpr ⟨h.arc.1, h₀.1.trans h₁, h₂⟩, ?_⟩
    exact (q.and (hn.ev_lt (.const T) h₁)).mono fun a =>
      ⟨min_le_of_left_le a.1, le_max_of_le_right a.2.le⟩

lemma bill : Bill Budget.base 1 1 (c 0) (speedCost f m.sl (sp c)) := by
  obtain ⟨T, hm, hs⟩ := h.prolong
  have j : Journey m k ρ δ z f (tx T (sp c)) (tx T (sp c₀)) :=
    { h with arc := hm, near := h.angle.map_nhds (continuous_const.tx continuous_id).continuousAt }
  refine Bill.first ?_ hs
  have cost := h.blend.along _ _ j.tracks
  have r := j.rate
  simp only [sp_tx, tx_zero] at cost r
  obtain ⟨K, hp, hb⟩ := cost
  refine ⟨r, Budget.bound_base.mpr ⟨K, hp, hb.mono fun he => ?_⟩⟩
  dsimp only
  rw [charge_comm]
  rcases le_total T 1 with lt | gt
  · rw [charge_of_le lt]; exact he
  · rw [charge_of_ge gt, abs_neg]; exact he

omit h in
private lemma split {g : Rig} {y : State} (hr : g.Regular k y.1)
    (hk : k ≠ 0) (hne : y.2.1 ≠ 0) (t : ℝ) :
    ‖fderiv ℝ (system g) (t, y)‖ ≤
      ‖fderiv ℝ readout (slots g y)‖ * (1 + ‖fderiv ℝ g.B y.1‖) := by
  have di := (hasFDerivAt_id (𝕜 := ℝ) (t, y)).snd
  have db := (hr.cd_B.differentiableAt hk).hasFDerivAt
  have ds := (db.comp (f := fun p : ℝ × State => p.2.1) (t, y) di.fst).prodMk di.snd
  have dr := ((readout_cd (y := y) hr hne).differentiableAt (by decide)).hasFDerivAt
  change ‖fderiv ℝ (readout ∘ fun p : ℝ × State => slots g p.2) _‖ ≤ _
  rw [(dr.comp (f := fun p : ℝ × State => slots g p.2) (t, y) ds).fderiv]
  refine (ContinuousLinearMap.opNorm_comp_le ..).trans (mul_le_mul_of_nonneg_left
    (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_) (norm_nonneg _))
  change max ‖fderiv ℝ g.B y.1 v.2.1‖ ‖v.2.2‖ ≤ _
  rw [add_mul, one_mul]
  refine max_le ((ContinuousLinearMap.le_opNorm ..).trans ?_) ?_
  · refine le_add_of_nonneg_of_le (norm_nonneg _) (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact le_max_of_le_right (le_max_left ..)
  · exact le_add_of_le_of_nonneg (le_max_of_le_right (le_max_right ..)) (by positivity)

lemma leg : Move.Leg z.cheap f.evo.domain (system f) 1 (f.start m.sl (sp c)) (c 0) := by
  apply Curve.leg h.track.1 h.duration
  have one : Bill Budget.base 1 1 (c 0) (fun _ => 1) :=
    .const (.of_forall zero_le_one) (Budget.bound_base.mpr (by simpa only [mul_one] using h.duration))
  refine (one.add h.bill).of_bound (h.track.1.mono fun hu => debt_rate hu) (fun t ht => ?_)
  obtain ⟨_, j⟩ := h.seg ht
  have d := limd ((j.input j.state).map_nhds (j.cdV.continuousAt_fderiv (by decide)))
  have e := j.wheel.mono fun w =>
    split (y := (f.cal m.sl).state (tx t (sp c))) w.field w.not_zero w.lam t
  apply Budget.bound_base.mpr
  change ‖fderiv ℝ (system f) (t, f.evo.flow 1 (f.start m.sl (sp c)) t)‖ ≲ _
  simp only [← Rig.state_tx, speedCost]
  simp only [Lace.state] at d e ⊢
  ugrow [e, d]

end Journey
end Receipt

section Costs

/-!
## Costs: Costs for the calibrated state and frame

`Journey.cost`: through every available order (standard), the state
map has cheap jets. Use the integrated control to apply higher order
jet estimates for smooth ODEs. `Journey.cost_frame`: frame building
is polynomial except for smooth external functions at convergent
arguments, including a reciprocal at the nonvanishing scale tractor.
-/

section
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {x : Hy E} {n : ℕ} {b : Budget}

lemma jet {k : ℕ∞ω} {z : Depth} {f : Hy (E → F)} (h : z.Affords k f x) (lo : (n : ℕ∞ω) ≤ k) :
    JetAt z.cheap n 1 f x :=
  ⟨h.cd.mono (fun c => c.of_le lo), h.bound n lo⟩

@[elab_without_expected_type]
lemma chain {f : Hy (E → F)} {g : Hy (F → G)}
    (h : JetAt b n 1 f x) (p : JetAt b n 1 g (f x)) :
    JetAt b n 1 (fun y => g (f y)) x :=
  h.comp_left p (.const n)

lemma fixed (c : F) : JetAt b n 1 (fun _ => c) x :=
  .const (b.of_bound (limd (.const c)))

@[elab_without_expected_type]
lemma scale {f : Hy (E → ℝ)} {g : Hy (E → F)} (h : JetAt b n 1 f x) (p : JetAt b n 1 g x) :
    JetAt b n 1 (fun y => f y • g y) x := by
  simpa only [one_mul] using h.smul p (.const n)

lemma total {i : Type} [Fintype i] {f : Hy (E → i → F)}
    (h : ∀ j, JetAt b n 1 (fun y => f y j) x) :
    JetAt b n 1 (fun y => ∑ j, f y j) x :=
  JetAt.sum (f := fun j y => f y j) fun j _ => h j

variable {v w : Hy (E → V 6)}

lemma mulvec {A : Hy (E → Mat 6 6)} (a : JetAt b n 1 A x) (t : JetAt b n 1 v x) :
    JetAt b n 1 (fun y => A y *ᵥ v y) x :=
  .pi fun i => total fun j => scale ((a.apply i).apply j) (t.apply j)

@[elab_without_expected_type]
lemma paired (a : JetAt b n 1 v x) (t : JetAt b n 1 w x) :
    JetAt b n 1 (fun y => Cartan.pair (v y) (w y)) x :=
  total fun i => scale (a.apply i) ((mulvec (fixed tau) t).apply i)

lemma cov {A : Hy Conn} {s : Hy (V 4 → V 6)} {c : Hy (V 4)}
    (a : JetAt b n 1 A c) (t : JetAt b (n + 1) 1 s c) (i : Fin 4) :
    JetAt b n 1 (fun d => D A s d i) c :=
  (t.pd i).add (mulvec (a.apply i) (t.of_le (.of_forall (Nat.le_succ _))))

end

namespace Journey
variable {z : Depth} {m : Model} {k : ℕ∞ω} {ρ δ : ℝ} {f : Hy Rig}
variable {c : Hy (V 4)} {c₀ : V 4} {s t : Hy ℝ} {p : Hy (V 4)}
variable (h : Journey m k ρ δ z f c c₀)
include h
variable {n : ℕ}

lemma cost_I (mem : Ev (p ∈ m.Room ρ)) (lo : (n : ℕ∞ω) ≤ k) :
    JetAt z.cheap n 1 f.I p :=
  (jet (h.blend.raw p mem) lo).fst.map CEFE.Tcr.vecCL

lemma kickoff (lo : (n : ℕ∞ω) ≤ k) :
    JetAt z.cheap n 1 (fun d => f.start m.sl (sp d)) c := by
  have rim := (m.sl.cd_rim h.arc.1).comp c₀ (contDiff_sp.contDiffAt (n := (n : ℕ∞ω)))
  have g := h.blend.valid.gauge h.arc.1
  have jp := JetAt.of_near (b := z.cheap)
    ((g.cd_map.of_le lo).comp (f := m.sl.rim ∘ sp) c₀ rim) h.near
  have jr := JetAt.of_near (b := z.cheap)
    ((g.cd_factor.of_le lo).comp (f := m.sl.rim ∘ sp) c₀ rim) h.near
  exact jp.prodMk (jr.prodMk ((scale jr (fixed X)).sub (chain jp (h.cost_I h.rim_mem lo))))

lemma rate_jet (lo : (n : ℕ∞ω) ≤ k) :
    JetAt z.cheap n 1 (system f) (c 0, (f.cal m.sl).state c) := by
  have js := (JetAt.of_near (b := z.cheap) (k := n) contDiffAt_id
    ((h.near.apply 0).prodMk h.state)).snd
  have jb := jet (h.blend.B _ (h.room h.pos)) lo
  exact chain ((chain js.fst jb).prodMk js.snd)
    (.of_near (h.cdV.of_le le_top) (h.input h.state))

lemma state_jet (pos : 1 ≤ n) (lo : (n : ℕ∞ω) ≤ k) :
    JetAt z.cheap n 1 (f.cal m.sl).state c := by
  have kick := h.kickoff lo
  have init := (fixed (1 : ℝ)).prodMk (kick.prodMk
    ((JetAt.of_near contDiffAt_id h.near).apply 0))
  have jf := h.leg.jet pos (fun u hu => by
    obtain ⟨_, j⟩ := h.seg hu
    have t := j.rate_jet lo
    simp only [tx_zero, Rig.state_tx] at t
    exact t)
  have e := (chain init jf).add (.const kick.val)
  simp only [id_eq, sub_add_cancel] at e
  exact e

lemma cost : z.Affords k (f.cal m.sl).state c where
  cd := h.wheel.mono fun w => w.cd
  bound q lo := by
    cases q with
    | zero =>
      exact ((h.state_jet (n := 1) le_rfl (by simpa using h.low)).of_le
        (.of_forall (Nat.zero_le _))).bound
    | succ q => exact (h.state_jet (Nat.succ_pos _) lo).bound

lemma pulled (lo : (n : ℕ∞ω) + 1 ≤ k) :
    JetAt z.cheap n 1 ((f.cal m.sl).A f) c := by
  have lo' : (n : ℕ∞ω) ≤ k := le_self_add.trans lo
  have jr := chain (jet h.cost lo').fst (jet (h.blend.raw _ (h.room h.pos)) lo')
  have jp := (jet h.cost (n := n + 1) (by rw [Nat.cast_add, Nat.cast_one]; exact lo)).fst
  exact .pi fun i => total fun j =>
    scale ((jp.pd i).apply j) ((jr.snd.fst.apply j).map CEFE.TAlg.matCL)

lemma angular (lo : (n : ℕ∞ω) + 1 ≤ k) (i : Fin 3) :
    JetAt z.cheap n 1 (fun d => (f.cal m.sl).E f d i) c := by
  have t := (jet h.cost (n := n + 1) (by rw [Nat.cast_add, Nat.cast_one]; exact lo)).snd.snd
  exact cov (h.pulled lo) t i.succ

lemma frame_jet (lo : (n : ℕ∞ω) + 2 ≤ k) :
    JetAt z.cheap n 1 ((f.cal m.sl).frame f) c := by
  have ll : (n : ℕ∞ω) + 1 ≤ k :=
    (add_le_add_right (by decide : (1 : ℕ∞ω) ≤ 2) _).trans lo
  have ln : (n : ℕ∞ω) ≤ k := le_self_add.trans lo
  have ee := h.angular ll
  have spj := JetAt.of_near (b := z.cheap) (k := n) contDiff_sp.contDiffAt h.near
  have r := JetAt.of_near (b := z.cheap) (k := n)
    (contDiff_sq_rad.comp contDiff_sp).contDiffAt h.near
  have sc := chain spj (.of_near (cd_screen h.arc.1) h.angle)
  have jj (i l) : JetAt z.cheap n 1 (fun d => (f.cal m.sl).J f d i l) c := by
    have lo' : ((n + 1 : ℕ) : ℕ∞ω) + 1 ≤ k := by
      rw [Nat.cast_add, Nat.cast_one, add_assoc]; exact lo
    have der := cov (h.pulled ll) (h.angular lo' l) i.succ
    exact ((scale r der).add (scale (spj.apply i) (ee l))).add (scale (spj.apply l) (ee i))
  have nj : JetAt z.cheap n 1 ((f.cal m.sl).N f) c := by
    unfold Lace.N
    exact scale (fixed _) (total fun i => jj i i)
  have sj := jet h.cost ln
  have v := sj.snd.snd
  have ij := chain sj.fst (h.cost_I (h.room h.pos) ln)
  have ne : (m.line.I m.f c₀) ⬝ᵥ (m.line.I m.f c₀) ≠ 0 := by
    rw [← rad_sq]
    exact pow_ne_zero _ (rad_pos_iff.mpr h.nonzero).ne'
  have wi := chain ij (.of_near ((contDiffAt_id.dotProduct contDiffAt_id).inv ne) h.i_lim)
  have w := scale wi (mulvec (fixed tau) ij)
  have lj : JetAt z.cheap n 1 ((f.cal m.sl).L f) c := by
    have sum : JetAt z.cheap n 1 (fun d =>
        let y := (f.cal m.sl).I f d
        let w := (y ⬝ᵥ y)⁻¹ • (tau *ᵥ y)
        ∑ i, Cartan.pair w ((f.cal m.sl).E f d i) • (f.cal m.sl).E f d i) c :=
      total fun i => scale (paired w (ee i)) (ee i)
    have zz := ((w.sub (scale (paired w v) (nj.sub v))).sub
      (scale (paired w nj) v)).sub (scale r sum)
    unfold Lace.L
    simp only [div_eq_mul_inv]
    exact zz.sub (scale (scale (paired zz zz) (fixed (2 : ℝ)⁻¹)) ij)
  have tf (i j) := (jj i j).add (scale ((sc.apply i).apply j) nj)
  refine JetAt.prodMk ij (.prodMk (.pi ee) (.prodMk nj (.prodMk lj (.prodMk ?_ ?_))))
  · exact .pi fun i => .pi fun j => paired nj (tf i j)
  · exact .pi fun i => .pi fun j => paired lj (tf i j)

lemma cost_frame {j : ℕ∞ω} (lo : j + 2 ≤ k) : z.Affords j ((f.cal m.sl).frame f) c where
  cd := h.lace.mono fun g => g.cd_frame lo
  bound _ hl := (h.frame_jet ((add_le_add_left hl _).trans lo)).bound

end Journey
end Costs

section Trace

/-!
## Trace: Trace of the unsplit defect along the mild connection

Measure how closely the scale tractor has been reconstructed from the
endpoint state. Its mild covariant error along the curve still only
involves the unsplit defect: crucially the splitting of the tractor
connection leaves its action on I unchanged. Hence a Gronwall estimate
with limited coefficients.
-/

def residual (f : Rig) (l : Sleeve) (c : V 4) :=
  (f.cal l).ξ c - ((f.cal l).I f c + c 0 • (f.cal l).vel c)

def error (r : CEFE.Res) (v : V 4) :=
  evalOne (fun i => (r.E i).vec) v

section
variable {f : Rig} {l : Sleeve} {k : ℕ∞ω} {c : V 4}

lemma transport (w : f.Wheel l k c) :
    DifferentiableAt ℝ (residual f l) c ∧
    D (pullback f.B (f.cal l).pos) (residual f l) c 0 =
      - error (CEFE.unsplitAt f.raw ((f.cal l).pos c) 0) (pd 0 (f.cal l).pos c) := by
  have dt : DifferentiableAt ℝ (fun d : V 4 => d 0) c :=
    (differentiable_apply _).differentiableAt
  have di := w.field.cd_I.differentiableAt w.not_zero
  have i : DifferentiableAt ℝ ((f.cal l).I f) c := di.comp c w.diff_pos
  have dv := dt.fun_smul w.diff_vel
  refine ⟨w.diff_ξ.sub (i.add dv), ?_⟩
  have slots : D f.B f.I ((f.cal l).pos c) =
      fun j => ((CEFE.unsplitAt f.raw ((f.cal l).pos c) 0).E j).vec := by
    funext j
    rw [CEFE.E_vec (w.field.cd_raw.differentiableAt w.not_zero), D, w.field.same_I]
    rfl
  have t : pd 0 (fun d => d 0) c = 1 := by
    let L : V 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
    change fderiv ℝ L c _ = 1
    rw [L.fderiv]; simp [L]
  have I := D_pullback (A := f.B) w.diff_pos di 0
  change D _ ((f.cal l).I f) _ _ = _ at I
  unfold residual
  rw [D_sub w.diff_ξ (i.fun_add dv), D_add i dv, I, slots, D_smul dt w.diff_vel, t, one_smul,
    w.dvel, smul_zero, add_zero, w.dξ_B, add_comm, ← sub_sub, sub_self, zero_sub]
  rfl

lemma at_rim (x) : residual f l (tx 1 x) = 0 := by
  simp [residual, Lace.I, Lace.ξ, f.vel_one, f.pos_one, f.lam_one]

end

def drift (w : (Fiber × V 4) × (CEFE.Res × V 6)) :=
  - error w.2.1 w.1.2 - evalOne w.1.1 w.1.2 *ᵥ w.2.2

lemma drift_cd (w) : ContDiffAt ℝ 1 drift w :=
  (cd_evalOne (contDiffAt_pi.mpr fun i => CEFE.Tcr.cd_vec
    (contDiffAt_pi.mp contDiffAt_id.snd.fst.fst i)) contDiffAt_id.fst.snd).neg.sub
      ((cd_evalOne contDiffAt_id.fst.fst contDiffAt_id.fst.snd).matrix_mulVec contDiffAt_id.snd.snd)

lemma drift_zero (y) : drift (y, 0, 0) = 0 := by
  change - evalOne (fun _ => CEFE.Tcr.vecCL 0) y.2 - _ *ᵥ (0 : V 6) = 0
  simp [evalOne]

lemma drift_bound {y : Hy (Fiber × V 4)} {y₀ : Fiber × V 4}
    {r : Hy CEFE.Res} {z : Hy (V 6)} (hy : Near (𝓝 y₀) y)
    (hr : Near (𝓝 0) r) (hz : Near (𝓝 0) z) :
    ‖drift (y, r, z)‖ ≲ ‖r‖ + ‖z‖ := by
  have e := lip (drift_cd _) (hy.prodMk (hr.prodMk hz)) (hy.prodMk ((Near.const 0).prodMk (.const _)))
  simp only [drift_zero, sub_zero] at e
  refine e.trans ?_
  have he : Ev (‖(y, r, z) - (y, 0, 0)‖ ≤ ‖r‖ + ‖z‖) := by
    apply Ev.of_forall
    intro
    change max ‖y - y‖ (max ‖r - 0‖ ‖z - 0‖) ≤ _
    rw [sub_self, norm_zero, sub_zero, sub_zero]
    exact max_le (by positivity) (max_le (le_add_of_nonneg_right (norm_nonneg _))
      (le_add_of_nonneg_left (norm_nonneg _)))
  ugrow [he]

namespace Journey
variable {z : Depth} {m : Model} {k : ℕ∞ω} {ρ δ : ℝ} {f : Hy Rig}
variable {c : Hy (V 4)} {c₀ : V 4} {s t : Hy ℝ} {p : Hy (V 4)}
variable (h : Journey m k ρ δ z f c c₀)
include h

lemma residual_zero : Near (𝓝 0) (residual f m.sl c) := by
  have xi := h.state.snd.fst.smul (.const X)
  have v := (h.near.apply 0).smul h.state.snd.snd
  have e : m.line.ξ c₀ - (m.line.I m.f c₀ + c₀ 0 • m.line.vel c₀) = 0 :=
    sub_eq_zero.mpr h.margin.ξ
  rw [← e]
  exact xi.sub (h.i_lim.add v)

lemma slope (d : Hy ℝ) (hd : 1 ≲[z.large] d) :
    ‖pd 0 (residual f m.sl) c‖ ≲ ‖residual f m.sl c‖ + |d| := by
  let y : Hy (Fiber × V 4) := (f.B ((f.cal m.sl).pos c), pd 0 (f.cal m.sl).pos c)
  let r : Hy CEFE.Res := CEFE.unsplitAt f.raw ((f.cal m.sl).pos c) 0
  have hr : ‖r‖ ≺[z.large] 1 := by
    have defect := h.blend.defect _ (h.room h.pos)
    unfold Rig.defect at defect
    unfold r
    ugrow [defect]
  have hn : Near (𝓝 0) r := by
    apply near_nhds_iff.mpr
    simpa only [dist_zero_right] using hr.strict
  have db : ‖drift (y, r, residual f m.sl c)‖ ≲ ‖r‖ + ‖residual f m.sl c‖ :=
    drift_bound ((h.B h.pos).prodMk h.tick_pos) hn h.residual_zero
  have ed : Ev (‖pd 0 (residual f m.sl) c‖ = ‖drift (y, r, residual f m.sl c)‖) :=
    h.wheel.mono fun w => congrArg norm (eq_sub_of_add_eq (transport w).2)
  have rd : ‖r‖ ≲ d := by ugrow [hr, hd]
  ugrow [ed, db, rd]

lemma route : Route 1 (c 0) (fun u => residual f m.sl (tx u (sp c)))
    (fun u => pd 0 (residual f m.sl) (tx u (sp c))) := by
  intro u hu
  obtain ⟨_, j⟩ := h.seg hu
  exact j.wheel.mono fun w => hasDerivAt_tx_left (transport w).1

lemma residual_small : ‖residual f m.sl c‖ ≺[z.large] 1 := by
  intro bad
  let d : Hy ℝ := ‖residual f m.sl c‖ / z.R
  have R : z.R ≲[z.large] 1 := by
    refine (Budget.bound_one _).mpr ⟨1, .const _, ?_⟩
    filter_upwards [z.positive] with _ p
    rw [abs_of_pos p, Real.rpow_one]
    exact le_max_right ..
  have hd : 1 ≲[z.large] d := by unfold d; ugrow [bad, R, z.gap.strict]
  have bound := h.route.bound (d := d) (by simp only [at_rim, norm_zero]; ugrow [])
    (fun t ht => by
      obtain ⟨_, j⟩ := h.seg ht
      ugrow [j.slope d hd, h.duration])
  simp only [tx_sp, d] at bound
  apply z.gap.strict
  ugrow [bad, bound, z.gap.strict]

lemma traces :
    ∃ ε : Hy ℝ, ε ≺[z.large] 1 ∧ Ev ((f.cal m.sl).Traces f c ε) :=
  ⟨_, h.residual_small, h.wheel.mono fun w => ⟨w.dξ, w.orthogonal, w.null, le_rfl⟩⟩

end Journey
end Trace

section Finish

/-!
## Finish: Conclusion of calibration curve theory
-/

variable {m : Model} {k : ℕ∞ω} {ρ δ : ℝ} {z : Depth} {f : Hy Rig}

lemma lit (b : Blend m k ρ z f) :
    Ev (∀ c : V 4, sp c ≠ 0 → 0 < c 0 → |m.sl.ret (c 0) - m.sl.early| < ρ →
      m.sl.Lit f k c) := by
  filter_upwards [b.sleeve] with _ h
  intro c hx hc he
  have nice (t) (ht : t ∈ uIcc (c 0) 1) :
      ∀ᶠ q in 𝓝 (plot (m.sl.ret t) 0 (sp c)), (m.sl.Gauge f k q ∧ f.Exact k (m.sl.map q)) ∧
        m.sl.Still f q := by
    have tp := (lt_min hc zero_lt_one).trans_le ht.1
    have mem : m.sl.ret t ∈ uIcc (m.sl.ret (c 0)) m.sl.early := by
      rw [← m.sl.ret_one]
      rcases mem_uIcc.mp ht with a | a
      · exact mem_uIcc.mpr (.inr ⟨(m.sl.ret_le_ret zero_lt_one tp).mpr a.2,
          (m.sl.ret_le_ret tp hc).mpr a.1⟩)
      · exact mem_uIcc.mpr (.inl ⟨(m.sl.ret_le_ret hc tp).mpr a.2,
          (m.sl.ret_le_ret tp zero_lt_one).mpr a.1⟩)
    have hz : zed (plot (m.sl.ret t) 0 (sp c)) = 0 := zed_plot hx (by norm_num) _
    have cp : plot (m.sl.ret t) 0 (sp c) ∈ m.sl.Collar ρ := by
      refine ⟨?_, by rw [hz, abs_zero]; exact b.pos⟩
      rw [plot, tx_zero, abs_sub_comm]
      rw [abs_sub_comm] at he
      exact (abs_sub_le_of_uIcc_subset_uIcc (uIcc_subset_uIcc mem right_mem_uIcc)).trans_lt he
    obtain ⟨g, -, e⟩ := h _ cp
    filter_upwards [(m.sl.isOpen_collar _).mem_nhds cp, g.cd_map.continuousAt.eventually (e hz)]
      with q qin qe using ⟨⟨(h q qin).1, qe⟩, (h q qin).2.1⟩
  exact ⟨⟨hx, hc, fun t ht => (nice t ht).mono fun _ p => p.1⟩,
    (nice _ left_mem_uIcc).mono fun _ p => p.2⟩

variable {c : Hy (V 4)}

lemma Journey.good {c₀} (h : Journey m k ρ δ z f c c₀) : CurveGood m k ρ z f c where
  lives := h.track.1
  mem := h.room' h.pos
  near := h.track.2
  near_d := h.near_d
  I_ne := h.i_ne
  traces := h.traces
  cost := h.cost
  cost_frame _ := h.cost_frame
  firm := h.firm
  firm_frame more _ := h.firm_frame more

lemma embark [CoastAPI] (b : Blend m k ρ z f) (p : m.Pad k ρ δ) (a : m.Arc δ c) :
    ∃ c₀, Journey m k ρ δ z f c c₀ := by
  obtain ⟨_, ha, hn⟩ := a
  exact ⟨_, b, p, CoastAPI.coast b.valid, ha, near_close (.const _) hn⟩

theorem curveAPI [CoastAPI] [HitsAPI] : CurveAPI where
  hits := HitsAPI.hits
  lit_open := HitsAPI.lit_open
  lit := lit
  curve b p a := (embark b p a).choose_spec.good
  varies b p a := (embark b p a).choose_spec.varies

end Finish
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Exit.Curve.curveAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.Curve
