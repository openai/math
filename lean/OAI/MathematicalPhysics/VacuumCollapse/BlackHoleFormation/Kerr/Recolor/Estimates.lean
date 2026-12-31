module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Recolor.Spec
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.CartanBridgeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Recolor.Survive
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model.PlusInverse
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricLocal

/-!
# Final fields and finite-order estimates
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Recolor

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open SmoothBranching.Ultra _root_.Filter _root_.Set
open scoped _root_.ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastCLM
open scoped _root_.Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise
sb_fix_matrix
open SmoothBranching.Cartan SmoothBranching.CEFE

/-!
## Painted fields and a smooth interpolation
-/

section

def fade (z : V 4) := Real.smoothTransition (1000 * z 0 - 2)

/-- Interpolate points with depths blended linearly
(rather than mixing radial changes with angular shifts). -/
def mix (z y : V 4) : V 4 :=
  let b := z + fade z • (y - z)
  polar (b 0) (x z + fade z * (x y - x z)) (ang b)

namespace Plan

variable (m : Plan) {z : V 4}

def paint : Field := gaugeRaw (pullRaw m.src m.Y) m.H
def slide (z : V 4) := mix z (m.Y z)
def stretch (z : V 4) := 1 + fade z * ((factor (m.H z))⁻¹ - 1)

def metric (z : V 4) : Mat 4 4 :=
  (m.stretch z)⁻¹ ^ 2 • Coord.pullback m.slide m.g z

def IdAt (z : V 4) : Prop := m.slide z = z ∧ m.stretch z = 1

lemma early (hz : z 0 < 0.002) : m.IdAt z := by
  have h : fade z = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  simp [IdAt, slide, mix, stretch, h]

lemma earlyEv (hz : z 0 < 0.002) : ∀ᶠ y in 𝓝 z, m.IdAt y :=
  ((continuous_apply 0).continuousAt.eventually (eventually_lt_nhds hz)).mono fun _ h => m.early h

variable {m}

lemma Ideal.still (h : m.Ideal) (hz : Target z) : m.IdAt z := by
  simp [IdAt, slide, mix, stretch, h.Y hz, h.H hz, factor_one]

lemma stillMetric (h : ∀ᶠ y in 𝓝 z, m.IdAt y) : m.metric z = m.g z := by
  have e : m.slide =ᶠ[𝓝 z] id := h.mono fun _ h => h.1
  rw [metric, h.self_of_nhds.2, inv_one, one_pow, one_smul, Coord.pullback, h.self_of_nhds.1,
    e.jacmat_eq, jacmat_id, pull_one]

private lemma late (m : Plan) (hz : 0.003 < z 0) :
    m.slide z = m.Y z ∧ m.stretch z = (factor (m.H z))⁻¹ := by
  have h : fade z = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  simp [slide, mix, stretch, h]

namespace Runs

variable (r : m.Runs z)
include r

lemma tr : (m.paint z).I = (m.dst z).I :=
  Tcr.vec_injective ((gaugeI_vec _ _).trans r.invariant)

lemma omega : (m.paint z).I.Ω = x z := by
  rw [r.tr, (r.ready.sndDst r.target.slab).omega]

variable [GaugeAPI]

lemma cdPaint : ContDiffAt ℝ ∞ m.paint z :=
  cd_gaugeRaw (cd_pullRaw (r.ready.sndSrc r.slab).smooth (by simpa using r.cdY))
    (by simpa using r.cdH) r.gauge

lemma seam (ht : 0.003 < z 0) : (m.paint z).metric = m.metric z := by
  have e : m.slide =ᶠ[𝓝 z] m.Y :=
    ((continuous_apply 0).continuousAt.eventually (eventually_gt_nhds ht)).mono
      fun _ h => (late m h).1
  rw [metric, (late m ht).2, inv_inv, Coord.pullback, e.self_of_nhds, e.jacmat_eq,
    paint, gaugeRaw_metric _ r.diffH r.evGauge, pullRaw_metric, (r.ready.sndSrc r.slab).metric]

lemma alongX : applyT (sp (Thread.X z)) (m.paint z).A =
    applyT (sp (Thread.X z)) (m.dst z).A := by
  have e : tx 1 (sp (Thread.X z)) = Thread.X z := by rw [← Thread.X_zero z, tx_sp]
  refine (CEFE.Recolor.gauge r.diffH r.evGauge ?_).symm
  rw [e]; exact r.XH

lemma unsplit [TransformAPI] : unsplitAt m.paint z 0 = 0 :=
  have s := r.ready.sndSrc r.slab
  CEFE.Recolor.paint_unsplit (s.smooth.of_le (by simp)) s.exact
    (r.cdY.of_le (by exact WithTop.coe_le_coe.mpr le_top))
    (r.cdH.of_le (by exact WithTop.coe_le_coe.mpr le_top)) r.evGauge

end Runs

lemma Ideal.paint [TransformAPI] (h : m.Ideal) (hz : Target z) : m.paint z = m.dst z :=
  have e : m.Y =ᶠ[𝓝 z] id := hz.ev.mono fun _ ht => h.Y ht
  have d : m.H =ᶠ[𝓝 z] fun _ => 1 := hz.ev.mono fun _ ht => h.H ht
  calc m.paint z = gaugeRaw (pullRaw m.src id) (fun _ => 1) z :=
                     gaugeRaw_congr _ (pullRaw_congr _ e rfl) d
       _ = _ := by rw [pullRaw_id, TransformAPI.gaugeRaw_one, h.agree hz.slab]

lemma phys (h : x (m.slide z) = x z * m.stretch z) :
    physical m.metric z = Coord.pullback m.slide (physical m.g) z := by
  simp only [physical, metric, Coord.pullback, h, mul_pow, mul_inv, inv_pow, smul_pull, smul_smul]

lemma vacuum [CurvatureAPI] (v : Valid m.g (m.slide z))
    (c : ContDiffAt ℝ ∞ m.slide z) (d : (jacmat m.slide z).det ≠ 0)
    (h : ∀ᶠ y in 𝓝 z, x (m.slide y) = x y * m.stretch y) :
    (m.metric z).IsSymm ∧ Coord.ricci (physical m.metric) z = 0 := by
  refine ⟨(v.sliced.self_of_nhds.isSymm.pull _).smul _, ?_⟩
  rw [Coord.ricci_congr (show physical m.metric =ᶠ[𝓝 z] _ from h.mono fun _ h => phys h),
    CurvatureAPI.ricci_pullback (v.metric.of_le (WithTop.coe_le_coe.mpr le_top))
      (c.of_le (WithTop.coe_le_coe.mpr le_top)) d, Coord.pullback, v.ricci.self_of_nhds, zero_pull]

end Plan

lemma smoothFade : ContDiff ℝ ∞ fade :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul (contDiff_apply ℝ ℝ 0)).sub contDiff_const)

private def blended (p : V 4 × V 4) := p.1 + fade p.1 • (p.2-p.1)
private def depth (p : V 4 × V 4) := x p.1 + fade p.1 * (x p.2 - x p.1)

lemma mixDiag {z : V 4} (hz : x z < 2) :
    ∀ᶠ p in 𝓝 (z, z), ContDiffAt ℝ ∞ (Function.uncurry mix) p ∧
      x (mix p.1 p.2) = x p.1 + fade p.1 * (x p.2 - x p.1) := by
  have cb : ContDiff ℝ ∞ blended :=
    contDiff_fst.add ((smoothFade.comp contDiff_fst).smul (contDiff_snd.sub contDiff_fst))
  have cd {p : V 4 × V 4} (h : x p.1 < 2) (k : x p.2 < 2) : ContDiffAt ℝ ∞ depth p :=
    have v := (contDiffAt_x (k := ∞) h).comp (f := Prod.fst) p contDiffAt_fst
    v.add ((smoothFade.comp contDiff_fst).contDiffAt.mul
      (((contDiffAt_x k).comp (f := Prod.snd) p contDiffAt_snd).sub v))
  filter_upwards [((cd (p := (z, z)) hz hz).continuousAt
    (gt_mem_nhds (show depth (z, z) < 2 by simpa [depth]))),
    ((continuous_x.comp cb.continuous).continuousAt (x := (z, z)))
      (gt_mem_nhds (show x (blended (z, z)) < 2 by simpa [blended])),

    ((continuous_x.comp continuous_fst).continuousAt (x := (z, z))) (gt_mem_nhds hz),
    ((continuous_x.comp continuous_snd).continuousAt (x := (z, z))) (gt_mem_nhds hz)]
    with p hd hb h k
  have cp : ContDiff ℝ ∞ (fun p : V 4 × ℝ × V 3 => polar (p.1 0) p.2.1 p.2.2) :=
    contDiff_polar ((contDiff_apply ℝ ℝ _).comp contDiff_fst) contDiff_snd.fst contDiff_snd.snd
  exact ⟨cp.comp_contDiffAt p (cb.contDiffAt.prodMk
    ((cd h k).prodMk ((contDiffAt_ang (show x (blended p) < 2 from hb)).comp p cb.contDiffAt))),
    x_polar _ (show depth p < 2 from hd) (rad_ang hb)⟩

end

/-!
## Bounds on the outputs
-/

section

open Sample

lemma Sample.limits {p : Sample} {ρ : Rate Label} {k : ℕ} {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Family F} {y : F}
    (hf : Ribbon (p.test ρ) (k+1) f)
    (hn : Near (𝓝 y) (f 0 p.z)) (i : Label) : Near (𝓝 y) (f i p.z) := by
  have v := hf.val
  simp only [Sample.center] at v
  exact ρ.near v hn i

structure Slid (a : Setup) (p : Sample) : Prop where
  slide : Ribbon (p.test a.ρ) 3 (fun i => (a.m i).slide)
  stretch : Ribbon (p.test a.ρ) 2 (fun i => (a.m i).stretch)
  anchor : Ev (∀ᶠ y in 𝓝 p.z, (a.m 0).IdAt y)
  depth : ∀ i, Ev (∀ᶠ y in 𝓝 p.z, x ((a.m i).slide y) = x y * (a.m i).stretch y)
  clear : p.Clear

namespace Arrival

variable [GaugeAPI] {a : Setup} {p : Sample} (h : Arrival a p)
include h

lemma paint : Bounds (p.test a.ρ) (fun i => (a.m i).paint) :=
  (pull_bounds h.y3 (a.source h.clear .rfl h.probeY)).gauge h.safe

lemma nearY (i : Label) : Near (𝓝 p.lim) ((a.m i).Y p.z) :=
  Sample.limits h.y3 (p.near.congr ((a.ideal.and h.target).mono fun e => (e.1.Y e.2).symm)) i

lemma slid : Slid a p := by
  have z := p.spot a.ρ
  have n := z.near.prodMk h.probeY.spot.near
  have j := (z.ident 3).prodMk h.y3
  refine ⟨j.map_near (i := 0) n ((mixDiag p.xLt).mono fun _ e => e.1), ?_, ?_, ?_, h.clear⟩

  · exact (Ribbon.fixed 1).add (((z.ident 2).smooth smoothFade).mul
      (h.safe.fInv.sub (.fixed 1)))
  · exact (a.ideal.and h.target).mono fun e => e.2.ev.mono fun _ hz => e.1.still hz
  intro i
  have ny := p.near.prodMk (h.nearY i)
  filter_upwards [h.runs i, ny.ev (mixDiag p.xLt).eventually_nhds] with _ r d
  filter_upwards [r.ev, (continuousAt_id.prodMk r.cdY.continuousAt).eventually d] with y r d
  calc x ((a.m i).slide y) = x y + fade y * (x ((a.m i).Y y) - x y) := d.2
       _ = _ := by
        have e : x ((a.m i).Y y) = (factor ((a.m i).H y))⁻¹ * x y := by
          rw [← r.depth, inv_mul_cancel_left₀ r.gauge.factor_ne]
        rw [Plan.stretch, e]
        ring

end Arrival

namespace Slid

variable {a : Setup} {p : Sample} (h : Slid a p)
include h

lemma nearSlide (i : Label) : Near (𝓝 p.lim) ((a.m i).slide p.z) :=
  limits h.slide (p.near.congr (h.anchor.mono fun e => e.self_of_nhds.1.symm)) i

lemma nearStretch (i : Label) : Near (𝓝 1) ((a.m i).stretch p.z) :=
  limits h.stretch ((Near.const _).congr (h.anchor.mono fun e => e.self_of_nhds.2.symm)) i

lemma slab (i : Label) : Ev ((a.m i).slide p.z ∈ InSlab) := by
  refine h.clear.slab (h.nearSlide i) ?_
  filter_upwards [p.xPos, (h.nearStretch i).ev_pos zero_lt_one, h.depth i] with _ x s d
  exact d.self_of_nhds.symm ▸ mul_pos x s

lemma probe : p.Probe a.ρ (fun i v => (a.m i).slide (p.chart i v)) where
  jet := h.slide.jet
  depth := ((p.probe a.ρ).depth.mul h.stretch.jet).of_mul_one.congr fun i =>
    (h.depth i).mono fun d => (tendsto_recenter _).eventually d
  anchor := h.anchor.mono fun e => by rw [Sample.chart, recenter_zero]; exact e.self_of_nhds.1
  mem i := (h.slab i).mono fun e => by rwa [Sample.chart, recenter_zero]

lemma jac : Ribbon (p.test a.ρ) 2 (fun i => jacmat (a.m i).slide) :=
  ribbonJac h.slide

lemma det (i : Label) : Ev ((jacmat (a.m i).slide p.z).det ≠ 0) := by
  have n : Near (𝓝 1) (jacmat (a.m i).slide p.z) :=
    limits h.jac ((Near.const _).congr <| h.anchor.mono fun e =>
      (jacmat_id.symm.trans ((show (a.m 0).slide =ᶠ[𝓝 p.z] id from
        e.mono fun _ e => e.1).jacmat_eq.symm))) i
  exact (n.map_nhds continuous_id.matrix_det.continuousAt).ev_ne (.const _) (by simp)

lemma metric : Ribbon (p.test a.ρ) 2 (fun i => (a.m i).metric) := by
  have g := h.slide.post_inner (transport h.clear h.probe a.full .rfl a.slab)
  have n : Near (𝓝 1) ((a.m 0).stretch ((p.test a.ρ).center 0)) := by
    simp only [Sample.center]; exact h.nearStretch 0
  have s := h.stretch.map_near (i := 0) (v := fun x => x⁻¹ ^ 2) n
    ((eventually_ne_nhds (show (1:ℝ) ≠ 0 by norm_num)).mono fun _ e =>
      (contDiffAt_id.inv e).pow _)
  exact s.smul (((h.jac.rcLin Matrix.transpose).rcMat g).rcMat h.jac)

end Slid

def VacPoint (g : MetricField) (z : V 4) : Prop :=
  (g z).IsSymm ∧ Coord.ricci (physical g) z = 0

lemma Plan.vacEarly {m : Plan} {z : V 4} [CurvatureAPI] (v : Valid m.g z) (e : z 0 < 0.002) :
    VacPoint m.metric z := by
  have s := m.earlyEv e
  have eq : m.slide =ᶠ[𝓝 z] id := s.mono fun _ e => e.1
  have d : (jacmat m.slide z).det ≠ 0 := by rw [eq.jacmat_eq, jacmat_id]; simp
  exact Plan.vacuum (by rw [s.self_of_nhds.1]; exact v)
    (contDiffAt_id.congr_of_eventuallyEq eq) d
    (s.mono fun _ e => by rw [e.1, e.2, mul_one])

lemma Setup.onSlab [GaugeAPI] [CurvatureAPI] (a : Setup)
    (hv : ∀ i, Ev (∀ z ∈ InSlab, Valid (a.m i).g z)) (p : Sample)
    (hz : Ev (p.z 0 < 0.002 ∨ Target p.z)) :
    Ribbon (p.test a.ρ) 2 (fun i => (a.m i).metric) ∧
    ∀ i, Ev (VacPoint (a.m i).metric p.z) := by
  rcases ev_or.mp hz with e|t
  · refine ⟨Sample.congr (a.slab p) (fun i => e.mono fun ht =>
      ((a.m i).earlyEv ht).eventually_nhds.mono fun _ h => Plan.stillMetric h), fun i => ?_⟩
    filter_upwards [p.slab, hv i, e] with _ h v e
    exact Plan.vacEarly (v _ h) e

  · have s := (a.arrive p t).slid
    refine ⟨s.metric, fun i => ?_⟩
    filter_upwards [s.slab i, hv i, smoothAt s.slide i, s.det i, s.depth i] with _ b v c d e
    exact Plan.vacuum (v _ b) c d e

lemma Arrival.curvature [GaugeAPI] [TransformAPI] {a : Setup} {p : Sample} (h : Arrival a p) :
    Ribbon (p.test a.ρ) 0 (fun i y => x y • ((a.m i).paint y).r) :=
  h.paint.curvature fun i => (h.runs i).mono fun r => by
    rw [p.center]
    exact r.ev.mono fun _ u => ⟨u.unsplit, u.omega⟩

end

/-!
## The Kerr template
-/

section

lemma physical_ricci [BridgeAPI] {u : Field} {g : MetricField} {z : V 4}
    (h : ∀ᶠ y in 𝓝 z, Sound u g y) (hx : x z ≠ 0) :
    Coord.ricci (physical g) z = 0 := by
  have s := h.self_of_nhds
  have e : physical g =ᶠ[𝓝 z] (cap u).physical := by
    filter_upwards [h] with y hy
    rw [physical, ← hy.omega, ← hy.metric, ← inv_pow]
    rfl
  rw [Coord.ricci_congr e, (recover_vac (s.smooth.of_le (WithTop.coe_le_coe.mpr le_top))
    (h.mono fun _ h => h.exact) (by rwa [s.omega])).2, mul_zero, zero_smul]

section
variable [Model.Solution] {p z : V 4}

lemma model_sound (h : OK p z) : Sound (Model.raw p) (Model.g p) z where
  smooth := Model.contDiffAt_raw h.param h.band
  exact := Model.exact_raw h.param h.band
  omega := by rw [Model.raw_I, Model.I_Ω]
  metric := Model.metric_raw h.param h.band

lemma model_ricci [BridgeAPI] (h : OK p z) (hx : x z ≠ 0) :
    Coord.ricci (physical (Model.g p)) z = 0 :=
  physical_ricci (h.eventually.mono fun _ h => model_sound h) hx

def kerr [BridgeAPI] : Template where
  g := Model.g
  raw := Model.raw
  sliced h := Model.sliced_g h.param h.band
  smooth h := Model.contDiffAt_g_joint h.param h.band
  smoothRaw h := Model.contDiffAt_raw_joint h.param h.band
  sound := model_sound
  valid h hx := {
    x_mem := ⟨hx, h.lt⟩
    smooth := Model.contDiffAt_g h.param h.band
    sliced := h.eventually.mono fun _ h => Model.sliced_g h.param h.band
    ricci := (h.eventually.and
      (continuous_x.continuousAt.eventually (eventually_ne_nhds hx.ne'))).mono
      fun _ h => model_ricci h.1 h.2
  }

end

/-- Across the time-shift interface. -/
def seam (z : V 4) : V 4 := z + tx 0.005 0

lemma seam_sp (z : V 4) : sp (seam z) = sp z := by rw [seam, sp_add, sp_tx, add_zero]
lemma seam_x (z : V 4) : x (seam z) = x z := x_add_time ..
lemma smoothSeam : ContDiff ℝ ∞ seam := contDiff_id.add contDiff_const

private lemma partsSeam {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : V 4 → F) (z : V 4) :
    parts (fun y => f (seam y)) z = parts f (seam z) := by
  funext i
  rw [parts, parts, pd, pd]
  unfold seam
  rw [fderiv_comp_add_right]

private lemma eqSeam (u : Field) (z : V 4) :
    unsplitAt (fun y => u (seam y)) z 0 = unsplitAt u (seam z) 0 := by
  rw [unsplitAt, unsplitAt, partsSeam (fun y => (u y).I), partsSeam (fun y => (u y).A),
    partsSeam (fun y => (u y).r)]

variable {z : V 4}

lemma baseTime (hz : z ∈ Outer.base) : seam z 0 = 0.005 := by
  rw [seam, Pi.add_apply, hz.1, zero_add]; simp

lemma baseTarget (hz : z ∈ Outer.base) : Target (seam z) :=
  ⟨by rw [baseTime hz]; constructor <;> norm_num,
   by rw [seam_x]; exact ⟨hz.2.1, lt_of_le_of_lt hz.2.2 (by norm_num)⟩⟩

lemma inside (hz : z ∈ early) : z ∈ InSlab :=
  ⟨⟨hz.1.1, lt_trans hz.1.2 (by norm_num)⟩, hz.2.1, lt_trans hz.2.2 (by norm_num)⟩

lemma cover (hz : z ∈ early) : z 0 < 0.002 ∨ Target z :=
  (lt_or_ge (z 0) 0.002).imp_right fun h =>
    ⟨⟨lt_of_lt_of_le (by norm_num) h, lt_trans hz.1.2 (by norm_num)⟩,
      hz.2.1, lt_trans hz.2.2 (by norm_num)⟩

def output (m : Plan) : Output := ⟨m.metric, fun z => m.paint (seam z)⟩

lemma good [TransformAPI] [GaugeAPI] {p : V 4} {m : Plan}
    (hd : m.dst = Model.raw p) (hv : VacuumOn ∞ early m.metric)
    (h : ∀ z, Target z → m.Runs z) :
    Good p m.g (output m) := by
  refine ⟨hv, fun _ _ ht => Plan.stillMetric (m.earlyEv (lt_trans ht (by norm_num))), ?_, ?_⟩

  · intro z hz
    filter_upwards [smoothSeam.continuous.continuousAt.eventually (baseTarget hz).ev] with y hy
    have r := h _ hy
    have d : m.dst (seam y) = Model.raw p y := by
      rw [hd, Model.raw_eq_of_sp_eq _ (seam_sp y)]
    refine ⟨r.cdPaint.comp y smoothSeam.contDiffAt, (eqSeam m.paint y).trans r.unsplit,
      r.tr.trans ?_, ?_⟩
    · rw [d, Model.raw_I]
    · rw [← d, ← Thread.X_stationary (seam_sp y)]
      exact r.alongX
  · intro z hz
    have t := ((continuous_apply 0).continuousAt (x := seam z)).eventually
      (eventually_gt_nhds (show 0.003 < seam z 0 by rw [baseTime hz]; norm_num))
    exact (smoothSeam.continuous.continuousAt.eventually
      ((baseTarget hz).ev.and t)).mono fun y e => (h _ e.1).seam e.2

section
variable [Model.Solution] [BridgeAPI]

def operator (p : V 4) (g : MetricField) := output (kerr.plan p g)

lemma model_metric [GaugeAPI] [TransformAPI] {p : V 4}
    (hp : ‖p‖ < 1/100) (hz : z ∈ early) :
    (operator p (Model.g p)).g =ᶠ[𝓝 z] Model.g p := by
  have h := kerr.ideal hp
  have e : ∀ᶠ y in 𝓝 z, (kerr.plan p (Model.g p)).IdAt y :=
    (cover hz).elim (fun ht => Plan.earlyEv _ ht) (fun t => t.ev.mono fun _ => h.still)
  exact e.eventually_nhds.mono fun _ => Plan.stillMetric

lemma model_field [GaugeAPI] [TransformAPI] {p : V 4}
    (hp : ‖p‖ < 1/100) (hz : z ∈ Outer.base) :
    (operator p (Model.g p)).u =ᶠ[𝓝 z] Model.raw p :=
  (smoothSeam.continuous.continuousAt.eventually (baseTarget hz).ev).mono fun y ht =>
    ((kerr.ideal hp).paint ht).trans (Model.raw_eq_of_sp_eq _ (seam_sp y))

end

private lemma germ_congr {u v : Field} {k : ℕ} {b : ℝ}
    (e : ∀ z ∈ Outer.base, v =ᶠ[𝓝 z] u) (h : Outer.Small k u b) : Outer.Small k v b := by
  have eq {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {z} (hz : z ∈ Outer.base)
      (f : Raw → F) : bnorm k (f ∘ v) z = bnorm k (f ∘ u) z :=
    bnorm_congr ((e z hz).fun_comp f)
  exact ⟨fun z hz => (eq hz (legs ∘ Raw.A)).trans_le (h.e z hz),
    fun z hz => (eq hz (fun u i => (u.A i).lam)).trans_le (h.lam z hz),
    fun z hz => (eq hz (fun u i => (u.A i).γ)).trans_le (h.gam z hz),
    fun z hz => (congrArg (_ * ·) (eq hz Raw.A)).trans_le (h.a z hz),
    fun z hz => (congrArg (_ * ·) (eq hz Raw.r)).trans_le (h.r z hz)⟩

lemma close_model [Model.Solution] [BridgeAPI] [GaugeAPI] [TransformAPI]
    {p : V 4} {o : Output} {k : ℕ} {b : ℝ} (hp : ‖p‖ < 1/100)
    (h : Close k o (operator p (Model.g p)) b) : Close k o (model p) b :=
  ⟨fun z hz =>
    (bnorm2_congr ((EventuallyEq.refl _ o.g).sub (model_metric hp hz).symm)).trans_le (h.metric z hz),
    germ_congr (fun _ hz => (EventuallyEq.refl _ o.u).sub (model_field hp hz).symm) h.germ⟩

end

/-!
## Reading and writing jet norms
-/

namespace Sample

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {p : Sample} {f : Family E} {ρ : Rate Label} {a C : Hy ℝ}

lemma assemble (h₀ : BJet ρ a (fun _ => f 0) p.z)
    (hc : ∀ i, Ev (ContDiffAt ℝ ∞ (f i) p.z))
    (h : ∀ i j k, Ev (bnorm k (f i - f j) p.z ≤ ρ.d i j * a)) :
    BJet ρ a f p.z := by
  let cf i := (p.goodX.and (hc i)).mono fun t => contDiffAt_comp_recenter t.1 t.2
  refine ⟨cf, fun {k} hk => ?_⟩
  have d i j : JetAt Budget.base k (ρ.d i j * a)
      (fun v => f i (recenter p.z v) - f j (recenter p.z v)) 0 :=
    ⟨((cf i).and (cf j)).mono fun t => (t.1.sub t.2).of_le (WithTop.coe_le_coe.mpr le_top),
      Budget.bound_base.mpr <|
        .of_le (Eventually.of_forall fun _ => bnorm_nonneg k (f i - f j) p.z) (h i j k)⟩
  refine FJet.mk_same (fun i => ?_) d
  have b : ρ.d i 0 * a ≲ a := by simpa using (ρ.tiny i 0).bound.mul (Bound.rfl (x := a))
  exact (((d i 0).mono (Budget.bound_base.mpr b)).add
    ((h₀.finite hk).each 0)).congr (Eventually.of_forall fun _ =>
      Eventually.of_forall fun _ => (sub_add_cancel _ _).symm)

lemma read (hr : ρ.Full) (hf : BJet ρ a f p.z) (k : ℕ)
    (hC : Near atTop C) {i j : Label}
    (hd : Ev (0 ≤ ρ.d i j)) (ha : Ev (0 ≤ a)) :
    Ev (bnorm k (f i - f j) p.z ≤ C * ρ.d i j * a) := by
  obtain ⟨M, -, h⟩ : bnorm k (f i - f j) p.z ≲ ρ.d i j * a :=
    Budget.bound_base.mp ((hf.finite (hr k)).sub_jet i j).bound
  filter_upwards [h, hd, ha, hC.ev (eventually_ge_atTop M)] with _ h hd ha hm
  rw [abs_of_nonneg (mul_nonneg hd ha)] at h
  rw [mul_assoc]
  exact (le_abs_self _).trans (h.trans (mul_le_mul_of_nonneg_right hm (mul_nonneg hd ha)))

private lemma ds {u v : V 4 → E} {z} (hu : ContDiffAt ℝ ∞ u z) (hv : ContDiffAt ℝ ∞ v z) :
    fderiv ℝ (u-v) =ᶠ[𝓝 z] fderiv ℝ u - fderiv ℝ v := by
  have ev {g : V 4 → E} (h : ContDiffAt ℝ ∞ g z) :=
    (h.of_le (show 1 ≤ (∞ : ℕ∞ω) by simp)).eventually (by simp)
  exact ((ev hu).and (ev hv)).mono fun _ t =>
    fderiv_sub (t.1.differentiableAt one_ne_zero) (t.2.differentiableAt one_ne_zero)

lemma weight_iff {x : ℝ} (hx : 0 < x) (a b : ℝ) :
    x ^ (0.5 : ℝ) * a ≤ b ↔ a ≤ b * (√x)⁻¹ := by
  rw [show (0.5 : ℝ) = 1/2 by norm_num, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv,
    le_div_iff₀' (Real.sqrt_pos.mpr hx)]

private lemma split {u v : V 4 → E} {z} (hx : 0 < x z)
    (hu : ContDiffAt ℝ ∞ u z) (hv : ContDiffAt ℝ ∞ v z) {k : ℕ} {b : ℝ} :
    bnorm2 k 0.5 (u-v) z ≤ b ↔
      bnorm k (u-v) z ≤ b*1 ∧
      bnorm k (fderiv ℝ u - fderiv ℝ v) z ≤ b*1 ∧
      bnorm k (fderiv ℝ (fderiv ℝ u) - fderiv ℝ (fderiv ℝ v)) z ≤ b * (√(x z))⁻¹ := by
  have d := ds hu hv
  rw [bnorm2, max_le_iff, max_le_iff, bnorm_congr d,
    bnorm_congr (d.fderiv (𝕜 := ℝ)), bnorm_congr
      (ds (hu.fderiv_right (by simp)) (hv.fderiv_right (by simp))), weight_iff hx, mul_one]

lemma build (h₀ : Ribbon (p.test ρ) 2 (fun _ => f 0))
    (hc : ∀ i, Ev (ContDiffAt ℝ ∞ (f i) p.z))
    (h : ∀ i j k, Ev (bnorm2 k 0.5 (f i - f j) p.z ≤ ρ.d i j)) :
    Ribbon (p.test ρ) 2 f := by
  have d i j k := (((p.xPos.and (hc i)).and (hc j)).and (h i j k)).mono fun t =>
    (split t.1.1.1 t.1.1.2 t.1.2).mp t.2
  have cd i := (hc i).mono fun h => h.fderiv_right (m := ∞) (by simp)
  refine succ (assemble h₀.jet hc (fun i j k => (d i j k).mono fun t => t.1)) ?_
  refine succ (assemble h₀.fderiv.jet cd (fun i j k => (d i j k).mono fun t => t.2.1)) ?_
  exact toZero (assemble h₀.fderiv.fderiv.top (fun i =>
    (cd i).mono fun h => h.fderiv_right (by simp)) (fun i j k => (d i j k).mono fun t => t.2.2))

end Sample

structure Window (ρ : Rate Label) (k : ℕ) (i j : Label) (C : Hy ℝ) : Prop where
  full : ρ.Full
  top : Near atTop C
  pos : Ev (0 ≤ ρ.d i j)

namespace Window

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ρ : Rate Label} {k : ℕ} {i j : Label} {C : Hy ℝ}
  {p : Sample} {f : Family E} (w : Window ρ k i j C)
include w

lemma lo {n} (hf : Ribbon (p.test ρ) (n+1) f) :
    Ev (bnorm k (f i - f j) p.z ≤ C * ρ.d i j * 1) :=
  Sample.read w.full hf.jet k w.top w.pos (Eventually.of_forall fun _ => zero_le_one)

lemma hi (hf : Ribbon (p.test ρ) 0 f) :
    Ev (bnorm k (f i - f j) p.z ≤ C * ρ.d i j * p.w) :=
  Sample.read w.full hf.top k w.top w.pos
    (Eventually.of_forall fun _ => inv_nonneg.mpr (Real.sqrt_nonneg _))

lemma two (hf : Ribbon (p.test ρ) 2 f) :
    Ev (bnorm2 k 0.5 (f i - f j) p.z ≤ C * ρ.d i j) := by
  filter_upwards [w.lo hf, w.lo hf.fderiv, w.hi hf.fderiv.fderiv, p.xPos,
    Sample.smoothAt hf i, Sample.smoothAt hf j] with _ a b c x ci cj
  exact (Sample.split x ci cj).mpr ⟨a, b, c⟩

end Window

lemma Sample.inv_depth (p : Sample) (ρ : Rate Label) :
    BJet ρ (x p.z)⁻¹ (fun _ y => (x y)⁻¹) p.z := by
  have h : ContDiffAt ℝ ω (fun v : BCoord => (1 + v.2.1)⁻¹) 0 :=
    (contDiffAt_const.add contDiffAt_id.snd.fst).inv (by simp)
  have t : Jet0 ρ 1 (fun _ v => (1 + v.2.1)⁻¹) :=
    .of_near (.zero) (fun _ => .const _) (smooth_near_of_analytic h)
  exact ((TJet.weight _).mul t).of_mul_one.congr fun _ => p.goodX.mono fun hx =>
    (recenter_x hx).mono fun _ e => by dsimp only; rw [e, mul_inv]

lemma Window.topmost {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ρ : Rate Label} {k : ℕ} {i j : Label} {C : Hy ℝ}
    {p : Sample} {f : Family E} (w : Window ρ k i j C)
    (hf : Ribbon (p.test ρ) 0 (fun i y => x y • f i y)) :
    Ev ((x p.z) ^ (1.5 : ℝ) * bnorm k (f i - f j) p.z ≤ C * ρ.d i j) := by
  have e : BJet ρ ((x p.z)⁻¹ * p.w) f p.z :=
    ((p.inv_depth ρ).smul hf.top).congr fun _ => p.xNe.mono fun hx =>
      ((tendsto_recenter _).eventually (continuous_x.continuousAt.eventually
        (eventually_ne_nhds hx))).mono fun _ h => (inv_smul_smul₀ h _).symm
  filter_upwards [Sample.read w.full e k w.top w.pos
    (p.xPos.mono fun hx => by unfold Sample.w; positivity), p.xPos] with _ h hx
  rw [show (1.5 : ℝ) = 1+1/2 by norm_num, Real.rpow_add hx, Real.rpow_one, ← Real.sqrt_eq_rpow,
    ← le_div_iff₀' (mul_pos hx (Real.sqrt_pos.mpr hx)), div_eq_mul_inv, mul_inv]
  exact h

/-!
## Uniform outputs
-/

/-- Auxiliary guarantees for subsequent continuity arguments. We ask for
a little room around the points of certain smooth domains. -/
structure Plan.GuardAt (m : Plan) (z : V 4) (C : ℝ) : Prop extends m.Runs z where
  track : ∀ t ∈ Icc 0 (z 0), m.path (foot z) t ∈ reserve z
  mixable : ∀ y, dist (m.Y z) y ≤ C⁻¹ →
    ContDiffAt ℝ ∞ (Function.uncurry mix) (z, y) ∧
    x (mix z y) = x z + fade z * (x y - x z)

structure Plan.Guard (m : Plan) (C : ℝ) : Prop where
  ready : m.Ready
  robust : ∀ z ∈ InSlab, ∀ M, dist (m.g z) M ≤ C⁻¹ → M.IsSymm → Sliced M
  reaches : ∀ z, Target z → m.GuardAt z C

private lemma widen {E : Type*} [PseudoMetricSpace E]
    {C : Hy ℝ} {y y' : Hy E} {x : E}
    (hC : Near atTop C) (h : Near (𝓝 x) y) (h' : Ev (dist y y' ≤ C⁻¹)) :
    Near (𝓝 x) y' :=
  Tendsto.congr_dist h
    (squeeze_zero' (.of_forall fun _ => dist_nonneg) h' (tendsto_inv_atTop_zero.comp hC))

lemma Arrival.guardAt [GaugeAPI] {a : Setup} {p : Sample} (h : Arrival a p) (i : Label)
    {C : Hy ℝ} (hC : Near atTop C) :
    Ev ((a.m i).GuardAt p.z C) := by
  have mixable : Ev (∀ y, dist ((a.m i).Y p.z) y ≤ C⁻¹ →
      ContDiffAt ℝ ∞ (Function.uncurry mix) (p.z, y) ∧
      x (mix p.z y) = x p.z + fade p.z * (x y - x p.z)) :=
    ev_forall.mpr fun y => ev_imp.mpr fun hy =>
      (p.near.prodMk (widen hC (h.nearY i) hy)).ev (mixDiag p.xLt)
  filter_upwards [h.runs i, h.inReserve i, mixable] with _ r t m
  exact ⟨r, t, m⟩

namespace Setup

private structure Little (k : ℕ) (du : Field) (b : ℝ) (z : V 4) : Prop where
  e : bnorm k (fun y => legs (du y).A) z ≤ b
  lam : bnorm k (fun y i => ((du y).A i).lam) z ≤ b
  gam : bnorm k (fun y i => ((du y).A i).γ) z ≤ b
  a : (x z) ^ (0.5 : ℝ) * bnorm k (fun y => (du y).A) z ≤ b
  r : (x z) ^ (1.5 : ℝ) * bnorm k (fun y => (du y).r) z ≤ b

private lemma shift {k : ℕ} {du : Field} {b : ℝ}
    (h : ∀ z, Target z → Little k du b z) : Outer.Small k (du ∘ seam) b := by
  have lo {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Raw → E) (z) :
      bnorm k (f ∘ du ∘ seam) z = bnorm k (f ∘ du) (seam z) :=
    bnorm_add_time k (f ∘ du) _ _
  have hi {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Raw → E) (z) (a : ℝ) :
      (x z)^a * bnorm k (f ∘ du ∘ seam) z = (x (seam z))^a * bnorm k (f ∘ du) (seam z) := by
    rw [lo, seam_x]
  exact ⟨fun z hz => (lo (legs ∘ Raw.A) z).trans_le (h _ (baseTarget hz)).e,
    fun z hz => (lo (fun u i => (u.A i).lam) z).trans_le (h _ (baseTarget hz)).lam,
    fun z hz => (lo (fun u i => (u.A i).γ) z).trans_le (h _ (baseTarget hz)).gam,
    fun z hz => (hi Raw.A z _).trans_le (h _ (baseTarget hz)).a,
    fun z hz => (hi Raw.r z _).trans_le (h _ (baseTarget hz)).r⟩

variable [TransformAPI] [GaugeAPI] (a : Setup) {k : ℕ} {i j : Label} {C : Hy ℝ}

private lemma little (w : Window a.ρ k i j C) {p : Sample} (hp : Ev (Target p.z)) :
    Ev (Little k ((a.m i).paint - (a.m j).paint) (C * a.ρ.d i j) p.z) := by
  have h := a.arrive p hp
  filter_upwards [w.lo h.paint.legs, w.lo h.paint.lam, w.lo h.paint.gamma,
    w.hi h.paint.a, w.topmost (f := fun i y => ((a.m i).paint y).r) h.curvature, p.xPos]
    with _ e l g b r hx
  rw [mul_one] at e l g
  exact ⟨e, l, g, (Sample.weight_iff hx _ _).mpr b, r⟩

lemma results [CurvatureAPI] (w : Window a.ρ k i j C)
    (hv : ∀ i, Ev (∀ z ∈ InSlab, Valid (a.m i).g z))
    (hr : Ev (∀ z ∈ InSlab, ∀ M, dist ((a.m i).g z) M ≤ C⁻¹ → M.IsSymm → Sliced M))
    {p : Hy (V 4)} (hd : Ev ((a.m i).dst = Model.raw p)) :
    Ev ((a.m i).Guard C ∧ Good p (a.m i).g (output (a.m i)) ∧
      Close k (output (a.m i)) (output (a.m j)) (C * a.ρ.d i j)) := by
  have t : Ev (∀ z, Target z →
      (a.m i).GuardAt z C ∧ Little k ((a.m i).paint - (a.m j).paint) (C * a.ρ.d i j) z) :=
    ev_forall.mpr fun z => ev_imp.mpr fun hz =>
      let q : Sample := ⟨z, hz.mono fun h => h.slab⟩
      ((a.arrive q hz).guardAt i w.top).and (a.little w (p := q) hz)
  have s : Ev (∀ z ∈ early,
      (ContDiffAt ℝ ∞ (a.m i).metric z ∧ VacPoint (a.m i).metric z) ∧
      bnorm2 k 0.5 ((a.m i).metric - (a.m j).metric) z ≤ C * a.ρ.d i j) :=
    ev_forall.mpr fun z => ev_imp.mpr fun hz =>
      have h := a.onSlab hv ⟨z, hz.mono inside⟩ (hz.mono cover)
      ((Sample.smoothAt h.1 i).and (h.2 i)).and
        (w.two (f := fun i => (a.m i).metric) (p := ⟨z, hz.mono inside⟩) h.1)
  filter_upwards [t, s, hd, a.ready i, hr] with _ t s d r hr
  exact ⟨⟨r, hr, fun z h => (t z h).1⟩,
    good d ⟨fun z h => (s z h).1.1, fun z h => (s z h).1.2.1, fun z h => (s z h).1.2.2⟩
    (fun z h => (t z h).1.toRuns), fun z h => (s z h).2,
    shift (du := (a.m i).paint - (a.m j).paint) (fun z h => (t z h).2)⟩

end Setup

/-!
## Return to finite constants
-/

structure Packet where
  p : V 4
  g : Label → MetricField
  d : Label → Label → ℝ

structure Admits (n : ℕ) (δ : ℝ) (r : Packet) : Prop where
  param : ‖r.p‖ ≤ δ
  anchor : r.g 0 = Model.g r.p
  distance i j : r.d i j ∈ Icc 0 (δ+δ)
  vac i : VacuumOn ∞ InSlab (r.g i)
  close i j : InClose n (r.g i) (r.g j) (r.d i j)

variable [Model.Solution] [BridgeAPI]

def Result (k : ℕ) (C : ℝ) (r : Packet) : Prop :=
  (kerr.plan r.p (r.g 1)).Guard C ∧
  Good r.p (r.g 1) (operator r.p (r.g 1)) ∧
  Close k (operator r.p (r.g 1)) (operator r.p (r.g 2)) (C * r.d 1 2)

section
variable [GaugeAPI] [TransformAPI] [CurvatureAPI]

private lemma uniform (k : ℕ) {n : Hy ℕ} {C δ : Hy ℝ} {r : Hy Packet}
    (hn : Near atTop n) (hC : Near atTop C) (hd : δ ≺ 1)
    (h : Ev (Admits n δ r)) :
    Ev (Result k C r) := by
  let ρ : Rate Label := {
    orders := univ
    zero := mem_univ _
    d := r.d
    tiny i j := (Bound.of_le (h.mono fun t => (t.distance i j).1)
      (h.mono fun t => (t.distance i j).2)).trans_strict (hd.add hd)
  }
  have w : Window ρ k 1 2 C := ⟨fun _ => mem_univ _, hC, h.mono fun t => (t.distance 1 2).1⟩
  have hp : Near (𝓝 0) r.p := tendsto_zero_iff_norm_tendsto_zero.mpr <|
    near_zero_iff.mpr <|
      (Bound.of_le (h.mono fun _ => norm_nonneg _) (h.mono fun t => t.param)).trans_strict hd
  have h0 : Ev (r.g 0 = kerr.g r.p) := h.mono fun t => t.anchor
  have hg (q : Sample) : Ribbon (q.test ρ) 2 r.g := by
    refine Sample.build (((q.spot ρ).ref kerr hp).metric.congr fun _ =>
      h0.mono fun e => Eventually.of_forall (congrFun e)) (fun i =>
        (h.and q.slab).mono fun t => (t.1.vac i).smooth _ t.2) ?_
    intro i j m
    filter_upwards [h, q.slab, hn.ev (eventually_ge_atTop m)] with _ h z b
    exact (bnorm2_mono b).trans (h.close i j _ z)
  have hr i : Ev (∀ z ∈ InSlab, ∀ M, dist (r.g i z) M ≤ C⁻¹ → M.IsSymm → Sliced M) := by
    refine ev_forall.mpr fun z => ev_imp.mpr fun hz =>
      ev_forall.mpr fun M => ev_imp.mpr fun hM => ?_
    let q : Sample := ⟨z, hz⟩
    have hx := (q.spot ρ).inp kerr hp (hg q) h0
    have near := hx.near
    simp only [Sample.center] at near
    exact (widen hC (Sample.limits (hg q) near i) hM).ev hx.sliced.eventually_symm
  have hv i : Ev (∀ z ∈ InSlab, Valid (r.g i) z) := by
    have hs : Ev (∀ z ∈ InSlab, Sliced (r.g i z)) := by
      filter_upwards [hr i, h, hC.ev (eventually_ge_atTop 0)] with _ hr h hC z hz
      exact hr z hz _ (by rw [dist_self]; exact inv_nonneg.mpr hC) ((h.vac i).symm _ hz)
    filter_upwards [h, hs] with _ h hs z hz
    have ev := Plan.slabOpen.eventually_mem hz
    exact ⟨⟨hz.2.1, lt_trans hz.2.2 (by norm_num)⟩, (h.vac i).smooth _ hz, ev.mono hs,
      ev.mono (h.vac i).ricci⟩
  exact (kerr.setup hp w.full hg h0 hv).results (p := r.p) w hv (hr 1) (Eventually.of_forall fun _ => rfl)

structure Constants (k n : ℕ) (C δ : ℝ) : Prop where
  order : max k 5 ≤ n
  Cpos : 0 < C
  δpos : 0 < δ
  small : δ < 1/100
  result : ∀ r, Admits n δ r → Result k C r

lemma constants (k : ℕ) : ∃ n C δ, Constants k n C δ := by
  obtain ⟨n, hn⟩ := exists_near (atTop (α := ℕ))
  obtain ⟨C, hC⟩ := exists_near (atTop (α := ℝ))
  obtain ⟨δ, s⟩ := exists_near (𝓝[>] (0 : ℝ))
  have hd := s.mono nhdsWithin_le_nhds
  let : Nonempty Packet := ⟨⟨0, 0, 0⟩⟩
  have h : Ev (∀ r, Admits n δ r → Result k C r) :=
    ev_forall.mpr fun _ => ev_imp.mpr (uniform k hn hC (near_zero_iff.mp hd))
  have e : Ev (Constants k n C δ) := by
    filter_upwards [hn.ev (eventually_ge_atTop (max k 5)), hC.ev (eventually_gt_atTop 0),
      s.mem self_mem_nhdsWithin, hd.ev_lt (.const _) (by norm_num : (0 : ℝ) < 1/100), h]
      with _ a b c d h
    exact ⟨a, b, c, d, h⟩
  obtain ⟨_, m⟩ := e.exists
  exact ⟨_, _, _, m⟩

end

omit [Model.Solution] [BridgeAPI] in
lemma Close.weaken {k : ℕ} {o o'} {a b} (h : Close k o o' a) (e : a ≤ b) : Close k o o' b :=
  ⟨fun z hz => (h.metric z hz).trans e, fun z hz => (h.germ.e z hz).trans e,
    fun z hz => (h.germ.lam z hz).trans e, fun z hz => (h.germ.gam z hz).trans e,
    fun z hz => (h.germ.a z hz).trans e, fun z hz => (h.germ.r z hz).trans e⟩

namespace Constants

variable {k n : ℕ} {C δ : ℝ} {p : V 4} {g g' : MetricField}

lemma modelOK (h : Constants k n C δ) (hp : ‖p‖ ≤ δ) : InputOK n δ p (Model.g p) :=
  have v {z} (hz : z ∈ InSlab) := valid_template (T := kerr) (hp.trans_lt h.small) hz
  ⟨⟨fun _ hz => (v hz).smooth, fun _ hz => (v hz).sliced.self_of_nhds.isSymm,
    fun _ hz => (v hz).ricci.self_of_nhds⟩,
    fun _ _ => by rw [sub_self, bnorm2_zero]; exact h.δpos.le⟩

lemma triangle (h : Constants k n C δ) (hp : ‖p‖ ≤ δ)
    (a : InputOK n δ p g) (b : InputOK n δ p g') : InClose n g g' (δ+δ) := by
  intro z hz
  have s {g} (a : InputOK n δ p g) :=
    (a.1.smooth z hz).of_le (show (n : ℕ∞ω)+2 ≤ ∞ from WithTop.coe_le_coe.mpr le_top)
  exact (bnorm2_triangle (lt_trans hz.2.2 (by norm_num)) (s a) (s (h.modelOK hp)) (s b)).trans
    (add_le_add (a.2 z hz) ((bnorm2_sub_comm ..).trans_le (b.2 z hz)))

lemma compare (h : Constants k n C δ) (hp : ‖p‖ ≤ δ)
    (a : InputOK n δ p g) (b : InputOK n δ p g') {d} (d₀ : 0 ≤ d) (c : InClose n g g' d) :
    (kerr.plan p g).Guard C ∧
    Good p g (operator p g) ∧ Close k (operator p g) (operator p g') (C * d) := by
  let r : Packet := {
    p := p
    g i := if i = 0 then Model.g p else if i = 1 then g else g'
    d i j := if i = 1 ∧ j = 2 then min d (δ+δ) else δ+δ
  }
  have o i : InputOK n δ p (r.g i) := by
    change InputOK _ _ _ (if _ then _ else _)
    split
    · exact h.modelOK hp
    · split
      · exact a
      · exact b
  have m : Admits n δ r := by
    refine ⟨hp, rfl, fun i j => ?_, fun i => (o i).1, fun i j => ?_⟩
    · have e := add_nonneg h.δpos.le h.δpos.le
      change (if _ then _ else _) ∈ _
      split
      · exact ⟨le_min d₀ e, min_le_right ..⟩
      · exact ⟨e, le_rfl⟩
    · have t := h.triangle hp (o i) (o j)
      change InClose _ _ _ (if _ then _ else _)
      split
      · next e =>
          rcases e with ⟨rfl, rfl⟩
          exact fun z hz => le_min (c z hz) (t z hz)
      · exact t
  obtain ⟨j, u, v⟩ := h.result r m
  exact ⟨j, u, v.weaken (mul_le_mul_of_nonneg_left (min_le_left d _) h.Cpos.le)⟩

end Constants

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Recolor
