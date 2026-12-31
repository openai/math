module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Recolor.Spec
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.CartanBridgeAPI
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Recolor.Estimates
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEParam
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsMetricBasic
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.SecantTools

/-!
# Gauge preparation theorem, with interior secant clause

Follows `Recolor.Estimates`; here we prove interior secant convergence
and conclude `PreparationAPI`.

## Local smooth dependence in gauge preparation

Pass convergence of interpolations through the construction, retaining
one derivative. Since we only use this for secant convergence at a fixed
interior point, no depth-uniform estimates on this interpolation are needed.
Its inputs away from the ends do **not** need to satisfy the field equations.

`TestPath`: paths of slab metrics converging in joint C⁴ near parameter zero;
the inputs along the parameter-zero section are such that the guard estimates
of `Recolor.Estimates` hold there. On such paths:

1. Curvature lift and source converge in joint C².
2. Limit ODE flow lives up to target: continuation using compact reserve bounds
   up to that time for the approximants, and local continuous dependence.
3. Then get joint C² convergence of endpoint fields by interior ODE theory.
4. Final outputs converge in joint C¹.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false

noncomputable section
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix

section
namespace Kerr.Recolor

open Filter Set
open scoped Topology ContDiff
open scoped Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise SmoothBranching.FastCLM
sb_fix_matrix
open SmoothBranching.Cartan SmoothBranching.CEFE

variable {ι : Type} {l : Filter ι}

structure TestPath (l : Filter ι) where
  T : Template
  p : V 4
  small : ‖p‖ < 1/100
  g : ℝ → MetricField
  seq : ι → ℝ → MetricField
  conv : ∀ z ∈ InSlab, TendsCAt 4 l (fun i w => seq i w.2 w.1) (fun w => g w.2 w.1) (z, 0)
  C : ℝ
  pos : 0 < C
  guard : ∀ᶠ i in l, (T.plan p (seq i 0)).Guard C

namespace TestPath
open SmoothBranching.Extensions

variable (w : TestPath l)

def m0 (s : ℝ) := w.T.plan w.p (w.g s)
def m (i : ι) (s : ℝ) := w.T.plan w.p (w.seq i s)

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Joint Cᵏ convergence. Parameter on right. -/
abbrev Pass (k : ℕ∞ω) (z : E) (op : Plan → E → F) : Prop :=
  TendsCAt k l (fun i v => op (w.m i v.2) v.1) (fun v => op (w.m0 v.2) v.1) (z, 0)

lemma Pass.point {w : TestPath l} {k : ℕ∞ω} {z : E} {op : Plan → E → F}
    (h : w.Pass k z op) :
    Tendsto (fun i => op (w.m i 0) z) l (𝓝 (op (w.m0 0) z)) :=
  h.tendsto_apply (y := fun _ => (z, 0)) tendsto_const_nhds

end

lemma Pass.gauge {w : TestPath l} {z : V 4} {k : ℕ∞ω}
    {src : Plan → Field} {H : Plan → V 4 → Mat 6 6}
    (hs : w.Pass k z src) (hh : w.Pass (k+1) z H)
    (hg : IsGauge (H (w.m0 0) z)) :
    w.Pass k z (fun m => gaugeRaw (src m) (H m)) :=
  ((hh.of_le le_self_add).prodMk ((TendsCAt.pi fun i => hh.pd_slice i le_rfl).prodMk hs)).post
    (cd_gaugeRawAt contDiffAt_fst hg contDiffAt_snd.fst contDiffAt_snd.snd)

lemma safe : ∀ᶠ i in l, (w.m i 0).Guard w.C := w.guard

/-! ## Source -/

variable {z : V 4}
lemma gPass (hz : z ∈ InSlab) : w.Pass 4 z Plan.g := w.conv z hz

lemma sliced [l.NeBot] (hz : z ∈ InSlab) : Sliced ((w.m0 0).g z) := by
  have tg := (w.gPass hz).point
  have symm : ((w.m0 0).g z).IsSymm := by
    refine tendsto_nhds_unique_of_eventuallyEq tg.matrix_transpose tg (w.safe.mono ?_)
    intro i h
    dsimp only
    rw [← (h.ready.sndSrc hz).metric, ← Raw.metric_conn]
    exact isSymm_metric _
  obtain ⟨i, hi, hi'⟩ := (w.safe.and (tg (Metric.closedBall_mem_nhds _ (inv_pos.mpr w.pos)))).exists
  exact hi.robust z hz _ hi' symm

section
variable (hz : z ∈ InSlab)
include hz

lemma ok : OK w.p z :=
  ⟨w.small, lt_trans (by norm_num) hz.2.1, lt_trans hz.2.2 (by norm_num)⟩

omit hz in
lemma coords (z : V 4) {k} : w.Pass k z (fun _ y => y) := tendsCAt_fst

lemma depth : w.Pass 4 z (fun _ => x) :=
  (w.coords z).post (contDiffAt_x (w.ok hz).lt)

lemma phys : w.Pass 4 z (fun m => physical m.g) :=
  ((w.depth hz).post ((contDiffAt_id.pow 2).inv (pow_ne_zero _ hz.2.1.ne'))).smul (w.gPass hz)

variable [l.NeBot]

lemma frame : Framed ((w.m0 0).g) (tetrad (w.m0 0).g) 4 z :=
  have s := (Plan.slabOpen.eventually_mem hz).mono fun _ => w.sliced
  have c := (w.gPass hz).contDiffAt.comp (f := fun y => (y, 0)) z (contDiffAt_id.prodMk contDiffAt_const)
  Framed.slice c s

lemma det : (((w.m0 0).g) z).det ≠ 0 := (w.sliced hz).det_ne

lemma inv : w.Pass 4 z (fun m y => (m.g y)⁻¹) :=
  (w.gPass hz).post (contDiffAt_id.matrix_inv (w.det hz))

lemma tetradPass : w.Pass 4 z (fun m => tetrad m.g) :=
  (w.gPass hz).post (w.sliced hz).contDiffAt_sliceCoframe

lemma christ : w.Pass 3 z (fun m => Coord.christ m.g) :=
  (w.gPass hz).christ_slice le_rfl (w.det hz)

lemma dPass : w.Pass 2 z (fun m => (capOf m.g).d) :=
  ((w.depth hz).of_le (by decide)).smul
    ((w.phys hz).riemann_slice le_rfl ((w.sliced hz).smul (inv_pos.mpr (pow_pos hz.2.1 _))).det_ne)

lemma ricci : w.Pass 2 z (fun m => Coord.ricci m.g) := by
  have r := (w.gPass hz).riemannUp_slice (k := 2) le_rfl (w.det hz)
  exact TendsCAt.pi fun i => TendsCAt.pi fun j => TendsCAt.sum (s := Finset.univ) fun k _ =>
    (((r.apply k).apply i).apply k).apply j

lemma scalar : w.Pass 2 z (fun m => Coord.scalar m.g) :=
  TendsCAt.sum fun i _ => TendsCAt.sum fun j _ =>
    (((w.inv hz).of_le (by decide)).matrix_elem i j).mul ((w.ricci hz).matrix_elem i j)

lemma schouten : w.Pass 2 z (fun m => Coord.schouten m.g) :=
  tendsCAt_fixed.smul <| (w.ricci hz).sub <|
    ((w.scalar hz).post (contDiffAt_id.div_const _)).smul ((w.gPass hz).of_le (by decide))

lemma grad : w.Pass 3 z (fun m => Coord.gradUp m.g x) :=
  (((w.inv hz).of_le (by decide)).prodMk
    (TendsCAt.pi fun i => (w.depth hz).pd_slice i le_rfl)).post
    (contDiffAt_fst.matrix_mulVec contDiffAt_snd)

lemma hess : w.Pass 2 z (fun m => Coord.hessian m.g x) := by
  have c := (w.christ hz).of_le (by decide : (2 : ℕ∞ω) ≤ 3)
  have d (i) := (w.depth hz).pd_slice (k := 3) i le_rfl
  exact TendsCAt.pi fun i => TendsCAt.pi fun j =>
    ((d j).pd_slice (k := 2) i le_rfl).sub (TendsCAt.sum (s := Finset.univ) fun a _ =>
      (((c.apply a).apply i).apply j).mul ((d a).of_le (by decide)))

lemma canon : w.Pass 2 z (fun m => canonical m.g) := by
  have g := (w.gPass hz).of_le (by decide : (2 : ℕ∞ω) ≤ 4)
  have t := (w.tetradPass hz).of_le (by decide : (2 : ℕ∞ω) ≤ 4)
  have dt := TendsCAt.pi fun i => (w.tetradPass hz).pd_slice (k := 2) i (by decide)
  have c := (w.christ hz).of_le (by decide : (2 : ℕ∞ω) ≤ 3)
  exact ((g.prodMk t).prodMk ((w.schouten hz).prodMk (c.prodMk dt))).post
    (cd_buildSlot contDiffAt_fst.fst (w.det hz) contDiffAt_fst.snd (w.frame hz).det
      contDiffAt_snd.fst contDiffAt_snd.snd.fst contDiffAt_snd.snd.snd)

lemma tractor : w.Pass 2 z (fun m => canonI m.g (tetrad m.g) x) := by
  have g := (w.gPass hz).of_le (by decide : (2 : ℕ∞ω) ≤ 4)
  have t := (w.tetradPass hz).of_le (by decide : (2 : ℕ∞ω) ≤ 4)
  have d := (w.depth hz).of_le (by decide : (2 : ℕ∞ω) ≤ 4)
  have n := (w.grad hz).of_le (by decide : (2 : ℕ∞ω) ≤ 3)
  exact ((g.prodMk t).prodMk (((w.schouten hz).prodMk d).prodMk (n.prodMk (w.hess hz)))).post
    (cd_buildISlot contDiffAt_fst.fst (w.det hz) contDiffAt_fst.snd
      contDiffAt_snd.fst.fst contDiffAt_snd.fst.snd contDiffAt_snd.snd.fst contDiffAt_snd.snd.snd)

lemma plainPass : w.Pass 2 z (fun m => plain m.g) := by
  have n : (coframe (canonical (w.m0 0).g z)).det ≠ 0 :=
    (w.frame hz).canon_coframe.symm ▸ (w.frame hz).det
  rw [show (fun m : Plan => plain m.g) = (fun m y => pack (canonical m.g y)
    (canonI m.g (tetrad m.g) x y) ((capOf m.g).d y)) from
    funext fun _ => funext fun _ => make_zero ..]
  exact ((w.canon hz).prodMk ((w.tractor hz).prodMk (w.dPass hz))).post
    (cd_pack contDiffAt_fst n contDiffAt_snd.fst contDiffAt_snd.snd)

lemma normalPass : w.Pass 3 z (fun m => normal m.g) :=
  (((w.tetradPass hz).of_le (by decide)).prodMk (w.grad hz)).post
    (contDiffAt_fst.matrix_mulVec contDiffAt_snd)

variable [BridgeAPI]

lemma start : w.Pass 3 z (fun m => w.T.startGauge w.p m.g) := by
  have k : (3 : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have n := (w.T.valid (w.ok hz) hz.2.1).cd_normal.of_le k
  have c : w.Pass 3 z (fun m => w.T.correction w.p m.g) :=
    (((w.depth hz).of_le (by decide)).post (cd_trim.of_le k).contDiffAt).smul
      (((w.coords z).post n).sub (w.normalPass hz))
  exact (((w.coords z).post ((w.T.cdAlign (w.ok hz)).of_le k)).prodMk c).post
    (contDiffAt_fst.matrix_mul
      (cd_parabolic contDiffAt_const one_ne_zero contDiffAt_const contDiffAt_snd))

lemma src : w.Pass 2 z Plan.src :=
  (w.plainPass hz).gauge (w.start hz) (w.T.gauge_start (w.ok hz) _)

lemma conn : w.Pass 2 z (fun m => rawConn m.src) :=
  (w.src hz).post (cd_rawconn contDiffAt_id)

lemma src_det : (coframe (rawConn (w.m0 0).src z)).det ≠ 0 := by
  have tg : w.Pass 2 z (fun m y => metric (rawConn m.src y)) :=
    (w.conn hz).post (cd_metric contDiffAt_id)
  have e : metric (rawConn (w.m0 0).src z) = (w.m0 0).g z :=
    tendsto_nhds_unique_of_eventuallyEq tg.point (w.gPass hz).point <|
      w.safe.mono fun _ h => (Raw.metric_conn _).trans (h.ready.sndSrc hz).metric
  have d := w.det hz
  rw [← e, rawConn, Raw.metric_conn, Raw.metric, det_pull] at d
  rw [rawConn, Raw.coframe_conn]
  exact fun h => d (by rw [h, zero_pow (by decide), zero_mul])

/-! ## ODE -/

omit [BridgeAPI] [l.NeBot] in
lemma B : w.Pass 2 z Plan.B := by
  have c := (w.T.sound (w.ok hz)).conn_regular.cd
  exact (w.coords z).post ((cd_evalOne c (Thread.contDiffAt_X (w.ok hz).lt)).of_le
    (WithTop.coe_le_coe.mpr le_top))

end

variable [l.NeBot] [BridgeAPI]

variable {q : Plan.Total}

lemma field (hq : q ∈ Plan.domain) :
    TendsCAt 2 l (fun i v => (w.m i v.1).field v.2)
      (fun v => (w.m0 v.1).field v.2) (0, q) := by
  have start := tendsCAt_id (l := l) (x := ((0 : ℝ), q)) (n := 2)
  have a := (start.snd.snd.snd.fst.prodMk start.fst).andThen (w.conn hq.2)
  have thr := start.snd.post (Thread.contDiffAt_flow contDiffAt_fst contDiffAt_snd.fst hq.1.wx.2)
  have b := (thr.prodMk start.fst).andThen (w.B hq.1.flow)
  exact tendsCAt_fixed.prodMk <|
    (a.prodMk (b.prodMk start.snd.snd.snd.snd)).post
      (cd_cartanField contDiffAt_fst (w.src_det hq.2) contDiffAt_snd.fst contDiffAt_snd.snd)

omit [BridgeAPI] [l.NeBot] in
private lemma regular {m : ℝ → Plan} {v : ℝ × Plan.Total}
    (hv : v.2 ∈ Plan.domain) (h : ContDiffAt ℝ 2 (fun u => (m u.1).field u.2) v) :
    v.2 ∈ (m v.1).regular :=
  ⟨hv, (h.of_le (by decide : (1 : ℕ∞ω) ≤ 2)).comp
    (f := fun c => (v.1, c)) v.2 (contDiffAt_const.prodMk contDiffAt_id)⟩

lemma evRegular0 (hq : q ∈ Plan.domain) :
    ∀ᶠ v in 𝓝 (0, q), v.2 ∈ (w.m0 v.1).regular :=
  ((continuous_snd.continuousAt.eventually (Plan.domainOpen.eventually_mem hq)).and
    ((w.field hq).contDiffAt.eventually (by decide))).mono fun _ h => regular h.1 h.2

lemma evRegular (hq : q ∈ Plan.domain) :
    ∀ᶠ v in l ×ˢ 𝓝 (0, q), v.2.2 ∈ (w.m v.1 v.2.1).regular := by
  filter_upwards [tendsto_snd.eventually
    (continuous_snd.continuousAt.eventually (Plan.domainOpen.eventually_mem hq)),
    (w.field hq).eventually_contDiffAt le_rfl (by decide)] with v hv c
  exact regular hv c

lemma path {y : V 4} {t : ℝ} (ht : t ∈ (w.m0 0).life y) :
    w.Pass 2 (y, t) (fun m v => m.path v.1 v.2) := by
  have d u (hu : u ∈ uIcc 0 t) :
      (u, (w.m0 0).evolution.flow 0 (Plan.start y) u) ∈ Plan.domain :=
    ((w.m0 0).good.finish ((w.m0 0).good.uIcc_life ht hu)).1
  have flow := (tendsCAt_flowMap_param (l := l) (k := 2) (a := 0)
    (s := 0) (t := t) (x := Plan.start y)
    (D := fun s => (w.m0 s).regular) (D' := fun i s => (w.m i s).regular)
    (v := fun s => (w.m0 s).field) (w := fun i s => (w.m i s).field)
    ht (.of_forall fun _ => Plan.good _) (.of_forall fun _ => Plan.good _)
    (by decide) (by decide)
    (fun u hu => w.evRegular0 (d u hu)) (fun u hu => w.evRegular (d u hu))
    (fun u hu => w.field (d u hu))).1
  have init := tendsCAt_id (l := l) (x := ((y, t), (0 : ℝ))) (n := 2)
  have args := init.snd.prodMk
    (init.fst.post (Plan.argsCd.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt)
  exact (args.andThen flow).snd

variable (hz : Target z)
include hz

lemma alive : z 0 ∈ (w.m0 0).life (foot z) := by
  have h0 := left_mem_Icc.mpr hz.pos.le
  have reg : Plan.domain ⊆ (w.m0 0).regular :=
    fun _ h => (w.evRegular0 h).self_of_nhds
  refine (w.m0 0).good.subset_life_of_isCompact
    (K := {foot z} ×ˢ reserve z) isPreconnected_Icc h0 ?_
    (isCompact_singleton.prod (compactReserve z)) ?_ ?_ (right_mem_Icc.mpr hz.pos.le)
  · exact reg ⟨hz.atFoot h0, (Thread.flow_zero (foot z)) ▸ (hz.atFoot h0).flow⟩
  · rintro ⟨t, y, d⟩ ⟨ht, hy, hd⟩
    obtain rfl : y = foot z := hy
    exact reg ⟨hz.atFoot ht, reserveSlab hz hd⟩
  · intro t ht hl
    rw [(w.m0 0).flow hl]
    exact ⟨rfl, (compactReserve z).isClosed.mem_of_tendsto
      (w.path hl).point (w.safe.mono fun _ h => (h.reaches z hz).track t ht)⟩

lemma endState : w.Pass 2 z Plan.endState := by
  have init := tendsCAt_id (l := l) (x := (z, (0 : ℝ))) (n := 2)
  have arg := init.fst.post
    ((hz.cdFoot.of_le (WithTop.coe_le_coe.mpr le_top)).prodMk CEFE.Recolor.March.cd_time)
  exact (arg.prodMk init.snd).andThen (w.path (w.alive hz))

lemma Y : w.Pass 2 z Plan.Y := (w.endState hz).fst
lemma H : w.Pass 2 z Plan.H := (w.endState hz).snd
lemma slab : (w.m0 0).Y z ∈ InSlab := ((w.m0 0).dom (w.alive hz)).2

/-! ## Painting and interpolation -/

lemma gauge [GaugeAPI] : IsGauge ((w.m0 0).H z) := by
  have e : ∀ᶠ i in l, IsGauge ((w.m i 0).H z) :=
    w.safe.mono fun _ h => (h.reaches z hz).toRuns.gauge
  have t := (w.H hz).point
  have s : (w.m0 0).H z *ᵥ X ∈ Submodule.span ℝ ({X} : Set (V 6)) :=
    (Submodule.closed_of_finiteDimensional _).mem_of_tendsto (t.matrix_mulVec tendsto_const_nhds)
      (e.mono fun _ h => Submodule.mem_span_singleton.mpr (h.line.imp fun _ => Eq.symm))
  exact ⟨tendsto_nhds_unique_of_eventuallyEq
    ((t.matrix_transpose.matrix_mul tendsto_const_nhds).matrix_mul t) tendsto_const_nhds
    (e.mono fun _ h => h.iso), (Submodule.mem_span_singleton.mp s).imp fun _ => Eq.symm⟩

omit hz [l.NeBot] [BridgeAPI] in
lemma Pass.jac {w : TestPath l} {op : Plan → V 4 → V 4}
    (h : w.Pass 2 z op) : w.Pass 1 z (fun m => jacmat (op m)) :=
  TendsCAt.pi fun i => TendsCAt.pi fun j => (h.pd_slice (k := 1) j le_rfl).apply i

lemma paint [GaugeAPI] : w.Pass 1 z Plan.paint := by
  have y := w.Y hz
  have e := (y.prodMk tendsCAt_snd).andThen (w.src (w.slab hz))
  have p : w.Pass 1 z (fun m => pullRaw m.src m.Y) :=
    (y.jac.prodMk (e.of_le (by decide))).post (cd_pullRawAt contDiffAt_fst contDiffAt_snd)
  exact p.gauge (w.H hz) (w.gauge hz)

omit hz [BridgeAPI] in
private lemma fade_mem (z : V 4) : fade z ∈ Icc 0 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma slide : w.Pass 2 z Plan.slide ∧ (w.m0 0).slide z ∈ InSlab := by
  obtain ⟨i, hi, hy⟩ := (w.safe.and ((w.Y hz).point
    (Metric.closedBall_mem_nhds _ (inv_pos.mpr w.pos)))).exists
  obtain ⟨c, d⟩ := (hi.reaches z hz).mixable _ hy
  refine ⟨((w.coords z).prodMk (w.Y hz)).post
    (c.of_le (WithTop.coe_le_coe.mpr le_top)), ?_, ?_⟩
  · exact (convex_Ioo ..).add_smul_sub_mem hz.slab.1 (w.slab hz).1 (fade_mem z)
  · rw [Plan.slide, d]
    exact (convex_Ioo ..).add_smul_sub_mem hz.slab.2 (w.slab hz).2 (fade_mem z)

variable [GaugeAPI]

lemma factorPass : w.Pass 2 z (fun m => factor ∘ m.H) :=
  (w.H hz).post (cd_factor contDiffAt_id (w.gauge hz).factor_ne)

lemma factor_pos : 0 < factor ((w.m0 0).H z) := by
  have t := (w.factorPass hz).point.mul
    (continuous_x.continuousAt.tendsto.comp (w.Y hz).point)
  have d := tendsto_nhds_unique_of_eventuallyEq t tendsto_const_nhds
    (w.safe.mono fun _ h => (h.reaches z hz).toRuns.depth)
  exact pos_of_mul_pos_left (d.symm ▸ hz.slab.2.1) (w.slab hz).2.1.le

lemma stretch_pos : 0 < (w.m0 0).stretch z :=
  (convex_Ioi (0 : ℝ)).add_smul_sub_mem
    (show (0 : ℝ) < 1 from zero_lt_one) (inv_pos.mpr (w.factor_pos hz)) (fade_mem z)

lemma stretch : w.Pass 2 z Plan.stretch :=
  tendsCAt_fixed.add (((w.coords z).post
    ((smoothFade.of_le (show (2 : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)).contDiffAt)).mul
    (((w.factorPass hz).post (contDiffAt_id.inv (w.factor_pos hz).ne')).sub tendsCAt_fixed))

lemma metric : w.Pass 1 z Plan.metric := by
  obtain ⟨c, hc⟩ := w.slide hz
  have g := (c.prodMk tendsCAt_snd).andThen ((w.gPass hc).of_le (by decide))
  have p := ((g.of_le (by decide)).prodMk c.jac).post (contDiffAt_fst.pull contDiffAt_snd)
  exact (((w.stretch hz).of_le (by decide)).post
    ((contDiffAt_id.inv (w.stretch_pos hz).ne').pow _)).smul p

omit hz

lemma metricEarly (hz : z ∈ early) : w.Pass 1 z Plan.metric := by
  rcases cover hz with e | e
  · have s : ∀ᶠ v in 𝓝 (z, (0 : ℝ)), v.1 0 < 0.002 :=
      ((continuous_apply 0).comp continuous_fst).continuousAt.eventually (eventually_lt_nhds e)
    refine ((w.gPass (inside hz)).of_le (by decide)).congr ?_ ?_
    · exact (tendsto_snd.eventually s).mono fun _ h => (Plan.stillMetric (Plan.earlyEv _ h)).symm
    · exact s.mono fun _ h => (Plan.stillMetric (Plan.earlyEv _ h)).symm
  · exact w.metric e

lemma rawBase (hz : z ∈ Outer.base) : w.Pass 1 z (fun m => (output m).u) := by
  have i := tendsCAt_id (x := (z, (0 : ℝ))) (n := 1) (l := l)
  exact ((i.fst.post ((smoothSeam.of_le (by simp)).contDiffAt)).prodMk i.snd).andThen
    (w.paint (baseTarget hz))

end TestPath
end Kerr.Recolor
end

/-! ## Interpolation and final theorem -/

section
namespace Kerr.Recolor

open Filter Set
open scoped Topology ContDiff
open SmoothBranching.CEFE SmoothBranching.Cartan

open SmoothBranching.Ultra SmoothBranching.PRS
open scoped Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastCLM
sb_fix_matrix

/-- Test a field operator on lines through admissible inputs and retain
only smoothness to first order at one output point. -/
lemma interpolate {E F G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {k : ℕ} {D : Set E} {P : (E → F) → Prop} {θ : Quad}
    {f : Hy (Four → E → F)} (hadm : Ev (∀ a, P (f a)))
    (smooth : ∀ z ∈ D, θ.SmoothAt k f (Quad.limitFn f) z)
    (A : (E → F) → E → G) (x : E)
    (pass : ∀ (g : ℝ → E → F) (seq : UIdx → ℝ → E → F),
      (∀ᶠ i in uf, P (seq i 0)) →
      (∀ z ∈ D, TendsCAt k uf (fun i v => seq i v.2 v.1) (fun v => g v.2 v.1) (z, 0)) →
      TendsCAt 1 uf (fun i v => A (seq i v.2) v.1) (fun v => A (g v.2) v.1) (x, 0)) :
    θ.Smooth (fun a => A (f a) x) := by
  let g (s : ℝ) := Quad.limitFn f + s • θ.secFn f true
  let r (v : ℝ × E) := A (g v.1) v.2
  have h (i : Bool) : SecantAt 0 uf (@θ.ε)
      (fun j => A (@f j (i, false))) (fun j => A (@f j (i, true)))
      (A (g 0)) (fun y => fderiv ℝ r (0, y) (1, 0)) x := by
    let seq (j : UIdx) (s : ℝ) :=
      @f j (i, false) + s • ((@θ.ε j)⁻¹ • (@f j (i, true) - @f j (i, false)))
    have e j : seq j 0 = @f j (i, false) := by simp only [seq, zero_smul, add_zero]
    have cin z (hz : z ∈ D) :
        TendsCAt k uf (fun j v => seq j v.2 v.1) (fun v => g v.2 v.1) (z, 0) := by
      have s := smooth z hz
      have eq : θ.secFn f i =ᶠ[𝓝 z] θ.secFn f true :=
        s.eventually.mono fun _ hy => hy.smooth.sec_const i true
      have t := ((s.secant i).congr_lim .rfl eq).tendsCAt_line 0
      exact ((tendsCAt_id (x := (z, (0 : ℝ)))).snd.prodMk tendsCAt_fst).andThen t
    have a := pass g seq (by simpa only [e] using! hadm.mono fun h => h (i, false)) cin
    have s := SecantAt.path (k := 0) θ.step
      (((tendsCAt_id (x := ((0 : ℝ), x))).snd.prodMk tendsCAt_fst).andThen a)
      le_rfl (by decide)
    refine s.congr_eventually (.of_forall fun p => congrFun (congrArg A (e _)) _) ?_
    filter_upwards [tendsto_fst.eventually θ.step.ne] with p hp
    dsimp only [seq]
    rw [smul_inv_smul₀ hp, add_sub_cancel]
  refine Quad.Smooth.of_near (x := A (g 0) x) (v := fderiv ℝ r (0, x) (1, 0)) ?_ ?_
  · rintro ⟨i, _|_⟩
    · exact (h i).base.tendsto_apply tendsto_const_nhds
    · exact (h i).right.tendsto_apply tendsto_const_nhds
  · exact fun i => (h i).tendsto_slope

variable [Model.Solution] [BridgeAPI] [GaugeAPI] [TransformAPI]
  {k n : ℕ} {C δ : ℝ} {p : V 4}

lemma Constants.prepares (h : Constants k n C δ) (hp : ‖p‖ ≤ δ) :
    Prepares k n C δ p (operator p) := by
  constructor
  · intro g ε e b a
    obtain ⟨-, u, w⟩ := h.compare hp ⟨a.1, fun z hz => (a.2 z hz).trans b⟩ (h.modelOK hp) e a.2
    exact ⟨u, close_model (hp.trans_lt h.small) w⟩
  · exact fun a b e c => (h.compare hp a b e c).2.2
  intro θ f hf tame calm
  have safe : Ev (∀ i, (kerr.plan p (f i)).Guard C) :=
    hf.mono fun t i => (h.compare hp (t i) (h.modelOK hp) h.δpos.le (t i).2).1
  have smooth (z) (hz : z ∈ InSlab) : θ.SmoothAt 4 f (Quad.limitFn f) z := by
    have le : (n : ℕ∞ω)+2 ≤ ∞ := WithTop.coe_le_coe.mpr le_top
    refine (smoothAt_ofTame θ Plan.slabOpen
      (fun _ hz => ⟨hz.2.1, lt_trans hz.2.2 (by norm_num)⟩)
      (fun z hz => ((h.modelOK hp).1.smooth z hz).of_le le) (δ := δ) ?_
      tame calm hz).of_le ?_
    · exact hf.mono fun t i z hz => ⟨((t i).1.smooth z hz).of_le le, (t i).2 z hz⟩
    · have := h.order
      omega
  let P (u : MetricField) := (kerr.plan p u).Guard C
  constructor
  · intro x hx
    refine interpolate (P := P) safe smooth (fun g => (operator p g).g) x ?_
    intro g seq s c
    let w : TestPath uf := ⟨kerr, p, hp.trans_lt h.small, g, seq, c, C, h.Cpos, s⟩
    exact w.metricEarly hx
  · intro x hx
    refine interpolate (P := P) safe smooth (fun g => (operator p g).u) x ?_
    intro g seq s c
    let w : TestPath uf := ⟨kerr, p, hp.trans_lt h.small, g, seq, c, C, h.Cpos, s⟩
    exact w.rawBase hx

public theorem preparation [CurvatureAPI] : PreparationAPI where
  prepare k := by
    obtain ⟨n, C, δ, h⟩ := constants k
    exact ⟨n, C, δ, (le_max_left ..).trans h.order, h.Cpos, h.δpos,
      fun p hp => ⟨operator p, h.prepares hp⟩⟩

end Kerr.Recolor
end

public section
namespace Assembly.Main
attribute [scoped instance] BlackHoleFormation.Kerr.Recolor.preparation
end Assembly.Main

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
