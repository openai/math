module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Recolor.Source
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.Recolor
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.Cov

/-!
# Recoloring characteristics
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Recolor

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix

open Filter Set
open scoped ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastCLM
open scoped Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise
sb_fix_matrix
open SmoothBranching.Cartan SmoothBranching.CEFE

/-!
## Recoloring paths in a fixed threading

Compare the characteristic construction in `CEFE.Recolor.March`.
Here we can use the explicit threading flow. We set up the characteristic
ODE with its maximal solution restricted to life inside the input slab.
-/

section

structure Plan where
  src : Field
  dst : Field
  refMetric : MetricField
  g : MetricField

namespace Plan
variable (m : Plan) {t : ℝ} {w z : V 4}

structure Ready : Prop where
  sndSrc {z : V 4} : z ∈ InSlab → Sound m.src m.g z
  sndDst {z : V 4} : z ∈ InSlab → Sound m.dst m.refMetric z
  startTr {z : V 4} : z ∈ InSlab → floorX < x z → rawTr m.src z = rawTr m.dst z

def B (z : V 4) : Mat 6 6 := evalOne (m.dst z).conn (Thread.X z)

abbrev State := V 4 × Mat 6 6

def rhs (z : V 4) (d : State) : State :=
  cartanField (rawConn m.src d.1) (m.B z) d.2

structure At (w : V 4) (t : ℝ) : Prop where
  wx : x w ∈ Ioo floorX 2
  shift : Thread.shift t (x w) < 2
  flow : Thread.flow t w ∈ InSlab

abbrev Total := ℝ × V 4 × State

def domain : Set Total :=
  {c | At c.2.1 c.1 ∧ c.2.2.1 ∈ InSlab}

def field (c : Total) : V 4 × State :=
  (0, m.rhs (Thread.flow c.1 c.2.1) c.2.2)

/-- Keep inside the regular locus so the ODE is well-posed even when the input to
the algorithm isn't an admissible field. Useful for interpolation. With `Ready`
this imposes no additional restriction. -/
def regular := {c | c ∈ domain ∧ ContDiffAt ℝ 1 m.field c}

def evolution := ode m.regular m.field

def start (w : V 4) : V 4 × State := (w, w, 1)
def path (w : V 4) (t : ℝ) : State := (m.evolution.flow 0 (start w) t).2
def life (w : V 4) : Set ℝ := m.evolution.life 0 (start w)

lemma init : m.path w 0 = (w, 1) := by rw [path, Evolution.flow_self]; rfl

lemma slabOpen : IsOpen InSlab :=
  (isOpen_Ioo.preimage (continuous_apply _)).inter (isOpen_Ioo.preimage continuous_x)

lemma domainOpen : IsOpen domain := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro c ⟨a, b⟩
  have cx : ContinuousAt (fun d => x d.2.1) c :=
    (continuous_x.comp continuous_snd.fst).continuousAt
  have cs : ContinuousAt (fun d => Thread.shift d.1 (x d.2.1)) c :=
    continuousAt_const.add ((cx.sub continuousAt_const).mul
      (continuousAt_fst.div_const _).rexp)
  have cf : ContinuousAt (fun d => Thread.flow d.1 d.2.1) c :=
    (Thread.contDiffAt_flow (n := ∞) contDiffAt_fst contDiffAt_snd.fst a.wx.2).continuousAt
  filter_upwards [cx (isOpen_Ioo.mem_nhds a.wx), cs (gt_mem_nhds a.shift),
    cf (slabOpen.mem_nhds a.flow), continuous_snd.snd.fst.continuousAt (x := c) (slabOpen.mem_nhds b)]
    with d dx ds df db
  exact ⟨⟨dx, ds, df⟩, db⟩

lemma good : m.evolution.Good :=
  ode_good_of_contDiffOn
    (isOpen_iff_mem_nhds.mpr fun _ hc =>
      (domainOpen.eventually_mem hc.1).and (hc.2.eventually (by simp)))
    (fun _ hc => hc.2.contDiffWithinAt)

lemma connected : IsPreconnected (m.life w) := m.good.isPreconnected_life _ _

lemma openLife : IsOpen (m.life w) := m.good.isOpen_life _ _

lemma zero (ht : t ∈ m.life w) : (0 : ℝ) ∈ m.life w :=
  m.good.uIcc_life ht left_mem_uIcc

lemma flow (ht : t ∈ m.life w) :
    m.evolution.flow 0 (start w) t = (w, m.path w t) := by
  let f r := (m.evolution.flow 0 (start w) r).1
  have d (r) (hr : r ∈ m.life w) : HasDerivAt f 0 r :=
    (Evolution.Good.hasDerivAt m.good hr).fst
  have e : f t = f 0 :=
    m.openLife.is_const_of_deriv_eq_zero m.connected
      (fun r hr => (d r hr).differentiableAt.differentiableWithinAt)
      (fun r hr => (d r hr).deriv) ht (m.zero ht)
  have i : f 0 = w := by unfold f; rw [Evolution.flow_self]; rfl
  exact Prod.ext (e.trans i) rfl

lemma dom (ht : t ∈ m.life w) : At w t ∧ (m.path w t).1 ∈ InSlab := by
  have hd := m.good.finish ht
  rw [m.flow ht] at hd
  exact hd.1

lemma deriv (ht : t ∈ m.life w) :
    HasDerivAt (m.path w) (m.rhs (Thread.flow t w) (m.path w t)) t := by
  have d : HasDerivAt _ (m.field (t, m.evolution.flow 0 (start w) t)) t :=
    Evolution.Good.hasDerivAt m.good ht
  rw [m.flow ht] at d
  exact d.snd

def args (u : V 4 × ℝ) : ℝ × (V 4 × State) × ℝ :=
  (0, start u.1, u.2)

lemma argsCd : ContDiff ℝ ∞ args :=
  contDiff_const.prodMk ((contDiff_fst.prodMk (contDiff_fst.prodMk contDiff_const)).prodMk contDiff_snd)

lemma evLife (ht : t ∈ m.life w) :
    ∀ᶠ u in 𝓝 (w, t), u.2 ∈ m.life u.1 :=
  argsCd.continuous.continuousAt.eventually
    (show ∀ᶠ p in 𝓝 (args (w, t)), p ∈ m.evolution.flowSet from m.good.isOpen_flowSet.mem_nhds ht)

namespace Ready
open SmoothBranching.Extensions
variable {m} (h : m.Ready)
include h

lemma cdB (hz : z ∈ InSlab) : ContDiffAt ℝ ∞ m.B z :=
  cd_evalOne (h.sndDst hz).conn_regular.cd
    (Thread.contDiffAt_X (lt_trans hz.2.2 (by norm_num)))

attribute [local irreducible] Thread.flow rawConn B coframe cartanField in
lemma cd : ContDiffOn ℝ ∞ m.field domain := by
  intro c hc
  have r := (h.sndSrc hc.2).conn_regular
  have ca : ContDiffAt ℝ ∞ (fun c => rawConn m.src c.2.2.1) c :=
    r.cd.comp (f := fun d : Total => d.2.2.1) c contDiffAt_snd.snd.fst
  have cb : ContDiffAt ℝ ∞ (fun c => m.B (Thread.flow c.1 c.2.1)) c :=
    (h.cdB hc.1.flow).comp (f := fun d : Total => Thread.flow d.1 d.2.1) c
      (Thread.contDiffAt_flow contDiffAt_fst contDiffAt_snd.fst hc.1.wx.2)
  have cr := cd_cartanField ca r.good.det_coframe cb contDiffAt_snd.snd.snd
  change ContDiffAt ℝ ∞ (fun c => m.rhs (Thread.flow c.1 c.2.1) c.2.2) c at cr
  have cf : ContDiffAt ℝ ∞ m.field c := contDiffAt_const.prodMk cr
  exact cf.contDiffWithinAt

lemma includes : domain ⊆ m.regular :=
  fun _ hc => ⟨hc, (h.cd.contDiffAt (domainOpen.mem_nhds hc)).of_le (by simp)⟩

lemma cdPath (ht : t ∈ m.life w) :
    ContDiffAt ℝ ∞ (fun u => m.path u.1 u.2) (w, t) :=
  have c : ContDiffAt ℝ ∞ m.evolution.flowMap (args (w, t)) :=
    (m.good.contDiffOn_flowMap (by simp) (by simp) (h.cd.mono inter_subset_left)).contDiffAt
      (m.good.isOpen_flowSet.mem_nhds ht)
  (c.comp (w, t) argsCd.contDiffAt).snd

lemma curveB (ht : t ∈ m.life w) :
    ContDiffAt ℝ ∞ (fun s => m.B (Thread.flow s w)) t :=
  (h.cdB (m.dom ht).1.flow).comp (f := fun s => Thread.flow s w) t
    (Thread.contDiffAt_flow contDiffAt_id contDiffAt_const (m.dom ht).1.wx.2)

lemma gauge [GaugeAPI] (ht : t ∈ m.life w) : IsGauge (m.path w t).2 := by
  have src {s} (hs : s ∈ m.life w) := (h.sndSrc (m.dom hs).2).conn_regular
  refine isGauge_of_ode m.connected.ordConnected
    (a := fun s => rawConn m.src (m.path w s).1)
    (B := fun s => m.B (Thread.flow s w)) (H := fun s => (m.path w s).2)
    ?_ (fun _ hs => (h.curveB hs).continuousAt.continuousWithinAt)
    (fun _ hs => (src hs).good) ?_
    (fun _ hs => (m.deriv hs).hasDerivWithinAt.snd) (m.zero ht) ?_ t ht
  · exact fun _ hs => ((src hs).cd.continuousAt.comp
      (f := fun s => (m.path w s).1) (m.deriv hs).continuousAt.fst).continuousWithinAt
  · exact fun _ hs => skew_evalOne _ (h.sndDst (m.dom hs).1.flow).conn_regular.good.sk _
  · rw [init]; exact isGauge_one

/-! Both pulled and destination scale tractors are parallel. -/

omit h in
private lemma tr {u : Field} {g : MetricField} {p : ℝ → V 4} {v : V 4}
    (hu : Sound u g (p t)) (d : HasDerivAt p v t) :
    HasDerivAt (fun s => rawTr u (p s))
      (-(evalOne (rawConn u (p t)) v *ᵥ rawTr u (p t))) t := by
  have e (i) : pd i (rawTr u) (p t) = -(rawConn u (p t) i *ᵥ rawTr u (p t)) :=
    eq_neg_of_add_eq_zero_left (congrFun (hu.exact.parallel hu.diff) i)
  have f : fderiv ℝ (rawTr u) (p t) v =
      -(evalOne (rawConn u (p t)) v *ᵥ rawTr u (p t)) := by
    rw [fderiv_apply_eq_sum_pd, evalOne, Matrix.sum_mulVec, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [e, smul_neg, Matrix.smul_mulVec]
  rw [← f]
  exact ((cd_rawTr hu.smooth).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t d

omit h in
private lemma push {H : ℝ → Mat 6 6} {v : ℝ → V 6} {a b : Mat 6 6}
    (d : HasDerivAt H (H t * a - b * H t) t)
    (e : HasDerivAt v (-(a *ᵥ v t)) t) :
    HasDerivAt (fun s => H s *ᵥ v s) (-(b *ᵥ H t *ᵥ v t)) t := by
  simpa only [Matrix.sub_mulVec, Matrix.mulVec_neg, Matrix.mulVec_mulVec, sub_add_eq_add_sub,
    add_neg_cancel, zero_sub] using d.matrix_mulVec e

omit h in
private lemma uniq {I : Set ℝ} {a : ℝ → Mat 6 6} {f g : ℝ → V 6}
    (op : IsOpen I) (co : IsPreconnected I) (z0 : (0 : ℝ) ∈ I)
    (cd : ∀ s ∈ I, ContDiffAt ℝ ∞ a s)
    (df : ∀ s ∈ I, HasDerivAt f (-(a s *ᵥ f s)) s)
    (dg : ∀ s ∈ I, HasDerivAt g (-(a s *ᵥ g s)) s)
    (eq : f 0 = g 0) : EqOn f g I := by
  have good : (ode (Prod.fst ⁻¹' I) (fun p => -(a p.1 *ᵥ p.2))).Good :=
    ode_good_of_contDiffOn (op.preimage continuous_fst) fun p hp =>
      ((((cd p.1 hp).comp (f := Prod.fst) p contDiffAt_fst).matrix_mulVec
        contDiffAt_snd).neg.of_le (by simp)).contDiffWithinAt
  exact good.unique co (fun s hs => ⟨hs, (df s hs).hasDerivWithinAt⟩)
    (fun s hs => ⟨hs, (dg s hs).hasDerivWithinAt⟩) z0 eq

lemma invariant (ht : t ∈ m.life w) :
    (m.path w t).2 *ᵥ rawTr m.src (m.path w t).1 = rawTr m.dst (Thread.flow t w) := by
  refine uniq (f := fun s => (m.path w s).2 *ᵥ rawTr m.src (m.path w s).1)
    (g := fun s => rawTr m.dst (Thread.flow s w)) (a := fun s => m.B (Thread.flow s w))
    m.openLife m.connected (m.zero ht) (fun _ => h.curveB) ?_ ?_ ?_ ht
  · intro s hs
    have dy : HasDerivAt (fun s => (m.path w s).1)
        (m.rhs (Thread.flow s w) (m.path w s)).1 s :=
      (m.deriv hs).fst
    have dh : HasDerivAt (fun s => (m.path w s).2)
        (m.rhs (Thread.flow s w) (m.path w s)).2 s :=
      (m.deriv hs).snd
    exact push (H := fun s => (m.path w s).2) (v := fun s => rawTr m.src (m.path w s).1)
      (a := evalOne (rawConn m.src (m.path w s).1) (m.rhs (Thread.flow s w) (m.path w s)).1)
      dh (tr (h.sndSrc (m.dom hs).2) dy)
  · intro s hs
    have a := (m.dom hs).1
    exact tr (h.sndDst a.flow) (Thread.hasDerivAt_flow a.wx.2 a.shift)
  · have a := (m.dom (m.zero ht)).1
    have b := a.flow
    rw [Thread.flow_zero] at b
    rw [Thread.flow_zero, init, Matrix.one_mulVec]
    exact h.startTr b a.wx.1

lemma depth [GaugeAPI] (ht : t ∈ m.life w) :
    factor (m.path w t).2 * x (m.path w t).1 = x (Thread.flow t w) := by
  have a := m.dom ht
  have e : gaugeI (m.path w t).2 (m.src (m.path w t).1).I = (m.dst (Thread.flow t w)).I :=
    Tcr.vec_injective ((gaugeI_vec _ _).trans (h.invariant ht))
  rw [← (h.sndSrc a.2).omega, ← (h.sndDst a.1.flow).omega, ← e, gaugeI_Ω _ (h.gauge ht)]

end Ready
end Plan

namespace Template
variable (T : Template) {p : V 4} {g : MetricField}

def plan (p : V 4) (g : MetricField) : Plan :=
  ⟨T.src p g, T.raw p, T.g p, g⟩

lemma ready [BridgeAPI] [GaugeAPI] [TransformAPI] (hp : ‖p‖ < 1/100)
    (hg : ∀ z ∈ InSlab, Valid g z) : (T.plan p g).Ready :=
  have ok : ∀ z ∈ InSlab, OK p z := fun _ hz =>
    ⟨hp, lt_trans (by norm_num) hz.2.1, lt_trans hz.2.2 (by norm_num)⟩
  ⟨fun hz => T.sound_src (ok _ hz) (hg _ hz), fun hz => T.sound (ok _ hz),
    fun hz => T.match_src (ok _ hz) (hg _ hz)⟩

end Template

end

/-!
## Window for terminal points
-/

section

def foot (z : V 4) : V 4 := Thread.flow (-z 0) z

def window : Set (V 4) :=
  {z | z 0 ∈ Ioo 0.001 0.008 ∧ x z ∈ Ioo 0 0.507}

lemma openWindow : IsOpen window :=
  (isOpen_Ioo.preimage (continuous_apply _)).inter (isOpen_Ioo.preimage continuous_x)

def Target (z : V 4) : Prop := z ∈ window

variable {z : V 4} {t : ℝ}

namespace Target
variable (h : Target z)
include h

lemma ev : ∀ᶠ w in 𝓝 z, Target w := openWindow.mem_nhds h

lemma pos : 0 < z 0 := lt_trans (by norm_num) h.1.1
lemma lt : x z < 2 := lt_trans h.2.2 (by norm_num)
lemma slab : z ∈ InSlab :=
  ⟨⟨lt_trans (by norm_num) h.pos, lt_trans h.1.2 (by norm_num)⟩,
   h.2.1, lt_trans h.2.2 (by norm_num)⟩

lemma flow : Thread.flow t (foot z) = Thread.flow (t - z 0) z :=
  Thread.flow_flow t h.lt (Thread.shift_lt h.lt (neg_nonpos.mpr h.pos.le))

lemma arrival : Thread.flow (z 0) (foot z) = z := by rw [h.flow, sub_self, Thread.flow_zero]

lemma xFoot : x (foot z) = Thread.shift (-z 0) (x z) :=
  Thread.x_flow_of_nonpos h.lt (neg_nonpos.mpr h.pos.le)

lemma rangeX (ht : t ≤ z 0) : x (Thread.flow t (foot z)) ∈ Ioo 0 0.507 := by
  rw [h.flow]
  exact Thread.x_flow_mem (convex_Ioo ..) ⟨by norm_num, by norm_num⟩
    h.lt h.2 (sub_nonpos.mpr ht)

lemma atFoot (ht : t ∈ Icc 0 (z 0)) : Plan.At (foot z) t where
  wx := by
    rw [h.xFoot]
    exact ⟨shift_floor h.1.1.le h.2.1, Thread.shift_lt h.lt (neg_nonpos.mpr h.pos.le)⟩
  shift := by
    rw [h.xFoot, Thread.shift_shift]
    exact Thread.shift_lt h.lt (sub_nonpos.mpr ht.2)
  flow := by
    have xr := h.rangeX ht.2
    refine ⟨?_, xr.1, lt_trans xr.2 (by norm_num)⟩
    rw [h.flow, Thread.flow_time, add_sub_cancel]
    exact ⟨lt_of_lt_of_le (by norm_num) ht.1, lt_of_le_of_lt ht.2 h.slab.1.2⟩

lemma cdFoot : ContDiffAt ℝ ∞ foot z :=
  Thread.contDiffAt_flow (CEFE.Recolor.March.cd_time.neg) contDiffAt_id h.lt

end Target

namespace Plan
variable (m : Plan)

def endState (z : V 4) : State := m.path (foot z) (z 0)
def Y (z : V 4) := (m.endState z).1
def H (z : V 4) := (m.endState z).2

structure Runs (z : V 4) : Prop where
  ready : m.Ready
  target : Target z
  lives : z 0 ∈ m.life (foot z)

variable {m}

lemma Ready.launch (h : m.Ready) (hz : Target z) : (0 : ℝ) ∈ m.life (foot z) :=
  have a := hz.atFoot (left_mem_Icc.mpr hz.pos.le)
  m.good.lives_refl <| h.includes ⟨a, (Thread.flow_zero (foot z)) ▸ a.flow⟩

namespace Runs
variable (r : m.Runs z)
include r

lemma ev : ∀ᶠ w in 𝓝 z, m.Runs w :=
  (r.target.ev.and
    ((r.target.cdFoot.continuousAt.prodMk (continuous_apply 0).continuousAt).eventually
      (m.evLife r.lives))).mono fun _ hw => ⟨r.ready, hw.1, hw.2⟩

lemma slab : m.Y z ∈ InSlab := (m.dom r.lives).2

lemma cd : ContDiffAt ℝ ∞ m.endState z :=
  (r.ready.cdPath r.lives).comp (f := fun w => (foot w, w 0)) z
    (r.target.cdFoot.prodMk CEFE.Recolor.March.cd_time)

lemma cdY : ContDiffAt ℝ ∞ m.Y z := r.cd.fst
lemma cdH : ContDiffAt ℝ ∞ m.H z := r.cd.snd
lemma diffY : DifferentiableAt ℝ m.Y z := r.cdY.differentiableAt (by simp)
lemma diffH : DifferentiableAt ℝ m.H z := r.cdH.differentiableAt (by simp)

lemma invariant : m.H z *ᵥ rawTr m.src (m.Y z) = rawTr m.dst z :=
  (r.ready.invariant r.lives).trans (congrArg _ r.target.arrival)

lemma gauge [GaugeAPI] : IsGauge (m.H z) := r.ready.gauge r.lives

lemma evGauge [GaugeAPI] : ∀ᶠ y in 𝓝 z, IsGauge (m.H y) := r.ev.mono fun _ hy => hy.gauge

lemma depth [GaugeAPI] : factor (m.H z) * x (m.Y z) = x z :=
  (r.ready.depth r.lives).trans (congrArg _ r.target.arrival)

private lemma along :
    HasDerivAt (fun s => m.endState (Thread.flow s z)) (m.rhs z (m.endState z)) 0 := by
  have d : HasDerivAt (fun s => m.path (foot z) (z 0 + s))
      (m.rhs z (m.endState z)) 0 := by
    have e := m.deriv r.lives
    rw [r.target.arrival] at e
    exact HasDerivAt.comp_const_add _ _ (by rw [add_zero]; exact e)
  have c : ContinuousAt (fun s => Thread.shift s (x z)) 0 :=
    (Thread.contDiffAt_shift (n := ∞) contDiffAt_id contDiffAt_const).continuousAt
  refine d.congr_of_eventuallyEq ?_
  filter_upwards [c (gt_mem_nhds ((Thread.shift_zero _).trans_lt r.target.lt))] with s hs
  rw [endState, foot, Thread.flow_time, Thread.flow_flow _ r.target.lt hs, neg_add', sub_add_cancel]
  rfl

lemma velocity :
    (fderiv ℝ m.Y z (Thread.X z), fderiv ℝ m.H z (Thread.X z)) =
      m.rhs z (m.endState z) := by
  have d := r.diffY.hasFDerivAt.prodMk r.diffH.hasFDerivAt
  have e := Thread.hasDerivAt_flow_zero r.target.lt
  exact HasDerivAt.unique (d.comp_hasDerivAt_of_eq 0 e (Thread.flow_zero _).symm) r.along

end Runs

/-! ## The reference plan takes ideal trajectories -/

structure Ideal (m : Plan) : Prop where
  ready : m.Ready
  agree {z : V 4} : z ∈ InSlab → m.src z = m.dst z

private lemma vel (a : Fiber) (ha : Cartan.Good a) (v : V 4) :
    cartanField a (evalOne a v) 1 = (v, 0) := by
  have e : cartanVel a (evalOne a v) 1 = v := by
    rw [cartanVel, adj_one, one_mul, mul_one, ← evalOne_e, ← coframe_mulVec, Matrix.mulVec_mulVec,
      mat_inv_mul ha.det_coframe, Matrix.one_mulVec]
  simp only [cartanField, e, one_mul, mul_one, sub_self]

lemma Ideal.state (h : m.Ideal) (hz : Target z) (ht : t ∈ Icc 0 (z 0)) :
    t ∈ m.life (foot z) ∧ m.path (foot z) t = (Thread.flow t (foot z), 1) := by
  let f (s : ℝ) : V 4 × State := (foot z, Thread.flow s (foot z), 1)
  have sol : m.evolution.Sol f (Icc 0 (z 0)) := by
    intro s hs
    have a := hz.atFoot hs
    have de : m.field (s, f s) = (0, Thread.X (Thread.flow s (foot z)), 0) := by
      unfold field rhs rawConn
      simp only [f, h.agree a.flow, B,
        vel (m.dst _).conn (h.ready.sndDst a.flow).conn_regular.good]
    refine ⟨h.ready.includes ⟨a, a.flow⟩, ?_⟩
    rw [de]
    exact HasDerivAt.hasDerivWithinAt <| HasDerivAt.prodMk (hasDerivAt_const _ _)
      (HasDerivAt.prodMk (Thread.hasDerivAt_flow a.wx.2 a.shift) (hasDerivAt_const _ _))
  have h0 := left_mem_Icc.mpr hz.pos.le
  have i : f 0 = start (foot z) := by simp only [f, Thread.flow_zero]; rfl
  have l := m.good.lives_of_sol isPreconnected_Icc sol h0 ht
  have e := m.good.eq_of_sol isPreconnected_Icc sol h0 ht
  rw [i] at l e
  exact ⟨l, congrArg Prod.snd e⟩

lemma Ideal.end (h : m.Ideal) (hz : Target z) : m.endState z = (z, 1) := by
  rw [endState, (h.state hz (right_mem_Icc.mpr hz.pos.le)).2, hz.arrival]

lemma Ideal.Y (h : m.Ideal) (hz : Target z) : m.Y z = z := congrArg Prod.fst (h.end hz)
lemma Ideal.H (h : m.Ideal) (hz : Target z) : m.H z = 1 := congrArg Prod.snd (h.end hz)

end Plan

lemma Template.ideal [BridgeAPI] [GaugeAPI] [TransformAPI] (T : Template)
    {p : V 4} (hp : ‖p‖ < 1/100) : (T.plan p (T.g p)).Ideal :=
  have ok : ∀ z ∈ InSlab, OK p z := fun _ hz =>
    ⟨hp, lt_trans (by norm_num) hz.2.1, lt_trans hz.2.2 (by norm_num)⟩
  ⟨T.ready hp fun _ hz => T.valid (ok _ hz) hz.2.1, fun hz => T.src_eq (ok _ hz) hz.2.1⟩

end

/-!
## Velocity in the slots with better regularity

The velocity of `Y` only uses the coframes and the factor and Lorentz
blocks of the gauge. The velocities of the latter two blocks do not
involve the rough Schouten slot. We obtain all three formulae by restricting
to the thread and using the gauge transformation law for the connection.
-/

section

def Xder {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : V 4 → E) (z : V 4) :=
  fderiv ℝ f z (Thread.X z)

lemma slots {H : V 4 → Mat 6 6} {z : V 4}
    (d : DifferentiableAt ℝ H z)
    (hg : ∀ᶠ y in 𝓝 z, IsGauge (H y)) (a : TAlg) (i : Fin 4) :
    let h := H z
    let Q := quotientMap h
    let b := shift h
    let v := gaugeA h (pd i H z) a
    v.e = gaugeM h *ᵥ a.e ∧
    v.lam = a.lam + mdot b a.e - pd i (factor ∘ H) z / factor h ∧
    v.γ = LorAlg.ofMat ((Q * (a.γ + CEFE.skew a.e b).mat - pd i (quotientMap ∘ H) z) * Q⁻¹) := by
  obtain ⟨-, e, l, g⟩ := Cov.gaugeA_slots d hg a i
  refine ⟨e, l, ?_⟩
  rw [← g, Matrix.mul_assoc, mat_mul_inv hg.self_of_nhds.det_quotientMap,
    mul_one, LorAlg.ofMat_mat]

private def ray (z : V 4) (w : V 4) := z + w 0 • Thread.X z

private lemma center (z : V 4) : ray z 0 = z := by simp [ray]

private lemma dt : DifferentiableAt ℝ (fun z : V 4 => z 0) 0 := differentiableAt_apply _ _

private lemma dRay (z : V 4) : DifferentiableAt ℝ (ray z) 0 :=
  (differentiableAt_const _).add (dt.smul (differentiableAt_const _))

private lemma d0 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : V 4 → E} {z} (df : DifferentiableAt ℝ f z) :
    pd 0 (f ∘ ray z) 0 = Xder f z := by
  have v : pd 0 (ray z) 0 = Thread.X z := by
    unfold ray
    rw [pd_const_add, pd_smul_const dt, pd_proj]
    simp
  rw [pd_comp (by rwa [center]) (dRay z), center, v]
  rfl

structure MotionLaw (H : V 4 → Mat 6 6) (z : V 4) (a b : TAlg) : Prop where
  cof : b.e = gaugeM (H z) *ᵥ a.e
  factorD : Xder (factor ∘ H) z =
    (a.lam + mdot (shift (H z)) a.e - b.lam) * factor (H z)
  quotientD : Xder (quotientMap ∘ H) z =
    quotientMap (H z) * (a.γ + CEFE.skew a.e (shift (H z))).mat -
    b.γ.mat * quotientMap (H z)

private lemma motion {H : V 4 → Mat 6 6} {z : V 4} {a b : TAlg}
    (c : ContDiffAt ℝ ∞ H z)
    (hg : ∀ᶠ y in 𝓝 z, IsGauge (H y))
    (d : Xder H z = H z * a.mat - b.mat * H z) :
    MotionLaw H z a b := by
  have hh := hg.self_of_nhds
  have eb : gaugeA (H z) (Xder H z) a = b := by
    rw [gaugeA, d, sub_sub_cancel, Matrix.mul_assoc, mat_mul_inv hh.det_ne, mul_one,
      TAlg.ofMat_mat]
  have hd := c.differentiableAt (by simp)
  obtain ⟨-, e, l, g⟩ := Cov.gaugeA_slots (H := H ∘ ray z) (x := 0)
    (DifferentiableAt.comp 0 (by rwa [center]) (dRay z))
    (show ∀ᶠ w in 𝓝 0, IsGauge (H (ray z w)) from
      (dRay z).continuousAt.eventually (by rwa [center])) a 0
  have ez : (H ∘ ray z) 0 = H z := congrArg H (center z)
  rw [ez, d0 hd, eb] at e l g
  rw [← Function.comp_assoc, d0 (f := factor ∘ H) (diff_factor hd hh.factor_ne)] at l
  rw [← Function.comp_assoc, d0 (f := quotientMap ∘ H)
    ((cd_quotientMap c).differentiableAt (by simp))] at g
  exact ⟨e, by rw [l, sub_sub_cancel, div_mul_cancel₀ _ hh.factor_ne], by rw [g, sub_sub_cancel]⟩

private lemma project {E : Type} [AddCommGroup E] [Module ℝ E]
    (f : TAlg → E) (hf : IsLinearMap ℝ f)
    (a : Fin 4 → TAlg) (v : V 4) :
    f (evalOne a v) = evalOne (fun i => f (a i)) v := by
  change hf.mk' f (∑ i, v i • a i) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun _ _ => hf.map_smul _ _

lemma mat_eval (a : Raw) (v : V 4) : (evalOne a.A v).mat = evalOne a.conn v :=
  project _ ⟨TAlg.mat_add, fun _ _ => TAlg.mat_smul _ _⟩ _ _

lemma e_eval (a : Raw) (v : V 4) : (evalOne a.A v).e = a.cof *ᵥ v := by
  rw [← TAlg.middle_mulVec_X, mat_eval, ← a.coframe_conn, coframe_mulVec, evalOne_e]

lemma lam_eval (a : Raw) (v : V 4) :
    (evalOne a.A v).lam = evalOne (fun i => (a.A i).lam) v :=
  project _ ⟨fun _ _ => rfl, fun _ _ => rfl⟩ _ _

lemma gamma_eval (a : Raw) (v : V 4) :
    (evalOne a.A v).γ = evalOne (fun i => (a.A i).γ) v :=
  project _ ⟨fun _ _ => rfl, fun _ _ => rfl⟩ _ _

namespace Plan

def incoming (m : Plan) (z : V 4) : TAlg :=
  evalOne (m.src (m.Y z)).A (Xder m.Y z)

def outgoing (m : Plan) (z : V 4) : TAlg :=
  evalOne (m.dst z).A (Thread.X z)

namespace Runs
variable {m : Plan} {z : V 4}

lemma XH (r : m.Runs z) :
    Xder m.H z = m.H z * evalOne (rawConn m.src (m.Y z)) (Xder m.Y z) - m.B z * m.H z := by
  have e : (Xder m.Y z, Xder m.H z) =
      cartanField (rawConn m.src (m.Y z)) (m.B z) (m.H z) := r.velocity
  rw [show Xder m.Y z = _ from congrArg Prod.fst e]
  exact congrArg Prod.snd e

variable [GaugeAPI]

lemma law (r : m.Runs z) : MotionLaw m.H z (m.incoming z) (m.outgoing z) :=
  motion r.cdH r.evGauge (by rw [incoming, outgoing, mat_eval, mat_eval]; exact r.XH)

lemma XY (r : m.Runs z) :
    Xder m.Y z =
      (m.src (m.Y z)).cof⁻¹ *ᵥ (gaugeM (m.H z))⁻¹ *ᵥ (m.outgoing z).e := by
  rw [r.law.cof, incoming, e_eval, Matrix.mulVec_mulVec _ _ (gaugeM _),
    mat_inv_mul (gaugeM_det r.gauge), Matrix.one_mulVec, Matrix.mulVec_mulVec,
    mat_inv_mul (r.ready.sndSrc r.slab).exact.det, Matrix.one_mulVec]
end Runs
end Plan

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Recolor
