module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastCLM

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Spec
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Thread.Thread
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.CartanBridgeAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricChart

/-!
# Recoloring: source prepared on the input slab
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
## Canonical curvature lift on the input slab

We use `makeVac` on the physical interior only. This works in the free
coframe of a temporally sliced metric. The canonical fields `plain`
will subsequently be put in a gauge that gives the same result as the
Kerr model fields when the input metric is the model metric.
-/

section

abbrev MetricField := V 4 → Mat 4 4
abbrev Field := V 4 → Raw

def capOf (g : MetricField) : Cap where
  g := g
  Ω := x
  d z := x z • Coord.riemann (physical g) z

def plain (g : MetricField) : Field :=
  makeVac (capOf g)

def canonical (g : MetricField) : Conn :=
  canon g (fun z => sliceCoframe (g z))

structure Sound (u : Field) (g : MetricField) (z : V 4) : Prop where
  smooth : ContDiffAt ℝ ∞ u z
  exact : Exact u 0 z 0
  omega : (u z).I.Ω = x z
  metric : (u z).metric = g z

structure Valid (g : MetricField) (z : V 4) : Prop where
  x_mem : x z ∈ Ioo 0 2
  smooth : ContDiffAt ℝ ∞ g z
  sliced : ∀ᶠ y in 𝓝 z, Sliced (g y)
  ricci : ∀ᶠ y in 𝓝 z, Coord.ricci (physical g) y = 0

variable {g : MetricField} {z : V 4}

lemma Valid.x_ne (h : Valid g z) : ∀ᶠ y in 𝓝 z, x y ≠ 0 :=
  continuous_x.continuousAt.eventually_ne h.x_mem.1.ne'

lemma Valid.metric (h : Valid g z) :
    Coord.IsMetricAt ∞ (physical g) z := by
  have hs : ∀ᶠ y in 𝓝 z, Sliced (physical g y) := by
    filter_upwards [h.sliced, h.x_ne] with y hs hy
    exact hs.smul (inv_pos.mpr (sq_pos_of_ne_zero hy))
  exact ⟨(((contDiffAt_x h.x_mem.2).pow 2).inv (pow_ne_zero 2 h.x_mem.1.ne')).smul h.smooth,
    hs.mono fun _ hy => hy.isSymm, hs.self_of_nhds.det_ne⟩

lemma Valid.sound [BridgeAPI] (h : Valid g z) : Sound (plain g) g z := by
  have hg : ContDiffAt ℝ ∞ (capOf g).g z := h.smooth
  have hd : ContDiffAt ℝ ∞ (capOf g).d z :=
    (contDiffAt_x h.x_mem.2).smul (h.metric.riemann_contDiffAt (WithTop.coe_le_coe.mpr le_top))
  have closure : z ∈ physEqClosure (capOf g) 0 0 := by
    have e : (capOf g).physical = physical g := funext fun y =>
      congrArg (· • g y) (inv_pow _ _)
    refine subset_closure (mem_interior_iff_mem_nhds.mpr ?_)
    filter_upwards [h.sliced, h.x_ne, h.ricci] with y hs hy hr
    refine (physEq_zero_iff (c := capOf g) (x := y) hs.isSymm hs.det_ne).mpr ?_
    rw [e]
    unfold defect
    simp only [mul_zero, zero_smul, zero_mul, add_zero]
    exact ⟨hy, rfl, hr⟩
  obtain ⟨made, ex⟩ := makeVac_exact (hg.of_le (WithTop.coe_le_coe.mpr le_top)) (contDiffAt_x h.x_mem.2)
    (hd.of_le (WithTop.coe_le_coe.mpr le_top)) h.sliced closure
  exact ⟨cd_makeVac (hg.of_le (WithTop.coe_le_coe.mpr le_top)) (contDiffAt_x h.x_mem.2) hd h.sliced,
    ex, made.omega, made.metric⟩

def tetrad (g : MetricField) (z : V 4) : Mat 4 4 :=
  sliceCoframe (g z)

lemma Valid.frame (h : Valid g z) : Framed g (tetrad g) ∞ z :=
  .slice h.smooth h.sliced

lemma Valid.conn [BridgeAPI] (h : Valid g z) :
    (plain g z).conn = canonical g z := by
  have e := make_conn (c := capOf g) (h.frame.of_le (by simp : 1 ≤ ∞)) 0
  rw [matterP_zero] at e
  exact e

private lemma mid (m : Mat 4 4) (v : V 4) :
    middle (evalOne (frameMid m) v) = m *ᵥ v := by
  funext i
  change (∑ j, v j • frameMid m j) i.succ.succ = ∑ j, m i j * v j
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- Middle tractor component of the canonical lift. -/
def normal (g : MetricField) (z : V 4) : V 4 :=
  tetrad g z *ᵥ Coord.gradUp g x z

lemma n_plain (g : MetricField) (z : V 4) :
    (plain g z).I.n = normal g z := by
  have e := make_I (capOf g) (tetrad g) 0 z
  change (plain g z).I.vec = _ at e
  change middle (plain g z).I.vec = _
  rw [e, buildI, buildISlot, middle_add, middle_add, middle_smul,
    middle_smul, middle_Y₀, middle_X, smul_zero, smul_zero, zero_add, zero_add, mid]
  rfl

def christMat (i : Fin 4) (Γ : T3 4) : Mat 4 4 :=
  Matrix.of fun k j => Γ k i j

private lemma build_slots {g m p : Mat 4 4} {Γ : T3 4} {dm : Fin 4 → Mat 4 4}
    {a : TAlg} {i : Fin 4} (ha : a.mat = buildSlot g m p Γ dm i) (hm : m.det ≠ 0) :
    a.e = m.col i ∧ a.lam = 0 ∧ a.p = m *ᵥ g⁻¹ *ᵥ p i ∧
    a.γ = .ofMat ((m * christMat i Γ - dm i) * m⁻¹) := by
  have hb := basis_frameMid hm
  unfold buildSlot at ha
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← a.middle_mulVec_X, ha, hb.byBasis_ξ]
    rfl
  · apply neg_injective
    have h : (a.mat *ᵥ X) 1 = -a.lam := by rw [a.mulVec_X]; rfl
    rw [← h, ha, hb.byBasis_ξ, neg_zero]
    rfl
  · rw [← a.middle_mulVec_Y₀, ha, hb.byBasis_y, mid]
  have hcol (j : Fin 4) : a.γ.mat *ᵥ m.col j =
      m *ᵥ (fun k => Γ k i j) - (dm i).col j := by
    rw [a.γ.mat_mulVec, ← a.middle_mulVec_ofMiddle]
    change middle (a.mat *ᵥ frameMid m j) = _
    rw [ha, hb.byBasis_frame, middle_sub, middle_sub, middle_sub, mid,
      middle_smul, middle_smul, middle_Y₀, middle_X, smul_zero, smul_zero, sub_zero, sub_zero]
    rfl
  have h : a.γ.mat * m = m * christMat i Γ - dm i :=
    Matrix.ext fun k j => congrFun (hcol j) k
  rw [← h, Matrix.mul_assoc, mat_mul_inv hm, mul_one, LorAlg.ofMat_mat]

lemma Valid.slots [BridgeAPI] (h : Valid g z) (i : Fin 4) :
    let a := (plain g z).A i
    let m := tetrad g z
    a.e = m.col i ∧ a.lam = 0 ∧
    a.p = m *ᵥ (g z)⁻¹ *ᵥ Coord.schouten g z i ∧
    a.γ = .ofMat ((m * christMat i (Coord.christ g z) - pd i (tetrad g) z) * m⁻¹) :=
  build_slots (dm := fun j => pd j (tetrad g) z) (congrFun h.conn i) h.frame.det

/-! ## Gauge and determination by the lower slots -/

variable {u v : Field}

lemma Sound.diff (h : Sound u g z) : DifferentiableAt ℝ u z :=
  h.smooth.differentiableAt (by simp)

lemma Sound.conn_regular (h : Sound u g z) : Regular (rawConn u) ∞ z :=
  regular_rawConn h.smooth h.exact.det

lemma Sound.gauge [TransformAPI] {H : V 4 → Mat 6 6}
    (h : Sound u g z) (cd : ContDiffAt ℝ ∞ H z)
    (hg : ∀ᶠ y in 𝓝 z, IsGauge (H y)) (hf : factor (H z) = 1) :
    Sound (gaugeRaw u H) g z where
  smooth := cd_gaugeRaw h.smooth (cd.of_le (by simp)) hg.self_of_nhds
  exact := h.exact.gauge_vac h.diff (cd.of_le (WithTop.coe_le_coe.mpr le_top)) hg
  omega := by rw [gaugeRaw_I, gaugeI_Ω _ hg.self_of_nhds, hf, one_mul, h.omega]
  metric := by
    rw [gaugeRaw_metric u (cd.differentiableAt (by simp)) hg,
      hf, one_pow, one_smul, h.metric]

lemma r_eq (h : unsplitAt u z 0 = 0) :
    (u z).I.Ω • (u z).r =
      map₂ TAlg.γ (curv (u z).A (d₁ (parts (fun y => (u y).A) z))) := by
  have hh : curv (u z).A (d₁ (parts (fun y => (u y).A) z)) -
      map₂ (insertJ (u z).I) (u z).r = 0 :=
    congrArg Res.F h
  rw [sub_eq_zero.mp hh]
  rfl

lemma Sound.ext (hu : Sound u g z) (hv : Sound v g z) (hne : x z ≠ 0)
    (hc : rawConn u =ᶠ[𝓝 z] rawConn v)
    (hi : rawTr u z = rawTr v z) :
    u z = v z := by
  have ha : (fun y => (u y).A) =ᶠ[𝓝 z] fun y => (v y).A :=
    hc.mono fun _ e => funext fun i => TAlg.mat_injective (congrFun e i)
  have hd : parts (fun y => (u y).A) z = parts (fun y => (v y).A) z :=
    funext fun _ => DFunLike.congr_fun ha.fderiv_eq _
  have hr : (u z).r = (v z).r := by
    apply (smul_right_inj hne).mp
    rw [← hu.omega, r_eq hu.exact.eqn, hu.omega, ← hv.omega, r_eq hv.exact.eqn,
      hd, show (u z).A = _ from ha.self_of_nhds]
  exact Prod.ext (Tcr.vec_injective hi) (Prod.ext ha.self_of_nhds hr)

end

/-!
## Reference fields

Only the following properties of the model are needed for gauge preparation
(apart from stationarity when doing the time shift). In particular we use
smooth extension through infinity on the reference side.
-/

section

structure OK (p z : V 4) : Prop where
  param : ‖p‖ < 1/100
  band : x z ∈ Model.band

structure Template where
  g : V 4 → MetricField
  raw : V 4 → Field
  sliced {p z} : OK p z → Sliced (g p z)
  smooth {p z} : OK p z → ContDiffAt ℝ ∞ (fun w => g w.1 w.2) (p, z)
  smoothRaw {p z} : OK p z → ContDiffAt ℝ ∞ (fun w => raw w.1 w.2) (p, z)
  sound {p z} : OK p z → Sound (raw p) (g p) z
  valid {p z} : OK p z → 0 < x z → Valid (g p) z

variable {p z : V 4}

lemma OK.eventually₂ (h : OK p z) : ∀ᶠ w in 𝓝 (p, z), OK w.1 w.2 := by
  have h₁ : ∀ᶠ w in 𝓝 (p, z), ‖w.1‖ < 1/100 :=
    continuous_fst.norm.continuousAt.eventually (gt_mem_nhds h.param)
  have h₂ : ∀ᶠ w in 𝓝 (p, z), x w.2 ∈ Model.band :=
    (continuous_x.comp continuous_snd).continuousAt.eventually (isOpen_Ioo.mem_nhds h.band)
  exact (h₁.and h₂).mono fun _ hw => ⟨hw.1, hw.2⟩

lemma OK.eventually (h : OK p z) : ∀ᶠ w in 𝓝 z, OK p w :=
  (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually h.eventually₂

lemma OK.lt (h : OK p z) : x z < 2 := lt_trans h.band.2 (by norm_num)

namespace Template
variable (T : Template)

/-- Reference frame change from canonical to model. -/
def align (p z : V 4) : Mat 6 6 :=
  let m := tetrad (T.g p) z
  let a := (T.raw p z).conn
  byBasis X (frameMid m) Y₀ X (e a) (Y a)

lemma cd (h : OK p z) : ContDiffAt ℝ ∞ (T.g p) z :=
  (T.smooth h).comp z (contDiffAt_const.prodMk contDiffAt_id)

lemma frame (h : OK p z) : Framed (T.g p) (tetrad (T.g p)) ∞ z :=
  .slice (T.cd h) (h.eventually.mono fun _ => T.sliced)

lemma good (h : OK p z) : Cartan.Good (T.raw p z).conn :=
  (T.sound h).conn_regular.good

lemma smoothAlign (h : OK p z) :
    ContDiffAt ℝ ∞ (fun w => T.align w.1 w.2) (p, z) := by
  have cm : ContDiffAt ℝ ∞ (fun w => tetrad (T.g w.1) w.2) (p, z) :=
    ContDiffAt.comp (f := fun w => T.g w.1 w.2) (p, z)
      (T.sliced h).contDiffAt_sliceCoframe (T.smooth h)
  have ca := cd_rawconn (T.smoothRaw h)
  exact cd_byBasis contDiffAt_const (cd_frameMid cm) contDiffAt_const
    (basis_frameMid (T.frame h).det).det contDiffAt_const (cd_e ca) (cd_Y ca (T.good h).det)

lemma cdAlign (h : OK p z) : ContDiffAt ℝ ∞ (T.align p) z :=
  (T.smoothAlign h).comp z (contDiffAt_const.prodMk contDiffAt_id)

lemma gaugeAlign (h : OK p z) : IsGauge (T.align p z) := by
  have f := T.frame h
  have b := basis_frameMid f.det
  constructor
  · refine b.byBasis_ortho (T.good h).basis ?_
    change Cartan.metric (T.raw p z).conn = _
    rw [Raw.metric_conn, (T.sound h).metric, gram_frameMid, f.pull.self_of_nhds]
  · refine ⟨1, ?_⟩
    rw [one_smul]
    exact b.byBasis_ξ ..

variable [BridgeAPI]

lemma lift_eq (h : OK p z) (hz : 0 < x z) :
    gaugeLift (rawConn (plain (T.g p))) (rawConn (T.raw p)) (fun _ => 1) z =
      T.align p z := by
  have f := T.frame h
  have he : e (rawConn (plain (T.g p)) z) = frameMid (tetrad (T.g p) z) := by
    change e (plain (T.g p) z).conn = _
    rw [(T.valid h hz).conn]
    exact f.canon_e
  have sc (m : Frame) : frameScale X m 1 (fun _ => 0) = m := by
    funext i
    simp only [frameScale, one_smul, zero_smul, add_zero]
  simp only [gaugeLift, liftPoint, he, one_smul, pd_const, sc, dual_frameMid f.det]
  rfl

private lemma register_pt [GaugeAPI] {g : MetricField} {u v : Field} {H : V 4 → Mat 6 6}
    (hu : ∀ᶠ y in 𝓝 z, Sound u g y) (hv : ∀ᶠ y in 𝓝 z, Sound v g y)
    (he : gaugeLift (rawConn u) (rawConn v) (fun _ => 1) =ᶠ[𝓝 z] H) :
    factor (H z) = 1 ∧ changeGauge (rawConn u) H z = rawConn v z ∧
      H z *ᵥ rawTr u z = rawTr v z := by
  have u0 := hu.self_of_nhds
  have v0 := hv.self_of_nhds
  have h3 : (3 : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  obtain ⟨-, hf, hc, hi⟩ := lift_vac (κ := 0) (r := fun _ => 1)
    (u0.conn_regular.of_le h3) (v0.conn_regular.of_le h3)
    (cd_rawTr (u0.smooth.of_le h3)) (cd_rawTr (v0.smooth.of_le h3))
    contDiffAt_const one_ne_zero (by
      refine subset_closure (mem_interior_iff_mem_nhds.mpr ?_)
      filter_upwards [hu, hv] with y su sv
      refine ⟨vac_of_exact su.diff su.exact, vac_of_exact sv.diff sv.exact, ?_, ?_⟩
      · unfold rawConn
        rw [Raw.metric_conn, Raw.metric_conn, su.metric, sv.metric, one_pow, one_smul]
      · change (v y).I.Ω = 1 * (u y).I.Ω
        rw [su.omega, sv.omega, one_mul])
  rw [he.self_of_nhds] at hf hi
  exact ⟨hf, (changeGauge_congr rfl he.symm).trans hc, hi⟩

variable [GaugeAPI]

lemma align_pt (h : OK p z) (hz : 0 < x z) :
    factor (T.align p z) = 1 ∧
      changeGauge (rawConn (plain (T.g p))) (T.align p) z = rawConn (T.raw p) z ∧
      T.align p z *ᵥ rawTr (plain (T.g p)) z = rawTr (T.raw p) z := by
  have e := h.eventually.and (continuous_x.continuousAt.eventually (lt_mem_nhds hz))
  exact register_pt (e.mono fun _ h => (T.valid h.1 h.2).sound)
    (h.eventually.mono fun _ => T.sound)
    (e.mono fun _ h => T.lift_eq h.1 h.2)

lemma align_eq [TransformAPI] (h : OK p z) (hz : 0 < x z) :
    gaugeRaw (plain (T.g p)) (T.align p) z = T.raw p z := by
  obtain ⟨hf, -, hi⟩ := T.align_pt h hz
  refine ((T.valid h hz).sound.gauge (T.cdAlign h)
    (h.eventually.mono fun _ => T.gaugeAlign) hf).ext (T.sound h) hz.ne' ?_ ?_
  · filter_upwards [h.eventually, continuous_x.continuousAt.eventually (lt_mem_nhds hz)] with y h hy
    exact (gaugeRaw_conn _ ((T.cdAlign h).differentiableAt (by simp))
      (h.eventually.mono fun _ => T.gaugeAlign)).trans (T.align_pt h hy).2.1
  · exact (gaugeI_vec _ _).trans hi

end Template

end

/-!
## Initial gauge of the input slab

Away from infinity we can gauge the scale tractor to agree with the reference
by a shift (division by `x`). This is needed only where we start the threads
used to recolor the slab. They start a definite distance from infinity. So
we cut off the shift.

After this shift in canonical gauges, we also apply the smooth gauge change
from canonical to reference. Thus the setup is a fixed point on the reference,
favorable for perturbation estimates.
-/

section

def floorX : ℝ := Thread.shift (-0.001) 0

lemma floorX_pos : 0 < floorX := by
  rw [floorX, Thread.shift_neg, zero_mul, zero_add]
  exact mul_pos (by norm_num) (Thread.gain_pos _)

lemma shift_floor {t r : ℝ} (ht : 0.001 ≤ t) (hr : 0 < r) :
    floorX < Thread.shift (-t) r := by
  rw [floorX, Thread.shift, Thread.shift, add_lt_add_iff_left]
  exact lt_of_le_of_lt
    (mul_le_mul_of_nonpos_left
      (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg ht) (by norm_num)))
      (by norm_num))
    (mul_lt_mul_of_pos_right (sub_lt_sub_right hr _) (Real.exp_pos _))

def trim (r : ℝ) : ℝ := Real.smoothTransition (2 * r / floorX - 1) / r

lemma cd_trim : ContDiff ℝ ∞ trim := by
  rw [contDiff_iff_contDiffAt]
  intro r
  by_cases h : r = 0
  · subst r
    refine contDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds (half_pos floorX_pos)] with r hr
    have hle : 2 * r / floorX ≤ 1 := (div_le_one floorX_pos).mpr (by linarith only [hr])
    rw [trim, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hle), zero_div]
  · exact (Real.smoothTransition.contDiff.comp
      (((contDiff_const.mul contDiff_id).div_const floorX).sub contDiff_const)).contDiffAt.div
        contDiffAt_id h

lemma mul_trim {r : ℝ} (hr : floorX < r) : r * trim r = 1 := by
  have h : 1 ≤ 2 * r / floorX - 1 := le_sub_iff_add_le.mpr <|
    (le_div_iff₀ floorX_pos).mpr (by linarith only [hr])
  rw [trim, Real.smoothTransition.one_of_one_le h, one_div, mul_inv_cancel₀ (floorX_pos.trans hr).ne']

lemma Valid.cd_normal [BridgeAPI] {g : MetricField} {z : V 4} (h : Valid g z) :
    ContDiffAt ℝ ∞ (normal g) z := by
  rw [← show (fun y => (plain g y).I.n) = normal g from funext (n_plain g)]
  exact cd_middle (Tcr.cd_vec (cd_rawI h.sound.smooth))

private lemma null_eq {a b : Tcr} (ha : a.dot a = 0) (hb : b.dot b = 0)
    (ho : a.Ω = b.Ω) (hn : a.n = b.n) (hp : b.Ω ≠ 0) : a = b := by
  suffices hs : a.s = b.s from Prod.ext ho (Prod.ext hn hs)
  rw [Tcr.dot, ho, hn] at ha
  rw [Tcr.dot] at hb
  apply mul_left_cancel₀ hp
  linear_combination (ha - hb) / 2

private lemma match_normal {a b : Tcr} {d : V 4} (ha : a.dot a = 0) (hb : b.dot b = 0)
    (ho : a.Ω = b.Ω) (hn : a.n + a.Ω • d = b.n) (hp : b.Ω ≠ 0) :
    parabolic 1 1 d *ᵥ a.vec = b.vec := by
  rw [← gaugeI_vec]
  congr 1
  have h := isGauge_parabolic d one_ne_zero (pull_one _)
  refine null_eq ((gaugeI_dot _ h _).trans ha) hb ?_ ?_ hp
  · rw [gaugeI_Ω _ h, parabolic_factor, one_mul, ho]
  · rw [gaugeI_n _ h, parabolic_quotientMap, Matrix.one_mulVec,
      parabolic_shift 1 1 d (by rw [Matrix.det_one]; exact one_ne_zero), hn]

private lemma parabolic_id : parabolic 1 1 0 = 1 := by
  refine Matrix.ext_of_mulVec_single (fun i => ?_)
  rw [parabolic_mulVec, Matrix.one_mulVec]
  generalize (Pi.single i 1 : V 6) = v
  simp [bil_zero_left]
  change tx (v 0) (tx (sp v 0) (sp (sp v))) = v
  rw [tx_sp, tx_sp]

namespace Template
open SmoothBranching.Extensions
variable (T : Template)

def correction (p : V 4) (g : MetricField) (z : V 4) : V 4 :=
  trim (x z) • (normal (T.g p) z - normal g z)

def startGauge (p : V 4) (g : MetricField) (z : V 4) : Mat 6 6 :=
  T.align p z * parabolic 1 1 (T.correction p g z)

def src (p : V 4) (g : MetricField) : Field :=
  gaugeRaw (plain g) (T.startGauge p g)

variable {p z : V 4} {g : MetricField}

lemma start_eq (p : V 4) : T.startGauge p (T.g p) = T.align p := by
  funext y
  rw [startGauge, correction, sub_self, smul_zero, parabolic_id, mul_one]

lemma gauge_start (h : OK p z) (g : MetricField) : IsGauge (T.startGauge p g z) :=
  (T.gaugeAlign h).mul (isGauge_parabolic _ one_ne_zero (pull_one _))

variable [BridgeAPI]

lemma cd_start (h : OK p z) (hg : Valid g z) : ContDiffAt ℝ ∞ (T.startGauge p g) z :=
  (T.cdAlign h).matrix_mul (cd_parabolic contDiffAt_const one_ne_zero contDiffAt_const
    ((cd_trim.comp_contDiffAt z (contDiffAt_x h.lt)).smul
      ((T.valid h hg.x_mem.1).cd_normal.sub hg.cd_normal)))

variable [GaugeAPI]

lemma match_src (h : OK p z) (hg : Valid g z) (hz : floorX < x z) :
    rawTr (T.src p g) z = rawTr (T.raw p) z := by
  have a := hg.sound
  have b := (T.valid h hg.x_mem.1).sound
  have e := match_normal (d := T.correction p g z)
    a.exact.normEq b.exact.normEq (a.omega.trans b.omega.symm)
    (by
      rw [n_plain, n_plain, a.omega, correction, smul_smul, mul_trim hz, one_smul,
        add_sub_cancel])
    (b.omega.trans_ne hg.x_mem.1.ne')
  rw [rawTr, src, gaugeRaw_I, gaugeI_vec, startGauge, ← Matrix.mulVec_mulVec, e]
  exact (T.align_pt h hg.x_mem.1).2.2

variable [TransformAPI]

lemma sound_src (h : OK p z) (hg : Valid g z) :
    Sound (T.src p g) g z := by
  refine hg.sound.gauge (T.cd_start h hg)
    (h.eventually.mono fun _ h => T.gauge_start h _) ?_
  rw [startGauge, (T.gaugeAlign h).factor_mul (isGauge_parabolic _ one_ne_zero (pull_one _)),
    parabolic_factor, (T.align_pt h hg.x_mem.1).1, mul_one]

lemma src_eq (h : OK p z) (hz : 0 < x z) :
    T.src p (T.g p) z = T.raw p z := by
  rw [src, T.start_eq]
  exact T.align_eq h hz

end Template

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Recolor
