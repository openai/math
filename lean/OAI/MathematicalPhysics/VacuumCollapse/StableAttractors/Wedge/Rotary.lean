module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Wheel
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.PoseAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Motion
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.FJ
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSpaceSlice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack
import Mathlib.Analysis.Calculus.Deriv.Prod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.JEq
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDot
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCholesky
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzSlice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Chart
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorIdentities
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.BracketAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthScreen
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthSpin
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthSpinPull
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinFieldAPI

/-!
# Spin formula on a posed ray

Along an exactly posed configuration, write the spin defect via
the angular slice metric, angular rates and screen transition angle.
Then use this to derive the exact effects of Wheel's tilt instruction.
Main results `Cfg.Live.rotary` (spin formula),
`defect_tilt`, `defect_shear`. Everything here is classical finite-dimensional
geometry and calculus; no Cur estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge

set_option autoImplicit false

@[expose] public section
noncomputable section

open Extensions
open scoped EO Est

open _root_.Filter Topology Set _root_.Function Source Cyl ER Gauge
open scoped Accelerate

variable {c : Config}

namespace Wheel

theorem temporal_prepend {n : ℕ} {g : Mat (n+1)} (hg : Temporal g)
    (v : X n) {A : Mat n} (hA : A.det ≠ 0) :
    Temporal (g.pull (Mat.prepend 1 v A)) :=
  hg.pull_time (by simpa [Mat.prepend_det]) X.cons_one_zero

theorem J_pos {z : Pose c} (h : z.Valid) : 0 < (J z).det := h.fwd_det _

theorem J_reg {z : Pose c} (h : z.Valid) : CAt ⊤ J z :=
  (h.smooth_jac focus).chain (f := fun w => (w, focus)) (by est)

theorem pole_ne : poleRay.2 0 ≠ 0 := by simp [poleRay, Source.lift]

theorem center_reg {z : Pose c} (hz : z.Valid) : CAt ⊤ Pose.center z :=
  FJ.center contDiffAt_id hz

namespace Marker
variable {m : Marker c}

theorem Valid.temporal (h : m.Valid) : Temporal (Mat.pull (unpack m.2) (bar (J m.1))) :=
  temporal_prepend h.2 _ (J_pos h.1).ne'

theorem Valid.Q_pos (h : m.Valid) : m.Q.PosDef :=
  let a := h.temporal.slice_posDef
  (Mat.slice_pos_iff a.symm).2 fun _ hv _ ↦ a.pos _ hv

theorem Valid.Q00 (h : m.Valid) : 0 < m.Q 0 0 := by
  rw [← Mat.bil_axis_axis m.Q]; apply h.Q_pos.pos
  intro e; simpa using congrFun e 0

theorem Valid.Q_reg (h : m.Valid) : CAt ⊤ Q m := by
  unfold Q
  refine (Mat.slice_reg _).chain ((Mat.slice_reg _).chain ?_)
  exact (CAt.unpack contDiffAt_snd).pull
    (Mat.prepend_reg (.const 1) (.const 0) ((J_reg h.1).chain contDiffAt_fst))

theorem Valid.scale_pos (h : m.Valid) : 0 < m.scale :=
  div_pos (mul_pos (by norm_num) (Real.sqrt_pos.2 h.Q_pos.det_pos)) h.Q00

theorem Valid.r_reg (h : m.Valid) : CAt ⊤ r m := by
  have := h.Q_reg
  unfold r; est
  exact h.Q00.ne'

theorem Valid.scale_reg (h : m.Valid) : CAt ⊤ scale m := by
  have hq := h.Q_reg
  have hd := hq.det
  unfold scale; est
  · exact h.Q_pos.det
  · exact h.Q00.ne'

/-! ### Screen transition -/

/-- Matrix of last two components of the screen vectors (columns). -/
private def tails (g : Mat 4) (p : X 3) : Mat 2 :=
  fun i j ↦ screenPair g p j i.succ.succ

variable {g : Mat 4}

private theorem triangular (hg : Temporal g) (p : X 3) :
    0 < tails g p 0 0 ∧ tails g p 1 0 = 0 ∧ 0 < (tails g p).det := by
  have a := Real.sqrt_pos.2 (screen_pos hg p 0)
  have b := Real.sqrt_pos.2 (screenW_pos hg p)
  have i : 0 < tails g p 0 0 := by
    simpa only [tails, screenPair, Matrix.cons_val_zero, screenY, Pi.smul_apply,
      screen, X.cons_succ, Pi.single_eq_same, smul_eq_mul, mul_one, inv_pos] using a
  have j : tails g p 1 0 = 0 := by
    simp only [tails, screenPair, Matrix.cons_val_zero, screenY, Pi.smul_apply, screen,
      X.cons_succ, Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), smul_zero]
  have k : 0 < tails g p 1 1 := by
    simpa only [tails, screenPair, Matrix.cons_val_one, Matrix.cons_val_zero, screenZ,
      Pi.smul_apply, screenW, Pi.sub_apply, screen, X.cons_succ,
      Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
      mul_zero, sub_zero, smul_eq_mul, mul_one, inv_pos] using b
  refine ⟨i, j, ?_⟩
  rw [Mat.det, Matrix.det_fin_two]
  simpa only [Mat.toMatrix_apply, j, mul_zero, sub_zero] using mul_pos i k

variable {z : Pose c}

private theorem tail_J (hz : z.Valid) (v : X 3) : X.tail ((J z).mv v) = z.axes.mv (X.tail v) := by
  have da : DifferentiableAt ℝ z.angular 0 := by
    unfold Pose.angular AM.eval
    exact (CAt.pi_iff.2 fun i ↦ Tape.cAt_eval _ _).diff1
  have df := ((((hz.fwd_reg focus).diff le_top).along_line v).sub_const focus).xtail
  have p := hasDerivAt_affine focus v 0
  have dg := da.along_path (p.sub_const focus).xtail (by simp)
  have cp := p.continuousAt
  unfold J Pose.axes; rw [jac_mv, jac_mv]
  refine df.unique (dg.congr_of_eventuallyEq ?_)
  have ev := cp.eventually (by simp only [zero_smul, add_zero]; exact hz.fwd_germ)
  filter_upwards [ev] with s hs
  simp [hs, Pose.model, here]

private theorem pair_time (g : Mat 4) (p : X 3) (i : Fin 2) : screenPair g p i 0 = 0 := by
  fin_cases i
  · exact screenY_time _ _
  · exact screenZ_time _ _

private theorem pushed_dot (hz : z.Valid) (g : Mat 4) (j : Fin 2) :
    X.cons 0 z.ray.2 ⬝ᵥ (bar (J z)).mv (screenPair g poleRay.2 j) = 0 := by
  change X.cons 0 ((J z).inv.tp.mv poleRay.2) ⬝ᵥ _ = 0
  simp only [bar, Mat.prepend_mv, X.dot_cons, zero_mul, zero_add, smul_zero, add_zero]
  rw [dotProduct_comm, Mat.dot_tp_mv, Mat.inv_mv_mv (J_pos hz).ne']
  have h := screenPair_dot g pole_ne 0 j
  rw [X.dot_tail] at h
  simpa using h

private theorem twist_ok (hz : z.Valid) (hg : Temporal g) :
    TwistOK (twist g (bar (J z)) poleRay.2 z.ray.2) := by
  let A := bar (J z)
  let G := g.pull A
  let p := poleRay.2
  let q := z.ray.2
  let T := twist g A p q
  let Y := screenPair g q
  let V j := A.mv (screenPair G p j)
  have hG : Temporal G := temporal_prepend hg _ (J_pos hz).ne'
  have vt (j) : V j 0 = 0 := by simp [V, A, bar, Mat.prepend_mv, pair_time]
  have tailsV (i j : Fin 2) :
      V j i.succ.succ = (z.axes.mm (tails G p)) i j := by
    change X.tail (X.tail (V j)) i = _
    simp only [V, A, bar, Mat.prepend_mv, X.tail_cons, tail_J hz, smul_zero, add_zero]
    rw [Mat.mv_apply, Mat.mm_apply]
    rfl
  obtain ⟨a, _, d⟩ := triangular hg q
  obtain ⟨a', b', d'⟩ := triangular hG p
  change TwistOK T
  constructor
  · -- oriented change of basis
    have e : (tails g q).mm T = z.axes.mm (tails G p) := by
      funext i j
      have he : T 0 j • Y 0 + T 1 j • Y 1 = V j :=
        screen_decomp hg hz.ray_neg.ne (vt j) (pushed_dot hz G j)
      rw [← tailsV, ← he, Mat.mm_apply, Fin.sum_univ_two, mul_comm _ (T 0 j),
        mul_comm _ (T 1 j)]
      rfl
    have : 0 < (tails g q).det * T.det := by
      rw [← Mat.det_mm, e, Mat.det_mm]; exact mul_pos hz.axes_det d'
    exact pos_of_mul_pos_right this d.le
  · -- not antipodal
    have n : Y 0 + V 0 ≠ 0 := by
      have : 0 < (Y 0 + V 0) ((0 : Fin 2).succ.succ) := by
        rw [Pi.add_apply, tailsV, Mat.mm_apply, Fin.sum_univ_two, b', mul_zero, add_zero]
        exact add_pos a (mul_pos (hz.axes_pos _) a')
      intro e; rw [e] at this; exact lt_irrefl _ this
    have h := Oriented.pos hg n (by simp only [dtCov_dot, Pi.add_apply, Y, pair_time, vt, add_zero])
    have v : g.bil (V 0) (V 0) = 1 := by
      unfold V; rw [← Mat.pull_bil, screenPair_ortho hG, ite_eq_left rfl]
    have y : g.bil (Y 0) (Y 0) = 1 := screenY_unit hg q
    rw [Mat.bil_add_left, Mat.bil_add_right, Mat.bil_add_right,
      hg.lorentz.symm.bil (V 0) (Y 0), v, y] at h
    change -1 < g.bil (Y 0) (V 0)
    linarith only [h]

theorem Valid.twist_ok (h : m.Valid) :
    TwistOK (twist (unpack m.2) (bar (J m.1)) poleRay.2 m.1.ray.2) :=
  Marker.twist_ok h.1 h.2

theorem Valid.alpha_reg (h : m.Valid) : CAt ⊤ alpha m := by
  unfold alpha
  have ha := twistAngle_cAt h.twist_ok.cos
  have ht := twist_cAt h.2 h.temporal pole_ne h.1.ray_neg.ne
  refine ha.chain (f := fun m : Marker c ↦ twist (unpack m.2) (bar (J m.1)) poleRay.2 m.1.ray.2) ?_
  refine ht.chain (f := fun m : Marker c ↦ (unpack m.2, bar (J m.1), poleRay.2, m.1.ray.2)) ?_
  have hu : CAt ⊤ (fun m ↦ unpack m.2) m := CAt.unpack contDiffAt_snd
  have hb : CAt ⊤ bar (J m.1) := Mat.prepend_reg (.const 1) (.const _) (by est)
  have hj := J_reg h.1
  have hr : CAt ⊤ Pose.ray m.1 :=
    (h.1.smooth_cot poleRay).chain (f := fun z : Pose c ↦ (z, poleRay)) (by est)
  est

end Marker
end Wheel

namespace Cfg
open Wheel

/-- Angle in chart screen basis. -/
def phase (x : Cfg c) (t : ℝ) := x.angle t - (x.marker t).alpha

/-- Configuration hypotheses for all calculations at a time. -/
structure Live (x : Cfg c) (b : Rates) (t : ℝ) : Prop where
  good : Source.Good c b
  valid : (x.pose t).Valid
  frame : CAt c.arity x.frame t
  metric : CAt c.arity x.lab ((x.pose t).event t)
  temporal : Temporal (tensor x.lab ((x.pose t).event t))

namespace Live
variable {x : Cfg c} {b : Rates} {t : ℝ} (h : x.Live b t)
include h

omit h in
theorem room_of_good (hg : Source.Good c b) : (c.N : ℕ∞) + 5 ≤ c.arity := by
  have := hg.many
  have := hg.deep
  unfold Config.arity
  exact_mod_cast show c.N + 5 ≤ _ from by omega

theorem room : (c.N : ℕ∞) + 5 ≤ c.arity := room_of_good h.good

theorem pose_reg : CAt c.arity x.pose t := h.frame.fst

theorem event_reg : CAt c.arity (fun s ↦ (x.pose s).event s) t :=
  FJ.event h.pose_reg h.valid contDiffAt_id

theorem temp {k : ℕ∞} (l : k ≤ c.arity) : TemporalAt k (tensor x.lab) ((x.pose t).event t) :=
  tensor_temporalAt (h.metric.lower l) h.temporal

theorem nearby : ∀ᶠ s in 𝓝 t, x.Live b s := by
  have e := h.event_reg.continuousAt
  filter_upwards [h.frame.eventually (by simp), h.pose_reg.continuousAt h.valid.eventually,
    e.eventually (h.metric.eventually (by simp)),
    e.eventually ((h.temp le_rfl).eventually (by simp))] with s hf hv hm ht
  exact ⟨h.good, hv, hf, hm, ht.temporal⟩

theorem ticket_eq : x.ticket b t = x.defect b t := by
  have := h.room
  unfold defect
  rw [frameVel_eq h.valid (h.temp (by enat_omega))]
  rfl

theorem error_eq : x.error b t = (x.frame t).action (-(x.defect b t)) := by
  have := h.room
  rw [defect, neg_sub]
  exact Frame.error_eq h.valid b _ (h.temp (by enat_omega))

omit h in
theorem marker_eq (x : Cfg c) (t : ℝ) : x.marker t = (x.pose t, x.lab ((x.pose t).event t)) := rfl

theorem marker_valid : (x.marker t).Valid := ⟨h.valid, h.temporal⟩
theorem lens_valid : (x.lens t).Valid := h.marker_valid

theorem marker_reg : CAt 1 x.marker t := by
  have := h.room
  have r := h.metric.chain (f := fun s ↦ (x.pose s).event s) h.event_reg
  exact CAt.lower (h.pose_reg.prodMk r) (by enat_omega)

theorem r_diff : DifferentiableAt ℝ (fun s ↦ (x.marker s).r) t :=
  ((h.marker_valid.r_reg.lower le_top).chain h.marker_reg).diff1

open Ray

-- aligned spacetime, pole

local notation "G" => (pullMetric x.chart (tensor x.lab))
local notation "P" => (poleRay)
local notation "poleTime" => (event t P)

theorem pose_one : CAt 1 x.pose t :=
  h.pose_reg.lower (by have := h.room; enat_omega)

private theorem chartAt : ChartAt 2 x.chart poleTime := by
  have := h.room
  exact ⟨chart_reg (show CAt _ x.pose t from h.pose_reg.lower (by enat_omega)) h.valid,
    .of_forall (chart_time _), (chart_det (x := poleTime) h.pose_one h.valid).ne'⟩

omit h in
private theorem chart_pole : x.chart poleTime = (x.pose t).event t := rfl

private theorem temp_pole : TemporalAt 2 (tensor x.lab) (x.chart poleTime) := by
  rw [chart_pole]
  exact h.temp (by have := h.room; enat_omega)

private theorem pulled : TemporalAt 2 G poleTime :=
  h.chartAt.temporalAt h.temp_pole

omit h in
private theorem cot_eq : cot x.chart t P = (x.pose t).ray := rfl

private theorem spatial_jac {u : X 4} (hu : u 0 = 0) :
    (jac x.chart poleTime).mv u = (bar (J (x.pose t))).mv u := by
  unfold chart bar
  rw [chart_mv (x := poleTime) h.pose_one h.valid, Mat.prepend_mv,
    hu, zero_smul, zero_smul, zero_add, add_zero, one_mul]
  rfl

private theorem spatial_bil {u v : X 4} (hu : u 0 = 0) (hv : v 0 = 0) :
    (G poleTime).bil u v =
      (Mat.pull (unpack (x.marker t).2) (bar (J (x.pose t)))).bil u v := by
  unfold pullMetric
  rw [Mat.pull_bil, Mat.pull_bil, h.spatial_jac hu, h.spatial_jac hv, chart_pole]
  rfl

private theorem Q_at : (x.marker t).Q = (G poleTime).slice.slice := by
  apply Mat.ext_bil
  intro a b
  unfold Marker.Q
  simp only [← Mat.bil_slice]
  rw [h.spatial_bil (by simp) (by simp)]
  rfl

omit h in
private theorem screen_congr {g k : Mat 4}
    (h : ∀ {u v : X 4}, u 0 = 0 → v 0 = 0 → g.bil u v = k.bil u v)
    (p : X 3) : screenPair g p = screenPair k p := by
  have a i : screen p i 0 = 0 := rfl
  have w : screenW g p = screenW k p := by
    simp only [screenW, h (a 0) (a 0), h (a 0) (a 1)]
  have z : screenW k p 0 = 0 := by simp [screenW, a]
  simp only [screenPair, screenY, screenZ, w, h (a 0) (a 0), h z z]

private theorem twist_eq :
    twist (tensor x.lab (x.chart poleTime)) (jac x.chart poleTime)
        P.2 (cot x.chart t P).2 =
      twist (unpack (x.marker t).2) (bar (J (x.pose t))) P.2 (x.pose t).ray.2 := by
  rw [cot_eq]
  funext i j
  unfold twist
  rw [h.spatial_jac (Marker.pair_time _ _ _)]
  have hs := screen_congr h.spatial_bil P.2
  unfold pullMetric at hs
  rw [hs]
  rfl

private theorem twist_spin_of_drive (d : drive G b.κ t P = 0) :
    HasDerivAt (fun s ↦ (x.marker s).alpha)
      (Cyl.spin (tensor x.lab) t (x.pose t).ray - Cyl.spin G t P) t := by
  rw [← cot_eq]
  have hc := deriv_twistAngle_cot (y := fun _ ↦ P) (κ := b.κ)
    h.chartAt h.temp_pole pole_ne h.valid.ray_neg.ne
    (by rw [h.twist_eq]; exact h.marker_valid.twist_ok)
    (by rw [d]; exact hasDerivAt_const _ _)
  apply hc.congr_of_eventuallyEq
  filter_upwards [h.nearby]
  intro a ha
  exact congrArg twistAngle ha.twist_eq.symm

/-! ### Closed spin equation

Once in a chart where phase drift is aligned at the pole, we need the spin
for that metric, intrinsically (no change of charts). -/

structure Closed (c : Config) (b : Rates) (g : GField) (t : ℝ) : Prop where
  order : 1 ≤ c.N
  temp : TemporalAt 2 g (event t P)
  germ : ∃ f σ, Source.Aligned c b f σ ∧
    (fun u ↦ -H g 0 t (Source.lift u)) =ᶠ[𝓝 pole] f

theorem frame_D : HasDerivAt x.frame (deriv x.frame t) t :=
  (h.frame.diff (by have := h.room; enat_omega)).hasDerivAt

private theorem closed (hp : (x.defect b t).1 = 0) : Closed c b G t := by
  have := h.room
  refine ⟨le_trans (by decide) h.good.many, h.pulled, ?_⟩
  have ha := Frame.aligned (z := x.frame t) h.valid b (h.temp (by enat_omega))
  refine ⟨_, _, ha, ?_⟩
  have pose : deriv x.pose t = (frameVel (tensor x.lab) b t (x.frame t)).1 :=
    h.frame_D.fst_val.deriv.trans (sub_eq_zero.mp hp)
  have cc : ContinuousAt (fun u : Stage ↦ x.chart (X.cons t u.1)) pole :=
    h.chartAt.reg.continuousAt.comp (f := fun u : Stage ↦ X.cons t u.1) (by fun_prop)
  filter_upwards [cc.eventually h.temp_pole.eventually_temporal] with u hu
  simp only [Frame.h, ← pose]
  exact (pose_h_eq h.pose_one h.valid u hu).symm

section
omit h

namespace Closed
variable {g : X 4 → Mat 4} (a : Closed c b g t)
include a

private theorem good : Ray.Good g 0 t P :=
  good_null.mpr ⟨a.temp, fun e ↦ pole_ne (congrFun e _)⟩

private theorem good_near : ∀ᶠ u in 𝓝 pole, Ray.Good g 0 t (Source.lift u) :=
  (continuousAt_const.prodMk (Source.lift_reg pole).continuousAt).eventually a.good.eventually

omit a in
private theorem rhs_at {f : Stage → ℝ} {u : Stage}
    (h : Ray.Good g 0 t (Source.lift u))
    (e : (fun v ↦ -H g 0 t (Source.lift v)) =ᶠ[𝓝 u] f) :
    Ray.rhs g 0 t (Source.lift u) =
      fderiv ℝ Source.lift u (drift f u) - (0, pd (.inl 0) f u • (Source.lift u).2) := by
  have hd : DifferentiableAt ℝ (H g 0 t) (Source.lift u) :=
    (h.reg_H.chain (f := fun z ↦ (t, z)) (by est)).diff (by decide)
  unfold Ray.rhs
  have he : fderiv ℝ (H g 0 t) (Source.lift u) (0, (Source.lift u).2) =
      H g 0 t (Source.lift u) := by
    rw [← h.taut_rhs, ← omega_hamil]; simp [Ray.omega, taut, Ray.rhs]
  rw [hamil_lift hd he]
  simp only [drift, pd, e.eq_of_nhds, e.fderiv_eq]

private theorem rhs_pole : Ray.rhs g 0 t P = -(0, b.κ • P.2) := by
  obtain ⟨_, _, hf, e⟩ := a.germ
  show Ray.rhs g 0 t (Source.lift pole) = _
  rw [rhs_at a.good e, hf.vert, hf.drift_zero, map_zero, zero_sub]
  rfl

local notation "E" => (StableAttractors.axis (X 4))

/-- Along spatial displacements at fixed momentum, velocity remains
orthogonal to each angular coordinate axis. -/
private theorem orth {f : Stage → ℝ} (hf : (fun u ↦ -H g 0 t (Source.lift u)) =ᶠ[𝓝 pole] f)
    (j : Fin 2) :
    ∀ᶠ y in 𝓝 focus, g (X.cons t y) j.succ.succ ⬝ᵥ X.cons 1 (drift f (y, 0)).1 = 0 := by
  have cp : Tendsto (fun y ↦ (y, (0 : X 2))) (𝓝 focus) (𝓝 pole) :=
    continuousAt_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [cp.eventually a.good_near, cp.eventually (eventually_eventually_nhds.mpr hf)]
    with y hy he
  have vv : X.cons 1 (drift f (y, 0)).1 = event 1 (Ray.rhs g 0 t (Source.lift (y, 0))) := by
    simp [rhs_at hy he, lift_fderiv, event]
  change (g (event t (Source.lift (y, 0)))).mv _ _ = 0
  rw [vv, hy.base, Mat.mv_smul, hy.mv_velocity]
  simp [Ray.momentum, Ray.cov, Source.lift]

/-- The mixed term in the metric is determined to angular first order
by the spatial term and the aligned expansion. -/
private theorem mixed (i j : Fin 2) :
    pd i.succ.succ g poleTime j.succ.succ 0 =
      -b.b i * g poleTime j.succ.succ i.succ.succ := by
  obtain ⟨f, _, hf, e⟩ := a.germ
  let y (s : ℝ) := focus + s • StableAttractors.axis (X 3) i.succ
  have dy : HasDerivAt y _ 0 := hasDerivAt_affine _ _ _
  have yz : y 0 = focus := by simp [y]
  have dg : HasDerivAt (fun s ↦ g (X.cons t (y s))) (pd i.succ.succ g poleTime) 0 := by
    unfold pd
    rw [X.axis_succ]
    exact (a.temp.smooth.diff (by decide)).along_path ((hasDerivAt_const _ t).xcons dy)
      (by rw [yz]; rfl)
  have df : HasDerivAt (fun s ↦ drift f (y s, 0))
      (b.b i • StableAttractors.axis Stage (.inl i.succ)) 0 := by
    rw [← hf.drift_slow a.order i]
    have := hf.reg
    have dd : CAt 1 (drift f) pole := by unfold drift; dsimp only; est
    exact dd.diff1.along_path
      (dy.prodMk (hasDerivAt_const _ _)) (by rw [yz]; rfl)
  have dv : HasDerivAt (fun s ↦ X.cons 1 (drift f (y s, 0)).1) (b.b i • E i.succ.succ) 0 := by
    rw [X.axis_succ, ← X.cons_smul, mul_zero]
    exact (hasDerivAt_const _ _).xcons df.fst_val
  have eq := ((hasDerivAt_pi.mp dg j.succ.succ).dotProd dv).unique
    ((hasDerivAt_const _ 0).congr_of_eventuallyEq (by
      exact dy.continuousAt.eventually (by rw [yz]; exact a.orth e j)))
  have dot (v : X 4) k : v ⬝ᵥ E k = v k := by simp [dotProduct]
  rw [yz, show ((focus, 0) : Stage) = pole from rfl, hf.drift_zero, Prod.fst_zero,
    X.cons_one_zero,
    dotProduct_smul, dot, dot] at eq
  rw [neg_mul]; exact eq_neg_of_add_eq_zero_left eq

local notation "iy" => (Fin.succ (Fin.succ (0 : Fin 2)))
local notation "iz" => (Fin.succ (Fin.succ (1 : Fin 2)))

private theorem entries : let u := g poleTime
    let d := pd 0 g poleTime
    let v := fun k ↦ christ g poleTime k 0 iy
    u.bil (E iy) v = d iy iy / 2 ∧
    u.bil (E iz) v = (d iy iz + gap b * u iy iz) / 2 := by
  have h := a.temp
  have m : MetricAt 1 g poleTime := (h.of_le (by decide)).metricAt
  simp only [Mat.bil_axis_left, Mat.mv_apply, christ_lower m]
  constructor
  · ring
  have s := h.eventually_temporal.mono (fun _ h ↦ h.lorentz.symm)
  rw [pd_symm s iy 0, pd_symm s iz 0, a.mixed, a.mixed,
    h.temporal.lorentz.symm iz iy]
  unfold gap; ring

omit a in
private theorem screen_radial {p : X 3} (hp : p 0 ≠ 0) : fderiv ℝ (fun q ↦ screen q 0) p p = 0 := by
  have r := CAt.pi_iff.mp (screen_cAt hp) 0
  have d : HasDerivAt (fun s : ℝ ↦ s • p) p 1 := by
    simpa using (hasDerivAt_id' (1 : ℝ)).smul_const p
  apply ((r.diff le_top).along_path d (one_smul ℝ p)).unique
  refine (hasDerivAt_const (1 : ℝ) (screen p 0)).congr_of_eventuallyEq ?_
  filter_upwards [eventually_ne_nhds (one_ne_zero (α := ℝ))] with s hs
  rw [screen_smul hs]

omit a in
private theorem screen_pole (i : Fin 2) : screen P.2 i = E i.succ.succ := by
  unfold screen; rw [X.axis_succ]
  simp only [poleRay, Source.lift, pole, Pi.neg_apply, X.cons_succ, Pi.zero_apply, neg_zero,
    zero_div]
  congr 1; funext j
  cases j using Fin.cases <;> simp [Pi.single_apply, (Fin.succ_ne_zero _).symm]

private theorem polar : let u := g poleTime
    let d := pd 0 g poleTime
    let m := u iy iy
    let n := u iy iz
    let w := u.bil (screenW u P.2) (screenW u P.2)
    Cyl.spin g t P = - ((d iy iz + gap b * n) / 2 - n / m * (d iy iy / 2))
      / Real.sqrt w / Real.sqrt m := by
  obtain ⟨y, z⟩ := a.entries
  simp only [Cyl.spin, a.rhs_pole, Prod.fst_neg, neg_zero, Prod.snd_neg, map_neg,
    map_smul, screen_radial pole_ne, smul_zero, screen_pole, X.cons_one_zero, zero_add,
    Mat.bil_axis_axis, screenZ, Mat.bil_smul_left]
  simp only [screenW, screen_pole, Mat.bil_axis_axis, Mat.bil_sub_left,
    Mat.bil_smul_left, z, y]
  ring

private theorem q00 : 0 < g poleTime iy iy := by
  simpa only [screen_pole, Mat.bil_axis_axis] using screen_pos a.temp.temporal P.2 0

private theorem det_eq : let u := g poleTime
    u.slice.slice.det = u iy iy * u.bil (screenW u P.2) (screenW u P.2) := by
  have hn := a.q00.ne'
  simp only [Mat.det, Matrix.det_fin_two, Mat.toMatrix_apply, Mat.slice,
    screenW, screen_pole, Mat.bil_axis_axis]
  simp only [Mat.bil_sub_left, Mat.bil_sub_right, Mat.bil_smul_left,
    Mat.bil_smul_right, Mat.bil_axis_axis]
  simp only [smul_eq_mul]
  field_simp
  ring

private theorem time_D (i j : Fin 4) :
    HasDerivAt (fun s ↦ g (event s P) i j) (pd 0 g poleTime i j) t := by
  have dg : HasDerivAt (fun s ↦ g (event s P)) (pd 0 g poleTime) t :=
    (a.temp.smooth.diff (by decide)).along_time
  exact hasDerivAt_pi.mp (hasDerivAt_pi.mp dg i) j

private theorem closed_spin : let q s := g (event s P)
    let r s := q s iy iz / q s iy iy
    (2 * Real.sqrt (q t).slice.slice.det / q t iy iy) * Cyl.spin g t P =
      -(deriv r t + gap b * r t) := by
  dsimp only
  have dr := ((a.time_D iy iz).fun_div (a.time_D iy iy) a.q00.ne').deriv
  rw [a.polar, a.det_eq, Real.sqrt_mul a.q00.le, dr]
  have m := a.q00
  have w := screenW_pos a.temp.temporal P.2
  field_simp
  ring

end Closed
end

variable (hp : (x.defect b t).1 = 0)
include hp

/-- Spin defect identity at an instant with exact pose. -/
theorem rotary :
    (x.marker t).scale * ((x.defect b t).2 - deriv x.phase t - b.ω) =
      deriv (fun s ↦ (x.marker s).r) t + gap b * (x.marker t).r := by
  have a := h.closed hp
  have dv : drive G b.κ t P = 0 := by rw [drive, a.rhs_pole, neg_add_cancel]
  have da : HasDerivAt x.angle (deriv x.frame t).2 t := h.frame_D.snd_val
  have de : (x.defect b t).2 = (deriv x.frame t).2 -
      (Cyl.spin (tensor x.lab) t (x.pose t).ray - b.ω) := rfl
  have dp := (da.sub (h.twist_spin_of_drive dv)).deriv
  change deriv x.phase t = _ at dp
  have e : (fun s ↦ (x.marker s).r) =ᶠ[𝓝 t]
      (fun s ↦ (G (event s P)).slice.slice 0 1 / (G (event s P)).slice.slice 0 0) := by
    filter_upwards [h.nearby] with s hs
    rw [Marker.r, hs.Q_at]
  rw [de, dp, e.deriv_eq, Marker.r, Marker.scale, h.Q_at]
  rw [show (_ - _ : ℝ) = -(Cyl.spin G t P) from ?_, mul_neg]
  · exact neg_eq_iff_eq_neg.mpr a.closed_spin
  ring

end Live
end Cfg

/-! ## Tilt instruction -/

namespace Wheel

private theorem cutoff_one {z : Pose c} (hz : z.Valid) : ∀ᶠ y in 𝓝 z.center, cutoff y = 1 := by
  exact cutoff.eventuallyEq_one_of_mem_ball (by
    rw [Metric.mem_ball, dist_eq_norm]
    exact hz.center_near)

namespace Lens
variable (l : Lens c) (b : Rates) (a : Frame c)

theorem marker_reg : CAt ⊤ marker l := by
  unfold marker
  exact contDiffAt_fst.prodMk ((Tape.cAt_value _).chain (f := Prod.snd) (by est))

theorem open_valid : IsOpen {l : Lens c | l.Valid} := by
  apply isOpen_iff_mem_nhds.mpr
  intro l h
  change l.Valid at h
  refine show ∀ᶠ k in 𝓝 l, k.Valid from ?_
  have hu := continuous_unpack.continuousAt.comp (marker_reg l).continuousAt.snd
  filter_upwards [(marker_reg l).continuousAt.fst.eventually h.1.eventually,
    hu.eventually h.2.eventually] with k hv ht
  exact ⟨hv, ht (unpack_swap _)⟩

private theorem g_center : l.g l.1.center = unpack l.marker.2 :=
  congrArg unpack (Tape.evalAt_self l.2 (l.1.event 0))

private theorem g_symm (y : X 3) : (l.g y).Symm := unpack_swap _
private theorem gs_symm (y : X 3) : (l.gs a y).Symm := (l.g_symm y).pull _
private theorem gb_symm (y : X 3) : (l.gb b a y).Symm := (l.gs_symm a y).pull _

private theorem moved_eq : unpack (l.moved b a).2 = l.gb b a l.1.center :=
  unpack_pack_eq (l.gb_symm b a _)

namespace Valid
variable {l} (h : l.Valid)
include h

theorem pose : l.1.Valid := h.1

private theorem g_temp : Temporal (l.g l.1.center) := by rw [g_center]; exact h.2

omit h in
private theorem stretch_det (s : ℝ) : (stretch s).det = 1 := by
  simp [Mat.det, Matrix.det_fin_two, stretch]

private theorem gs_temp : Temporal (l.gs a l.1.center) := by
  apply temporal_prepend h.g_temp
  simp only [Mat.det_mm, Mat.det_inv, bar, Mat.prepend_det, stretch_det]
  have := J_pos h.pose
  positivity

private theorem gb_temp : Temporal (l.gb b a l.1.center) :=
  temporal_prepend (h.gs_temp a) _ (by simp)

theorem moved_valid : (l.moved b a).Valid := by
  refine ⟨h.1, ?_⟩
  rw [moved_eq]; exact h.gb_temp b a

theorem patch_support {y : X 3} (hy : 2 ≤ ‖y - focus‖) : l.patch b a y = 0 := by
  have hc : cutoff y = 0 := cutoff.zero_of_le_dist (by rw [dist_eq_norm]; exact hy)
  rw [patch, h.pose.fwd_support _ (by linarith), graft, hc, zero_smul]

private theorem gs_zero : l.gs 0 = l.g := by
  have hs : stretch 0 = Mat.one 2 := by
    funext i j; fin_cases i <;> fin_cases j <;> simp [stretch, Mat.one_apply]
  funext y
  rw [gs, shear, bar, bar, Prod.snd_zero, hs, Mat.prepend_one, Mat.one_mm,
    Mat.mm_inv (J_pos h.pose).ne', Mat.prepend_one, Mat.pull_one]

private theorem gb_zero : l.gb b 0 = l.g := by
  funext y
  rw [gb, offset, h.gs_zero, Prod.fst_zero, sub_zero, sub_self, push, Pose.dt, map_zero]
  rw [Mat.prepend_one, Mat.pull_one]

theorem graft_zero (y : X 3) : l.graft b 0 y = 0 := by
  rw [graft, h.gb_zero, sub_self, pack_zero, smul_zero]

theorem patch_zero (y : X 3) : l.patch b 0 y = 0 := h.graft_zero b _

theorem bend_zero : l.bend b 0 = 0 := by
  have : l.moved b 0 = l.marker := by rw [moved, h.gb_zero, g_center, pack_unpack]; rfl
  rw [bend, this, sub_self]

/-- Exact shear law of the pulled angular metric. -/
private theorem Q_moved : (l.moved b a).Q = l.marker.Q.pull (stretch a.2) := by
  apply Mat.ext_bil
  intro u v
  simp only [Marker.Q, moved_eq, gb, gs, g_center, ← Mat.bil_slice, Mat.pull_bil]
  simp only [moved, marker, bar, shear, push, Mat.prepend_mv, X.cons_zero,
    X.tail_cons, mul_zero, zero_smul, add_zero, Mat.one_mv, Mat.mm_mv,
    Mat.inv_mv_mv (J_pos h.pose).ne']

omit h in
private theorem stretch_first (Q : Mat 2) (s : ℝ) : let S := Q.pull (stretch s)
    S 0 0 = Q 0 0 ∧ S 0 1 = s * Q 0 0 + Q 0 1 := by
  simp [Mat.pull, Mat.mm_apply, Fin.sum_univ_two, stretch, mul_comm s]

theorem scale_moved : (l.moved b a).scale = l.marker.scale := by
  unfold Marker.scale
  rw [h.Q_moved, Mat.det_pull, stretch_det, (stretch_first _ _).1, one_pow, mul_one]

theorem r_moved : (l.moved b a).r = l.marker.r + a.2 := by
  unfold Marker.r
  rw [h.Q_moved, (stretch_first _ _).1, (stretch_first _ _).2, add_div,
    mul_div_cancel_right₀ _ (Marker.Valid.Q00 h).ne', add_comm]

/-! ### Smoothness in the finite inputs -/

private theorem gpair (y : X 3) : CAt ⊤ (fun p ↦ p.1.1.g p.2) ((l, a), y) := by
  unfold g Tape.evalAt Pose.event
  apply CAt.unpack
  refine (Tape.cAt_eval_joint _).chain (x := ((l, a), y)) (f := fun p ↦ (p.1.1.2,
    Axes.repr _ (X.cons 0 p.2 - X.cons 0 p.1.1.1.center))) ?_
  have := center_reg h.pose
  est

private theorem shear_reg : CAt ⊤ (uncurry shear) (l.1, a.2) := by
  have hj : CAt ⊤ (fun p ↦ J p.1) (l.1, a.2) :=
    (J_reg h.pose).chain (x := (l.1, a.2)) (f := Prod.fst) (by est)
  apply Mat.prepend_reg (.const 1) (.const _)
  apply hj.mm
  refine CAt.mm (Mat.prepend_reg (.const 1) (.const _) ?_)
    (CAt.chain (f := fun p ↦ J p.1) (x := (l.1, a.2)) (Mat.smoothAt_inv (J_pos h.pose).ne') hj)
  simp only [stretch, CAt.pi_iff]; intro i j
  fin_cases i <;> fin_cases j
  · exact .const _
  · exact contDiffAt_snd
  · exact .const _
  · exact .const _

private theorem gspair (y : X 3) : CAt ⊤ (fun p ↦ p.1.1.gs p.1.2 p.2) ((l, a), y) := by
  unfold gs
  exact CAt.pull (h.gpair a y)
    ((h.shear_reg a).chain (x := ((l, a), y)) (f := fun p ↦ (p.1.1.1, p.1.2.2)) (by est))

private theorem offset_reg : CAt ⊤ (fun s ↦ s.1.offset b s.2) (l, a) := by
  have v (g : Lens c × Frame c → X 3 → Mat 4)
      (r : CAt ⊤ (uncurry g) ((l, a), l.1.center)) (t : Temporal (g (l, a) l.1.center)) :
      CAt ⊤ (fun s ↦ poseVel (g s) b s.1.1) (l, a) :=
    FJ.Space.vel ⟨contDiffAt_fst.fst, h.pose, r.lower le_top, t⟩ contDiffAt_const
  exact (v (fun s ↦ s.1.gs s.2) (h.gspair a _) (h.gs_temp a)).sub
    ((v (fun s ↦ s.1.g) (h.gpair a _) h.g_temp).sub contDiffAt_snd.fst)

private theorem gbpair (y : X 3) : CAt ⊤ (fun p ↦ p.1.1.gb b p.1.2 p.2) ((l, a), y) := by
  have r := (h.offset_reg b a).chain (f := Prod.fst) (x := ((l, a), y)) contDiffAt_fst
  have w := (h.pose.smooth_back y).chain (x := ((l, a), y))
    (f := fun p ↦ (p.1.1.1, p.2)) (by est)
  unfold gb push
  apply CAt.pull (h.gspair a y)
  exact Mat.prepend_reg (.const 1) ((h.pose.smooth_dt _ _).chain (x := ((l, a), y))
    (f := fun p ↦ (p.1.1.1, p.1.1.offset b p.1.2, p.1.1.1.back p.2))
    ((contDiffAt_fst.fst.fst).prodMk (r.prodMk w))) (.const _)

theorem graft_reg (y : X 3) : CAt ⊤ (fun p ↦ p.1.1.graft b p.1.2 p.2) ((l, a), y) := by
  unfold graft
  apply (cutoff.contDiffAt.comp ((l, a), y) contDiffAt_snd).smul
  apply CAt.pack
  exact (h.gbpair b a y).sub (h.gpair a y)

theorem patch_reg (y : X 3) : CAt ⊤ (fun p ↦ p.1.1.patch b p.1.2 p.2) ((l, a), y) := by
  have w := (h.pose.smooth_fwd y).chain (x := ((l, a), y))
    (f := fun p ↦ (p.1.1.1, p.2)) (by est)
  exact (h.graft_reg b a _).chain (x := ((l, a), y))
    (f := fun p ↦ (p.1, p.1.1.1.fwd p.2)) (contDiffAt_fst.prodMk w)

theorem bend_reg : CAt ⊤ (fun p ↦ p.1.bend b p.2) (l, a) := by
  have m : CAt ⊤ (fun p ↦ p.1.moved b p.2) (l, a) := by
    apply contDiffAt_fst.fst.prodMk
    apply CAt.pack
    have := center_reg h.pose
    exact (h.gbpair b a _).chain (x := (l, a)) (f := fun p ↦ (p, p.1.1.center)) (by est)
  exact ((h.moved_valid b a).alpha_reg.chain (x := (l, a)) m).sub
    (((Marker.Valid.alpha_reg h).chain (marker_reg l)).chain (x := (l, a))
      (f := Prod.fst) contDiffAt_fst)

private theorem gs_reg (y : X 3) : CAt ⊤ (l.gs a) y :=
  (h.gspair a y).right

private theorem gb_reg (y : X 3) : CAt ⊤ (l.gb b a) y :=
  (h.gbpair b a y).right

/-! ### Action of push on pose velocity -/

omit h in
private theorem skew (p : ℝ → Pose c) (hp : CAt 1 p 0) (hz : (p 0).Valid)
    (k : X 3 → Mat 4) (hk : CAt ⊤ k (p 0).center) (hs : ∀ y, (k y).Symm)
    (ht : Temporal (k (p 0).center)) :
    Source.read c (fun u ↦ -Ray.ham
      ((k ((p 0).fwd u.1)).pull (jac (chart p) (X.cons 0 u.1))) 0 (-X.cons 1 u.2)) -
      (target c b).1 =
    (p 0).action (poseVel k b (p 0) - deriv p 0) := by
  have r : CAt ⊤ (fun x ↦ k (X.tail x)) ((p 0).event 0) := CAt.chain hk (by est)
  have e : TemporalAt ((c.N : ℕ∞)+1) (fun x ↦ k (X.tail x)) ((p 0).event 0) := by
    refine ⟨r.lower le_top, ?_⟩
    filter_upwards [r.continuousAt.eventually ht.eventually] with x hx
    exact hx (hs _)
  exact pose_skew hp hz e b

/-- Designed effect on velocity. The push is equivalent (in chart pullback)
to adding `offset` to the motion of the pose; compare the two velocities via
source action (`pose_skew`, above) with exactly that difference in motion. -/
theorem pose_gb : poseVel (l.gb b a) b l.1 = poseVel l.g b l.1 - a.1 := by
  let q : ℝ → Pose c := fun _ ↦ l.1
  let p : ℝ → Pose c := fun t ↦ l.1 + t • l.offset b a
  have p₀ : p 0 = l.1 := by simp [p]
  have hp : CAt 1 p 0 := by unfold p; est
  have hv : (p 0).Valid := p₀.symm ▸ h.pose
  have pd₀ : deriv p 0 = l.offset b a := (hasDerivAt_affine ..).deriv
  have q₀ : q 0 = l.1 := rfl
  have qd : deriv q 0 = 0 := deriv_const _ _
  have jac_eq (y : X 3) :
      (push l.1 (l.offset b a) (l.1.fwd y)).mm (jac (chart q) (X.cons 0 y)) =
        jac (chart p) (X.cons 0 y) := by
    apply Mat.ext_mv
    intro w
    rw [Mat.mm_mv, chart_mv (z := q) (.const _) h.pose w,
      chart_mv (x := X.cons 0 y) hp hv w]
    simp only [push, h.pose.back_fwd, X.cons_zero, X.tail_cons,
      p₀, q₀, pd₀, qd, Mat.prepend_mv, Pose.dt, map_zero, smul_zero,
      zero_add, Mat.one_mv, one_mul]
    rw [add_comm]
  have new := skew b q (.const _) h.pose (l.gb b a)
    (h.gb_reg b a _) (l.gb_symm b a) (h.gb_temp b a)
  have old := skew b p hp hv (l.gs a) (h.gs_reg a _) (l.gs_symm a)
    (by rw [p₀]; exact h.gs_temp a)
  simp only [p₀, pd₀] at old
  simp only [q₀, qd, sub_zero] at new
  have pulls (y : X 3) :
      (l.gb b a (l.1.fwd y)).pull (jac (chart q) (X.cons 0 y)) =
        (l.gs a (l.1.fwd y)).pull (jac (chart p) (X.cons 0 y)) := by
    rw [gb, ← Mat.pull_mm, jac_eq]
  have v : poseVel (l.gs a) b l.1 - l.offset b a = poseVel l.g b l.1 - a.1 :=
    sub_sub_cancel _ _
  apply h.pose.iso.injective
  simp only [h.pose.iso_apply, ← v, ← old, ← new, pulls]

end Valid
end Lens
end Wheel

/-! ## Exact effects of tilt on a configuration -/

namespace Cfg
open Wheel

variable {x : Cfg c} {b : Rates} {a : ℝ → Frame c} {t : ℝ}

theorem zero_pose_tilt : (x.tilt b a).pose = 0 := rfl

theorem pose_add_tilt : Cfg.pose (x + x.tilt b a) = x.pose :=
  add_zero x.pose

theorem lab_add_tilt (ht : (x.pose t).Valid) (y : X 3) :
    Cfg.lab (x + x.tilt b a) (X.cons t y) =
      x.lab (X.cons t y) + (x.lens t).graft b (a t) y := by
  unfold lab back
  rw [pose_add_tilt]
  change _ + (x.tilt b a).rem _ = _
  simp [tilt, rem, delta, Lens.patch, Source.unchart, lens, ht.fwd_back]

namespace Live
variable (h : x.Live b t)
include h

local notation "Y" => (x + x.tilt b a)

private theorem match_g :
    JEq (x.pose t).center c.arity
      (fun y ↦ tensor x.lab (X.cons t y)) (x.lens t).g :=
  (FJ.Twin.eval h.metric ((x.pose t).event 0)).spatial.post
    (p := unpack) unpackCLM.contDiff.contDiffAt

private theorem match_gb :
    JEq (x.pose t).center c.arity (fun y ↦ tensor (Cfg.lab Y) (X.cons t y))
      ((x.lens t).gb b (a t)) := by
  let l := x.lens t
  have e : (fun y ↦ tensor x.lab (X.cons t y)) - (l.g - l.gb b (a t)) =ᶠ[𝓝 (x.pose t).center]
      fun y ↦ tensor (Cfg.lab Y) (X.cons t y) := by
    filter_upwards [cutoff_one h.valid] with y hy
    simp only [Pi.sub_apply, tensor, lab_add_tilt h.valid, Lens.graft, hy, one_smul]
    change _ = _ + unpack (pack (l.gb b (a t) y - l.g y))
    rw [unpack_pack_eq ((l.gb_symm _ _ _).sub (l.g_symm _))]
    rw [sub_eq_add_neg, neg_sub]; rfl
  have j := h.match_g.sub (JEq.refl (f := l.g - l.gb b (a t))
    (h.match_g.right.sub ((h.lens_valid.gb_reg b _ _).lower le_top)))
  rw [sub_sub_cancel] at j
  exact (JEq.of_eq j.left e).symm.trans j

theorem marker_tilt : Cfg.marker Y t = (x.lens t).moved b (a t) := by
  rw [marker_eq, pose_add_tilt]
  refine Prod.ext rfl ?_
  exact (pack_unpack _).symm.trans (congrArg pack (h.match_gb (a := a)).value)

theorem phase_tilt : Cfg.phase Y t = x.phase t := by
  rw [phase, phase, h.marker_tilt]
  change x.angle t + ((Lens.moved _ b _).alpha - (x.marker t).alpha) - _ = _
  ring

theorem tilt_live (hl : CAt c.arity x.lens t) (ha : CAt c.arity a t) : Cfg.Live Y b t := by
  have m : (Cfg.marker Y t).Valid := by
    rw [h.marker_tilt]
    exact h.lens_valid.moved_valid b _
  refine ⟨h.good, m.1, ?_, ?_, m.2⟩
  · change CAt _ (fun s ↦ x.frame s + (0, (x.lens s).bend b (a s))) _
    apply h.frame.add
    exact contDiffAt_const.prodMk (((h.lens_valid.bend_reg b (a t)).lower le_top).chain
      (x := t) (f := fun s ↦ (x.lens s, a s)) (hl.prodMk ha))
  rw [pose_add_tilt]
  let P := (x.pose t).event t
  have u : CAt c.arity (fun y ↦ (x.lens (y 0), a (y 0))) P :=
    CAt.chain (x := P) (f := fun y ↦ y 0) (hl.prodMk ha) (by est)
  have g := ((h.lens_valid.graft_reg b (a t) (X.tail P)).lower le_top).chain
    (x := P) (f := fun y ↦ ((x.lens (y 0), a (y 0)), X.tail y)) (u.prodMk (by fun_prop))
  apply (h.metric.add g).congr_of_eventuallyEq
  have c : ContinuousAt (fun y ↦ y 0) P := (continuous_apply _).continuousAt
  filter_upwards [c.eventually h.nearby] with y hy
  simpa only [Pi.add_apply, X.cons_tail] using lab_add_tilt (b := b) (a := a) hy.valid (X.tail y)

private theorem pose_defect :
    (x.defect b t).1 = deriv x.pose t -
      poseVel (fun y ↦ tensor x.lab (X.cons t y)) b (x.pose t) := by
  have d : HasDerivAt x.pose (deriv x.frame t).1 t := h.frame_D.fst_val
  rw [d.deriv]; rfl

private theorem pose_congr {f g : X 3 → Mat 4} (j : JEq (x.pose t).center c.arity f g)
    (ht : Temporal (g (x.pose t).center)) :
    poseVel f b (x.pose t) = poseVel g b (x.pose t) := by
  have := h.room
  exact (FJ.jeq_vel h.valid (j.symm.lower (by enat_omega)) ht b).symm

theorem defect_tilt (hy : Cfg.Live Y b t) : (Cfg.defect Y b t).1 = (x.defect b t).1 + (a t).1 := by
  rw [hy.pose_defect, h.pose_defect, pose_add_tilt,
    h.pose_congr h.match_gb (h.lens_valid.gb_temp b _),
    h.pose_congr h.match_g h.lens_valid.g_temp]
  rw [show x.pose t = (x.lens t).1 from rfl, h.lens_valid.pose_gb]
  abel

/-- When pose is exact and maintained, realize a prescribed spin
defect change via scalar damped ODE in the shear instruction. -/
theorem defect_shear (hy : Cfg.Live Y b t) (hp : (x.defect b t).1 = 0)
    (ha : (a t).1 = 0) (d : ℝ)
    (hs : HasDerivAt (fun t ↦ (a t).2)
      (-gap b * (a t).2 + (x.marker t).scale * d) t) :
    Cfg.defect Y b t = x.defect b t + (0, d) := by
  have yp : (Cfg.defect Y b t).1 = 0 := by rw [h.defect_tilt hy, hp, ha, add_zero]
  apply Prod.ext
  · rw [Prod.fst_add, hp, yp]; simp
  have phase : Cfg.phase Y =ᶠ[𝓝 t] x.phase := h.nearby.mono fun _ k ↦ k.phase_tilt
  have r s (k : x.Live b s) : (Cfg.marker Y s).r = (x.marker s).r + (a s).2 := by
    rw [k.marker_tilt]; exact k.lens_valid.r_moved b _
  have dr := ((h.r_diff.hasDerivAt.add hs).congr_of_eventuallyEq
    (f₁ := fun s ↦ (Cfg.marker Y s).r) (h.nearby.mono r)).deriv
  have scale : (Cfg.marker Y t).scale = (x.marker t).scale := by
    rw [h.marker_tilt]; exact h.lens_valid.scale_moved b _
  have ry := hy.rotary yp
  rw [dr, phase.deriv_eq, r t h, scale] at ry
  change _ = (x.defect b t).2 + d
  apply mul_left_cancel₀ h.marker_valid.scale_pos.ne'
  linear_combination ry - h.rotary hp

end Live
end Cfg

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge
