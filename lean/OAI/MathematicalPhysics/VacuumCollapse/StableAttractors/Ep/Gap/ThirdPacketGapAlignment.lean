module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Gap.ThirdPacketGuides
import Mathlib.Analysis.Calculus.Deriv.Prod -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcTapeDom -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTaylorMore -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CAt -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Epoch.EpochBundle -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Chart -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Motion -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.PoseAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Read -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SixthChannelsTuned -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthScreen -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthSpinBridge -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPull -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketBurstListenAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketFilmAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.Glass.GlassAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketMemoryAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneAxisAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneLowAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutHostAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutTapesAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinTransportAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.FrameSpin

-- internal

/-!
# Frame comparison on the ratio section

Pose spin dictionary and finite-jet comparisons used to project
the transport ODE onto the low memory. We supply the GeometryStep
in the decomposition of the low frame projection (`Guides`).

1. Exact phase and spin dictionary. In centered print coordinates,
   restrict to the ratio section. The resulting pair is the same as
   in `Source.Frame` built directly with Eulerian metric, axes and
   moving chart. For spin (`Screen.spin`), test on a curve tangent
   to a ray; push forward to Eulerian coordinates including momentum
   and axes; apply the pull, rotation and spin bridge identities.
2. First-jet formula and ordinary symbol bounds on the pair.
   In particular replacing base low metric by host on the axis changes
   the pair through several derivatives by a term of bound -200,
   and host gives the exact alignment and gear. (We do not replace
   on a whole tube at that high precision.)
3. The low readout of the finite difference equals memory torque up
   to a term of bound -1. Indeed the readout factors through the smooth
   frame-error function of the metric tape at the axle. Taylor expansion
   around the host, not base, yields the winder directly in the first
   derivative. We compare two tape increments: memories use the backward
   wedge-safe reading of metric variation; the finite difference uses the
   ordinary low pass.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Gap

set_option autoImplicit false

-- begin internal

noncomputable section

open StableAttractors.Extensions
open scoped Epoch

open ER Fifth Packet PS _root_.Filter Topology _root_.Function
open scoped Accelerate Matrix.Norms.Elementwise

namespace Screen

open Ray

variable {g : TenF} {φ : X 4 → X 4} {G : Glass} {θ : ℝ → ℝ} {t : ℝ} {z : Phase 3}

structure Model (G : Glass) (φ : X 4 → X 4) (g : TenF) (θ : ℝ → ℝ) : Prop where
  metric : G.g = pullTen φ g
  jac : G.j = StableAttractors.jac φ
  angle (x : X 4) : G.θ x = θ (x 0)

abbrev atPhase (t : ℝ) (z : Phase 3) : Z4 := (event t z, z.2)

local notation "x₀" => (event t z)
local notation "p₀" => (atPhase t z)
local notation "J₀" => (jac φ (event t z))
local notation "Z₀" => (cot φ t z)

lemma metric (h : Model G φ g θ) :
    tensor G.g = pullMetric φ (tensor g) := by
  rw [h.metric]; funext y
  exact tensor_pullTen ..

lemma cov (h : Model G φ g θ) (hp : ChartAt 2 φ x₀)
    (hg : Temporal (tensor g (φ x₀))) :
    (J₀).inv.tp.mv (G.cov p₀) = Ray.momentum (tensor g) 0 t Z₀ := by
  change (J₀).inv.tp.mv (Ray.momentum (tensor G.g) ((0 : X 4 → ℝ) ∘ φ) t z) = _
  rw [metric h, hp.momentum_pull hg 0, ← Mat.mm_mv, ← Mat.tp_mm, Mat.mm_inv hp.det,
    Mat.tp_one, Mat.one_mv]

lemma eu (h : Model G φ g θ) (hp : ChartAt 2 φ x₀)
    (hg : Temporal (tensor g (φ x₀))) :
    G.eu p₀ = (Z₀).2 := by
  rw [Glass.eu, h.jac, cov h hp hg]
  exact X.tail_cons ..

lemma axes (h : Model G φ g θ) (hp : ChartAt 2 φ x₀)
    (hg : Temporal (tensor g (φ x₀))) (i : Fin 2) :
    rotScreen (Cyl.screenPair (tensor g (event t Z₀)) (Z₀).2) (θ t) i =
       (J₀).mv (G.axes p₀ i) := by
  rw [Glass.axes, h.jac, eu h hp hg, h.angle, metric h, hp.event_cot, ← Mat.mm_mv, Mat.mm_inv hp.det,
    Mat.one_mv, pullMetric, ← Mat.pull_mm, Mat.mm_inv hp.det, Mat.pull_one]
  rfl

open Set

lemma omega_packed (g : TenF) (x ξ : X 4) (e de : Basis2 ℝ) :
    FrameSpin.omega (tensor g) x ξ e de =
      Raw.spin (g x) (invTen (g x)) (grad4 g x) ξ e de := by
  rw [FrameSpin.omega, show pack ∘ tensor g = g from funext fun x => pack_unpack (g x)]
  simp only [tensor, pack_unpack]

lemma spin (h : Model G φ g θ) (hp : ChartAt 2 φ x₀)
    (hg : TemporalAt 2 (tensor g) (φ x₀)) (hr : G.Reg p₀)
    {d : ℝ} (hd : HasDerivAt θ d t) :
    G.spin p₀ = Cyl.spin (tensor g) t Z₀ - d := by
  -- Represent phase-space derivatives by an arbitrary curve with ray derivative.
  obtain ⟨y, rfl, hy⟩ :
      ∃ y : ℝ → Phase 3, z = y t ∧ HasDerivAt y (rhs (tensor G.g) 0 t z) t :=
    let v := rhs (tensor G.g) 0 t z
    ⟨_, (sub_add_cancel z (t • v)).symm, hasDerivAt_affine (z - t • v) v t⟩
  let x s := event s (y s)
  let p s := atPhase s (y s)
  have hp' : HasDerivAt p (G.path (p t)) t := by
    simp only [p, Glass.path, event, X.cons_zero, X.tail_cons]
    exact ((hasDerivAt_id' t).xcons hy.fst_val).prodMk hy.snd_val
  have hx : HasDerivAt x (G.path (p t)).1 t := hp'.fst_val

  -- The pushed-forward curve Y follows the Eulerian ray equations to first order.
  let Y s := cot φ s (y s)
  have hn : (Y t).2 0 ≠ 0 := by
    simpa only [eu h hp hg.temporal] using hr.euler.ne
  have hh := hp.of_le (show 1 ≤ (2 : ℕ∞) by decide)
  have hal : AlongAt (tensor g) 0 id Y 1 univ t := by
    refine ⟨good_null.mpr ⟨?_, fun he => hn (congrFun he 0)⟩, hasDerivWithinAt_id .., ?_⟩
    · simpa only [Y, id_eq, hp.event_cot] using hg
    · rw [one_smul, id_eq, ← hh.rhs_null (hg.of_le (by decide)) hr.freq_ne, ← metric h]
      exact (hh.cot_reg.diff1.hasFDerivAt.comp_hasDerivAt _
        ((hasDerivAt_id' t).prodMk hy)).hasDerivWithinAt

  -- Push both axes. Along this curve the pushed axes are exactly
  -- the rotated Eulerian axes.
  have hv : ContinuousAt (φ ∘ x) t := hp.reg.continuousAt.comp (f := x) hx.continuousAt
  have hu := hx.continuousAt.eventually (hp.eventually (by decide))
  let f s := rotScreen (Cyl.screenPair (tensor g (event s (Y s))) (Y s).2) (θ s)
  have hm : f =ᶠ[𝓝 t] fun s => FrameSpin.push (jac φ (x s)) (G.axes (p s)) := by
    filter_upwards [hu, hv.eventually hg.eventually_temporal]
      using fun _ hp hg => funext (axes h hp hg)

  -- Spin per unit time is covariant; use velocity covectors in each chart.
  let ξ := (G.speed (p t))⁻¹ • G.cov (p t)
  let η := (1 * tick (tensor g) 0 t (Y t)) • Ray.momentum (tensor g) 0 t (Y t)
  have hξ : HasDerivAt x ((pullMetric φ (tensor g) (x t)).inv.mv ξ) t := by
    rw [hr.path_fst, ← Glass.vel_eq] at hx
    rw [← metric h, Mat.mv_smul]
    exact hx
  have hη : HasDerivAt (φ ∘ x) ((tensor g (φ (x t))).inv.mv η) t := by
    rw [Mat.mv_smul, ← hp.event_cot]
    exact (hasDerivWithinAt_univ.mp hal.base).congr_of_eventuallyEq
      (hu.mono fun _ hp => hp.event_cot.symm)
  obtain ⟨df, hf, hcov⟩ := FrameSpin.omega_push (x := x) (ξ := ξ) (η := η) (I := univ)
    (hg.of_le (by decide)).metricAt (hp.reg.lower (by decide)) hp.det
    hξ.hasDerivWithinAt
    (by rw [jac_mv]; exact hη.unique ((hp.reg.diff (by decide)).hasFDerivAt.comp_hasDerivAt t hξ))
    (Glass.axes_ofPoint.hasDeriv hr hp').hasDerivWithinAt
  rw [← metric h, omega_packed] at hcov

  -- Rotating subtracts d from Eulerian spin.
  obtain ⟨de, he, heq⟩ := hal.spin hn
  have hf' := (hasDerivWithinAt_univ.mp hf).congr_of_eventuallyEq hm
  have H := hal.er.spin_rot he hd.hasDerivWithinAt hf'.hasDerivWithinAt
    (hal.screen hn) (mem_univ _) uniqueDiffWithinAt_univ
  rw [one_mul (Cyl.spin ..)] at heq
  rw [← heq] at H
  refine hr.spin_eq.trans (hcov.trans ?_)
  beta_reduce
  rw [← hm.eq_of_nhds, ← hp.event_cot]
  exact H

lemma reg (h : Model G φ g θ) (hp : ChartAt 2 φ x₀)
    (hg : TemporalAt 2 (tensor g) (φ x₀)) (hd : CAt 1 θ t)
    (hn : z.2 0 < 0) (he : (Z₀).2 0 < 0) :
    G.Reg p₀ := by
  have hm : TemporalAt 2 (tensor G.g) x₀ := (metric h).symm ▸ hp.temporalAt hg
  refine ⟨⟨hm.temporal, h.jac.symm ▸ hp.det, h.jac.symm ▸ hp.jac_time,
    neg_pos.mpr hn, by rwa [eu h hp hg.temporal]⟩, ?_, ?_⟩
  · unfold Glass.optic
    rw [h.jac, funext h.angle]
    exact ((cAt_tensor_iff.mp hm.smooth).lower (by decide)).prodMk
      ((jac_reg hp.reg).lower (by decide) |>.prodMk
        ((show CAt 1 θ (x₀ 0) by simpa [event] using hd).comp x₀ (contDiffAt_apply _ _ _ _)))
  · rw [h.jac]
    exact (hp.eventually (by decide)).mono fun y hy => hy.jac_time

lemma move_spin {v : X 4} {p : Z4} (h : G.Reg (p.1 + v, p.2)) :
    (G.move v).spin p = G.spin (p.1 + v, p.2) := by
  have hr : (G.move v).Reg p := {
    metric := h.metric
    det := h.det
    time := h.time
    cone := h.cone
    euler := h.euler
    reg := h.reg.comp (f := fun x => x + v) _ (contDiffAt_id.add contDiffAt_const)
    row := (continuousAt_id.add continuousAt_const).eventually h.row
  }
  rw [Glass.spin_ofJet.eq hr, Glass.spin_ofJet.eq h]
  have hg : grad4 (G.move v).optic p.1 = grad4 G.optic (p.1 + v) :=
    funext fun _ => DFunLike.congr_fun (fderiv_comp_add_right (f := G.optic) v) _
  rw [Glass.jet, hg]
  rfl

end Screen

open Source Screen

epoch_bundle Desk where
  uncut := uncutBook
  part := tapeBook
  gearsKit := gears
  tube := axisTube
  low := lowBook
  film := filmKit
  fir := tunedFIR

open scoped EstAuto

set_option synthInstance.maxSize 512

variable [Epoch]

def stageEvent [Cur] (t : ℝ) (u : Stage) : X 4 := Ep.chart (X.cons t u.1)

def framePair [Cur] (t : ℝ) (g : TenF) (u : Stage) : ℝ × ℝ :=
  ((uframe t).h (deriv uframe t) (tensor g) t u,
    (uframe t).spin (deriv uframe t) (tensor g) t u)

def printPair (t : ℝ) (G : Glass) (u : Stage) : ℝ × ℝ :=
  let p := FVec.testAt (X.cons t 0) u
  (-G.ham p, G.spin p)

def strip (u : Stage) : Prop := |(u.1 - Cyl.focus) 0| < 0.03

theorem dictionary [Cur] {s t : ℝ} {i : ℤ} (ht : t = s + earlyTime i)
    (hz : (uframe t).Valid) (hd : CAt 3 uframe t) {u : Stage} (hu : strip u) {l : LF}
    (hg : TemporalAt 2 (tensor (Ep.metric l)) (stageEvent t u)) :
    printPair s (printGlass false i l) u = framePair t (Ep.metric l) u := by
  let z := Source.lift u
  let G := glass l
  let p := FVec.testAt (X.cons s 0) u
  let x := Ray.event t z
  let pose r := (uframe r).1
  let θ r := (uframe r).2
  have h : Model G Ep.chart (Ep.metric l) θ := ⟨rfl, rfl, fun _ => rfl⟩
  have hx : p.1 + vertexAt false i = x := by
    change X.cons s 0 + X.cons 0 _ + X.cons (earlyTime i) _ = X.cons t u.1
    simp [← X.cons_add, ht]
  have hp : Ray.ChartAt 2 Ep.chart x := by
    have hx0 : x 0 = t := X.cons_zero ..
    have hv : (pose (x 0)).Valid := hx0.symm ▸ hz
    have hc : CAt 3 pose (x 0) := hx0.symm ▸ hd.fst
    exact ⟨chart_reg hc hv, Eventually.of_forall (chart_time pose),
      (chart_det (hc.lower (by decide)) hv).ne'⟩
  have he : Ray.cot Ep.chart t z = (pose t).cot z := by
    have hs : Ray.slice Ep.chart t = (pose t).fwd :=
      funext fun y => by simp [Ray.slice, show Ep.chart = Source.chart pose from rfl,
        Source.chart]
    rw [Ray.cot, hs]; rfl
  have hn : z.2 0 < 0 := by simp [z, Source.lift]
  have hd' := (hd.diff (by decide)).hasDerivAt
  have hlow : CAt 1 uframe t := hd.lower (by decide)
  have hr := reg h hp hg hlow.snd hn
    (he.symm ▸ (Pose.Valid.cot_neg hz z hu).mpr hn)
  refine Prod.ext ?_ ?_
  · change -G.ham (p.1 + vertexAt false i, z.2) = _
    rw [hx, Glass.ham, Screen.metric h]
    have hm := pose_h_eq hlow.fst hz u hg.temporal
    rw [show deriv pose t = (deriv uframe t).1 from hd'.fst_val.deriv] at hm
    exact hm.symm
  · rw [printPair, printGlass, move_spin (by rw [hx]; exact hr), hx]
    exact (spin h hp hg hr hd'.snd_val).trans
      (by rw [he]; rfl)

namespace Spool
open scoped Dominance Est Price

/-! ## First-jet formula for both components -/

abbrev Data := Frame cfg × Frame cfg × Stage × Mat 4 × Four (Mat 4)

def castPair (d : Data) : ℝ × ℝ :=
  let z := d.1.1
  let w := d.2.1
  let u := d.2.2.1
  let m := d.2.2.2.1
  let ξ := (z.cot (Source.lift u)).2
  (-Ray.ham m 0 ξ - fiber (z.field w.1) u, Cyl.spinCoeff m ξ d.2.2.2.2 - w.2)

lemma cot_h {z : Pose cfg} {u : Stage} (hz : z.Valid) (hu : strip u) :
    (z.cot (Source.lift u)).2 0 ≠ 0 ∧ (z.cot (Source.lift u)).2 ≠ 0 := by
  have h := ((hz.cot_neg (Source.lift u) hu).mpr (by simp [Source.lift])).ne
  exact ⟨h, fun e => h (congrFun e 0)⟩

lemma cast_reg {d : Data} (hz : d.1.Valid) (hu : strip d.2.2.1) (hm : Temporal d.2.2.2.1) :
    CAt ⊤ castPair d := by
  let ξ (d : Data) := (d.1.1.cot (Source.lift d.2.2.1)).2
  have hi := cot_h hz hu
  have hξ : CAt ⊤ ξ d :=
    ((show CAt ⊤ (fun d => (d.1.1, Source.lift d.2.2.1)) d by unfold Source.lift; est)
      |>.thenPost (hz.smooth_cot _)).snd
  have hs := Cyl.spinCoeff_cAt hm hi.1
  have hh := Ray.ham_reg hm ((Ray.radicand_zero_pos hm).mpr hi.2)
  have hf : CAt ⊤ (fun d => d.1.1.field d.2.1.1 d.2.2.1.1) d :=
    CAt.thenPost (x := d) (f := fun d => (d.1.1, d.2.1.1, d.2.2.1.1)) (by est) (hz.smooth_field _ _)
  have ph := CAt.thenPost (x := d) (f := fun d => (d.2.2.2.1, 0, ξ d)) (by est) hh
  have sp := CAt.thenPost (x := d) (f := fun d => (d.2.2.2.1, ξ d)) (by est) hs
  unfold castPair fiber
  refine (ph.neg.sub ?_).prodMk ((sp.clm_apply ?_).sub ?_) <;> change CAt ⊤ _ d <;> est

def input [Cur] (t : ℝ) (g : TenF) (u : Stage) : Data :=
  (uframe t, deriv uframe t, u, tensor g (stageEvent t u), fun i => pd i (tensor g) (stageEvent t u))

lemma cast_input [Cur] {t : ℝ} {u : Stage} {g : TenF}
    (hz : (uframe t).Valid) (hu : strip u)
    (hg : TemporalAt 1 (tensor g) (stageEvent t u)) :
    framePair t g u = castPair (input t g u) := by
  have he : Ray.event t ((uframe t).1.cot (Source.lift u)) = stageEvent t u := by
    simp [Ray.event, Pose.cot, Source.lift, stageEvent, Ep.chart, chartOn, Source.chart]
  rw [← he] at hg
  simp only [framePair, castPair, Frame.h, Pose.h, Frame.spin, input, ← he,
    Cyl.spin_eq_coeff (.temporal hg.temporal (cot_h hz hu).2) hg.smooth]
  rfl

/-! ## Ordinary geometry around the axis

Keeping a few more derivatives than necessary allows a single estimate
for both components. All times allowed. -/

abbrev d := cfg.N + 2
abbrev d1 := d + 1

lemma le_d1 : (d : ℕ∞) ≤ d1 := Nat.cast_le.mpr (Nat.le_succ _)

variable {t : ℋ ℝ} {u : ℋ Stage} {g g' : ℋ TenF}

def Zone (u : ℋ Stage) : Prop := K.Bd (-2*l) (u - pole)

lemma zone_pole : Zone pole := by
  unfold Zone; simp only [sub_self]; exact .zero

lemma Zone.cv [Ladder] (hu : Zone u) : Cv u pole :=
  cv_const.perturb_bd hu (by price only)

lemma Zone.strip [Ladder] (hu : Zone u) : Ev (strip u) :=
  hu.cv.ev (by
    have hc : Continuous (fun u : Stage => |(u.1 - Cyl.focus) 0|) :=
      ((continuous_apply _).comp (continuous_fst.sub continuous_const)).abs
    exact hc.continuousAt.eventually (gt_mem_nhds (by norm_num [pole])))

section
variable [Ladder]

lemma depth_kHost : d1 ≤ kHost := by
  change Epoch.num alpha_stage + 2 + 1 ≤ 30 * root / 100
  rw [Nat.le_div_iff_mul_le (by decide)]
  price only

lemma depth_root : d1 ≤ root / 7 := by
  change Epoch.num alpha_stage + 2 + 1 ≤ _
  rw [Nat.le_div_iff_mul_le (by decide)]
  price only

end
section
variable [Desk]

lemma uncut : UncutBook tuned := Desk.uncut _ (Ev.all tuned_norm)

lemma part : PartBook tuned := (Desk.part _ (Ev.all tuned_norm)).part

lemma pose : Ev ((uframe t).Valid) := uncut.raw.maps.valid.mono fun h => h t

lemma frame_limit (t : ℋ ℝ) :
    ∃ z, Cv (uframe t) z ∧ z.Valid := by
  obtain ⟨s, hs, hv, hm⟩ := part.frame_compact
  obtain ⟨z, hz, hc⟩ := exists_cv_mem hs (hm.mono fun h => h t)
  exact ⟨z, hc, hv z hz⟩

variable [Ladder]

lemma frame_reg (t : ℋ ℝ) : Ev (CAt 3 uframe t) :=
  (uncut.raw.maps.low t).uc 3
    (Nat.cast_le.mpr ((show 3 ≤ d1 by unfold d1 d; omega).trans depth_kHost))

lemma frame_deriv (t : ℋ ℝ) : ordinary.Dom (deriv uframe t) 1 := by
  have hb := (uncut.raw.maps.low t).bound [()]
    (Nat.cast_le.mpr ((show 1 ≤ d1 by unfold d1 d; omega).trans depth_kHost))
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, one_mul] at hb
  exact hb

lemma path (hu : Zone u) : ordinary.Drift d (stageEvent t) u (fun _ => 1) 1 := by
  let x : ℋ (X 4) := X.cons t u.1
  have hi : ordinary.Sym d (fun u => u) u (fun _ => 1) 1 := (CvJet.id hu.cv).sym
  have hs : ordinary.Drift d (fun u => X.cons t u.1) u (fun _ => 1) 1 :=
    ((Gauge.Drift.const t).prodMk hi.fst.drift).clm
      (X.consEquiv 3).toContinuousLinearEquiv.toContinuousLinearMap
  have hc := ((uncut.raw.maps.low_chart x).lower (Nat.cast_le.mpr
    (Nat.le_trans (Nat.le_succ d) depth_kHost))).drift
  have hr := (hc.comp (f := fun u : Stage => X.cons t u.1) hs.fits_one).add hs
  simp only [Function.comp_def, Pi.sub_apply, id_eq, sub_add_cancel] at hr
  exact hr

lemma path_cont (hu : Zone u) : Ev (ContinuousAt (stageEvent t) u) :=
  ((path hu).uc 0 (Nat.cast_le.mpr (Nat.zero_le _))).mono fun h => h.continuousAt

end

/-- To run the comparison for a metric we only ask ordinary boundedness
through enough derivatives, with limiting value in the temporal locus. -/
structure Regular (g : ℋ TenF) (x : ℋ (X 4)) : Prop where
  low : ordinary.Sym d1 g x (fun _ => 1) 1
  limit : ∃ m, Cv (tensor g x) m ∧ Temporal m

namespace Regular

variable {x : ℋ (X 4)}

lemma tensorLow (h : Regular g x) :
    ordinary.Sym d1 (tensor g) x (fun _ => 1) 1 :=
  h.low.clm unpackCLM

lemma temporal (h : Regular g x) : Ev (TemporalAt d1 (tensor g) x) := by
  obtain ⟨m, hc, hm⟩ := h.limit
  evt [hc.ev hm.eventually, h.tensorLow.uc _ le_rfl] with hg hr
  exact .of_symm hr (hg (tensor_symm g x)) (Eventually.of_forall (tensor_symm g))

end Regular

def readout [Cur] (g : TenF) (x : X 4) : Mat 4 × Four (Mat 4) :=
  (tensor g x, fun i => pd i (tensor g) x)

lemma readoutLow {P : Gauge} {s : ℋ ℝ} (h : P.Sym d1 g (stageEvent t u) (fun _ => 1) s)
    (hp : P.Fits d (stageEvent t) u (fun _ => 1) (fun _ => 1)) :
    P.Sym d (readout g ∘ stageEvent t) u (fun _ => 1) s := by
  refine Gauge.Sym.comp ?_ hp
  have hm := h.clm unpackCLM
  refine (hm.lower (Nat.cast_le.mpr (Nat.le_succ d))).prodMk (.pi fun i => ?_)
  simpa only [mul_one] using! hm.pd (l := d) i (by simp [d1])

namespace Regular

variable [Ladder] [Desk]

lemma inputLow (h : Regular g (stageEvent t u)) (hu : Zone u) :
    ordinary.Sym d (input t g) u (fun _ => 1) 1 := by
  obtain ⟨_, hc, _⟩ := frame_limit t
  exact (.prodMk (.const hc.dom) (.prodMk (.const (frame_deriv t)) (.prodMk
    (CvJet.id hu.cv).sym (readoutLow h.low (path hu).fits_one))))

lemma castLimit (h : Regular g (stageEvent t u)) (hu : Zone u) :
    ∃ a, Cv (input t g u) a ∧ CAt ⊤ castPair a := by
  obtain ⟨z, hz, hv⟩ := frame_limit t
  obtain ⟨w, hw⟩ := (frame_deriv t).exists_cv
  obtain ⟨p, hp⟩ := (readoutLow h.low (path hu).fits_one).snd.val.exists_cv
  obtain ⟨m, hm, ht⟩ := h.limit
  exact ⟨(z, w, pole, m, p), hz.prodMk_nhds (hw.prodMk_nhds
    (hu.cv.prodMk_nhds (hm.prodMk_nhds hp))),
    cast_reg hv (show strip pole by norm_num [strip, pole]) ht⟩

lemma window (h : Regular g (stageEvent t u)) (hu : Zone u) :
    Ev (∀ᶠ v in 𝓝 u, strip v ∧ TemporalAt 2 (tensor g) (stageEvent t v)) := by
  evt [h.temporal, hu.strip, path_cont (t := t) hu] with hg hs hc
  have hs' : ∀ᶠ v in 𝓝 u, strip v :=
    (((continuous_apply _).comp (continuous_fst.sub continuous_const)).abs.continuousAt
      (x := u)).eventually (gt_mem_nhds hs)
  exact hs'.and (hc.eventually ((hg.of_le (show 2 ≤ (d1 : ℕ∞) by
    exact_mod_cast show 2 ≤ d1 by unfold d1 d; omega)).eventually (by decide)))

lemma cast (h : Regular g (stageEvent t u)) (hu : Zone u) :
    Ev (framePair t g =ᶠ[𝓝 u] castPair ∘ input t g) := by
  evt [h.window hu, pose (t := t)] with hw hz
  exact hw.mono fun _ hv => cast_input hz hv.1 (hv.2.of_le (by decide))

local instance : Axes Data (Fin (Module.finrank ℝ Data)) :=
  Axes.ofBasis (Module.finBasis ℝ Data)

lemma lowPair (h : Regular g (stageEvent t u)) (hu : Zone u) :
    ordinary.Sym d (framePair t g) u (fun _ => 1) 1 := by
  obtain ⟨a, hc, hr⟩ := h.castLimit hu
  have hr' := (CvJet.fixed hr hc).sym.lower (show (d : ℕ∞) ≤ ⊤ from le_top)
  exact (hr'.comp ((h.inputLow hu).drift.fits_one)).congr (h.cast hu)

lemma diff (h : Regular g (stageEvent t u)) (h' : Regular g' (stageEvent t u)) (hu : Zone u)
    (hd : K.g.Sym d1 (g' - g) (stageEvent t u) (fun _ => 1) (K.val ^ (-200 : ℝ))) :
    K.g.Sym d (framePair t g' - framePair t g) u (fun _ => 1) (K.val ^ (-200 : ℝ)) := by
  have hi : K.g.Sym d (fun v => input t g' v - input t g v) u (fun _ => 1) (K.val ^ (-200 : ℝ)) := by
    refine (Gauge.Sym.zero.prodMk (.prodMk .zero (.prodMk .zero
      (readoutLow hd (path hu).of_ordinary.fits_one)))).congr ?_
    evt [h.window hu, h'.window hu] with h1 h2
    filter_upwards [h1, h2] with v hv hv'
    simp only [input, Prod.mk_sub_mk, sub_self, comp_apply, readout, tensor_sub, Prod.mk.injEq,
      true_and]
    exact ⟨rfl, funext fun i =>
      (pd_sub _ (hv'.2.smooth.diff (by decide)) (hv.2.smooth.diff (by decide))).symm⟩
  obtain ⟨a, hc, hr⟩ := h.castLimit hu
  have hc' := hc.perturb_bd (.of_dom hi.val) (by norm_num)
  refine (Gauge.Sym.comp_sub_one (g := castPair) hi
    (h'.inputLow hu).drift.of_ordinary (h.inputLow hu).drift.of_ordinary
    (fun _ hy =>
      ((CvJet.fixed hr (cv_segment hc hc' hy)).sym.lower le_top).drift.of_ordinary)).congr ?_
  evt [h'.cast hu, h.cast hu] with h1 h2
  exact h1.sub h2

end Regular

variable [Desk] [Ladder]

lemma event_regular (t : ℋ ℝ) (hu : Zone u) :
    Regular g0 (stageEvent t u) := by
  constructor
  · refine (Desk.tube.regular_aligned _ ?_).low.lower (Nat.cast_le.mpr depth_root)
    simp only [X.tail_cons]
    have h : K.Bd (-2*l) (u.1-Cyl.focus) :=
      .of_dom ((show K.Bd _ _ from hu).dom.clm (ContinuousLinearMap.fst ℝ (X 3) (X 2)))
    dominance only [h]
  · obtain ⟨C, hC⟩ := Desk.low.size
    obtain ⟨m, hm, hc⟩ := exists_cv_mem (isCompact_temporal 3 C)
      (x := tensor g0 (stageEvent t u)) (by
        evt [Desk.low.temporal, hC] with hg hs; exact ⟨hg _, hs _⟩)
    exact ⟨m, hc, hm.1⟩

lemma host_regular (x : ℋ (X 4)) : Regular gHost x := by
  constructor
  · exact (uncut.raw.host.low x).lower (Nat.cast_le.mpr depth_kHost)
  · obtain ⟨C, hC⟩ := uncut.raw.host.regular
    obtain ⟨m, hm, hc⟩ := exists_cv_mem (isCompact_temporal 3 C)
      (x := tensor gHost x) (by
        evt [hC]
        exact ⟨(hC x).1.temporal, (hC x).2.trans' (by
          change temporalSize (tensor (gHostOn tuned) x) ≤ _
          unfold Ray.size
          price only)⟩)
    exact ⟨m, hc, hm.1⟩

omit [Desk] [Ladder] in
lemma event_pole [Cur] (t : ℝ) : stageEvent t pole = axle t := by
  simp [stageEvent, pole, axle, Ep.chart, chartOn, Source.chart, Pose.event, Pose.center]

lemma axle_close (t : ℋ ℝ) :
    K.g.Sym d1 (g0 - gHost) (axle t) (fun _ => 1) (K.val ^ (-200 : ℝ)) := by
  simp_rw [← event_pole]
  exact ((Desk.tube.host t).lower (Nat.cast_le.mpr depth_root)).mono (by dominance only)

lemma axle_regular (t : ℋ ℝ) : Regular g0 (axle t) := by
  simp_rw [← event_pole]; exact event_regular t zone_pole

variable {s : ℋ ℝ} {i : ℋ ℤ}

lemma Regular.print {l : ℋ LF}
    (h : Regular (Ep.metric l) (stageEvent (s + earlyTime i) u)) (hu : Zone u) :
    Ev (printPair s (printGlass false i l) =ᶠ[𝓝 u]
      framePair (s + earlyTime i) (Ep.metric l)) := by
  evt [h.window hu, pose (t := s + earlyTime i), frame_reg (s + earlyTime i)]
    with hw hz hd
  exact hw.mono fun _ hv => dictionary rfl hz hd hv.1 hv.2

lemma print_base (i : ℋ ℤ) (s : ℋ ℝ) (hu : Zone u) :
    Ev (printPair s baseG =ᶠ[𝓝 u] framePair (s + earlyTime i) g0) := by
  have h0 [Cur] : Ep.metric 0 = g0 := add_zero g0
  have h : Regular (Ep.metric 0) (stageEvent (s + earlyTime i) u) := by
    simp only [h0]
    exact event_regular _ hu
  evt [h.print hu, Desk.film.data] with hp hf
  rwa [hf.base, h0] at hp

lemma bounded (s : ℋ ℝ) (hu : Zone u) :
    ordinary.Sym 2 (phase baseG s) u 1 1 ∧ ordinary.Sym 1 (angle baseG s) u 1 1 := by
  have hp := ((event_regular _ hu).lowPair hu).congr (print_base 0 s hu)
  have hp2 := hp.lower (show 2 ≤ (d : ℕ∞) by exact_mod_cast Nat.le_add_left 2 cfg.N)
  exact ⟨hp2.fst, hp2.snd.lower (by decide)⟩

lemma host (s : ℋ ℝ) (i : ℋ ℤ) :
    ∃ H σ : ℋ (Stage → ℝ),
      K.g.Sym (cfg.N+2) (phase baseG s - H) pole 1 (K.val ^ (-200 : ℝ)) ∧
      K.g.Sym 1 (angle baseG s - σ) pole 1 (K.val ^ (-200 : ℝ)) ∧
      Ev (Aligned cfg rates H σ ∧ ad cfg H σ = gear (s + earlyTime i)) := by
  let t : ℋ ℝ := s + earlyTime i
  have hd : K.g.Sym d (printPair s baseG - framePair t gHost) pole 1 (K.val ^ (-200 : ℝ)) := by
    refine ((host_regular _).diff (event_regular t zone_pole) zone_pole ?_).congr
      ((print_base i s zone_pole).mono fun h => h.sub .rfl)
    simp_rw [event_pole]
    exact axle_close t
  simp only [d, Nat.cast_add, Nat.cast_ofNat] at hd
  refine ⟨(uframe t).h (deriv uframe t) (tensor gHost) t,
    (uframe t).spin (deriv uframe t) (tensor gHost) t,
    hd.fst, hd.snd.lower ((show (1 : ℕ∞) ≤ 2 by decide).trans le_add_self), ?_⟩
  evt [(host_regular (axle t)).temporal, pose (t := t), part.host_tracks.frame]
    with hg hz hv
  have hw : deriv uframe t = _ := (hv t).deriv
  rw [hw]
  exact ⟨Frame.aligned hz _ (hg.of_le (by simp [d1, d])), rfl⟩

/-! ## Differencing the geometry -/

section
omit [Desk] [Ladder] [Epoch]

lemma scale : K.Mag 40 jump := K.pow_mag _
lemma jump_ne [Cur] : jump ≠ 0 := (Real.rpow_pos_of_pos K.pos _).ne'

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma quadratic {ι : Type} [Axes E ι] [Fintype ι] {a : E}
    {x y : ℋ E} (hx : Cv x a) (hy : K.Bd (-39) (y - x)) {f : ℋ (E → F)}
    (hf : ∀ z : ℋ E, Cv z a → ordinary.Sym ⊤ f z (fun _ => 1) 1) :
    K.Bd (-78) (f y - f x - fderiv ℝ f x (y - x)) := by
  have hb : K.g.Box (fun _ => 1) (y - x) (K.val ^ (-39 : ℝ)) :=
    fun i => by simpa using hy.dom.clm (Axes.coord i)
  have h := Gauge.TopBound.taylor (n := 2) (x := x) (s := 1) (f := f) (fun s hs => by
    have hz := cv_segment hx (hx.perturb_bd hy (by norm_num)) (z := x + s • (y - x))
      (hs.mono fun ht => by
        simpa [AffineMap.lineMap_apply, add_comm] using lineMap_mem_segment ℝ x y ht)
    exact ((hf _ hz).lower le_top).of_ordinary.topBound) hb
  simpa [radPoly, Finset.sum_range_succ, sub_sub] using
    Scale.Bd.of_dom (K := K) (b := -78) (h.trans (by dominance only))

end

def site [Cur] (t : ℝ) (g : TenF) := tape d g (axle t)

def error [Cur] (t : ℝ) (b : Tape (Fin 4) (Ten ℝ) d) :=
  frameError b (uframe t) (deriv uframe t)

/-- Taylor estimate with respect to tape alone, keeping frame and derivative fixed
at the host values. The host tape, frame and derivative all limit to a regular
configuration, hence the frame-error map as a function of tape has ordinary bounds
at any tape with the same limit. The projected differential at host is the winder. -/
lemma secant
    (hd : K.Bd (-39) (site t g - site t gHost)) :
    K.Bd (-78)
      (projectL (error t (site t g) - error t (site t gHost)) -
        winder t (site t g - site t gHost)) := by
  obtain ⟨z, hz, hv⟩ := frame_limit t
  obtain ⟨w, hw⟩ := (frame_deriv t).exists_cv
  have hg := host_regular (axle t)
  have hsite : ordinary.Dom (site t gHost) 1 := (hg.low.lower le_d1).tape_dom
  obtain ⟨b, hb⟩ := hsite.exists_cv
  have hr := frameError_reg (b := b) w hv (by
    obtain ⟨m, hm, ht⟩ := hg.limit
    exact tendsto_nhds_unique hm (hb.post (f := fun b => unpack (b ⟨[], Nat.zero_le _⟩))
      (continuous_unpack.comp (continuous_apply _)).continuousAt) ▸ ht)
  let := Axes.ofBasis (Module.finBasis ℝ (Tape (Fin 4) (Ten ℝ) d))
  have ht := quadratic hb hd (f := error t) fun _ hc =>
    (((CvJet.id hc).prodMk (.const (hz.prodMk_nhds hw))).smooth hr).sym
  refine .of_dom ((ht.dom.clm projectL).congr (Ev.all ?_))
  intro
  rw [map_sub]
  rfl

/-! ## Tape size of the variation from the two low readings -/

omit [Desk] in
lemma lowWords {s r : ℝ} {A : ℋ ℝ} (ha : K.Bd s A) (hr : s + 0.5 ≤ r)
    (h : K.g.Sym ⊤ g (axle t) (fun _ => K.val ^ z) A) :
    ordinary.Sym d1 g (axle t) (fun _ => 1) (K.val ^ r) := by
  refine ⟨h.uc.lower le_top, fun w hw _ => ?_⟩
  have hd : w.length ≤ Epoch.num alpha_stage + 2 + 1 := by
    change w.length ≤ d1; exact_mod_cast hw
  have hb := h.bound w le_top
  simp only [List.map_const', List.prod_replicate, one_pow, mul_one] at *
  have hm : (w.length : ℝ) ≤ Epoch.num alpha_stage + 2 + 1 := by exact_mod_cast hd
  dominance only [hb, ha, mul_le_mul_of_nonneg_left hm (show 0 ≤ z by price only), hr]

variable {h : ℋ TenF} [IsEar]

omit [Desk] [Ladder] in
lemma readZone (t : ℋ ℝ) : Ev (axle t ∈ Ep.readZone) := by
  simp_rw [← event_pole]
  exact readZone_axis.mono fun h => h t

omit [Desk] in
lemma listen (hh : Clean h) (t : ℋ ℝ) :
    ordinary.Sym d1 (packetRead h) (axle t) (fun _ => 1) (K.val ^ (0.5 : ℝ)) :=
  lowWords (s := 0) (by dominance only) (by norm_num)
    (packetRead_work (readZone t) hh.band.low).1

omit [Desk] in
lemma two_reads (hh : Clean h) (t : ℋ ℝ) :
    ordinary.Sym d1 (packetRead h - low h) (axle t) (fun _ => 1) (K.val ^ (-8 : ℝ)) :=
  lowWords (s := -9) (K.pow_mag _).bd (by norm_num)
    (packetRead_low_compare (readZone t) hh.band.low)

def tilted [Cur] (h : TenF) : LF := jump⁻¹ • linLowLF h

def gPlus [Cur] (h : TenF) : TenF := Ep.metric (tilted h)

omit [Desk] in
lemma lowReg (hh : Clean h) (t : ℋ ℝ) :
    ordinary.Sym d1 (low h) (axle t) (fun _ => 1) (K.val ^ (0.5 : ℝ)) := by
  simpa only [Pi.sub_apply, sub_sub_cancel] using
    (listen hh t).sub ((two_reads hh t).mono (by dominance only))

omit [Desk] in
lemma tiltGap (hh : Clean h) (t : ℋ ℝ) :
    ordinary.Sym d1 (gPlus h - g0) (axle t) (fun _ => 1) (K.val ^ (-39 : ℝ)) := by
  have he [Cur] : gPlus h - g0 = jump⁻¹ • low h := add_sub_cancel_left _ _
  simp_rw [he]
  exact ((Gauge.Sym.const (Gauge.Dom.refl (a := jump⁻¹))).smul (lowReg hh t)).mono
    (by dominance only [scale])

lemma tiltRegular (hh : Clean h) (t : ℋ ℝ) :
    Regular (gPlus h) (axle t) := by
  have hg := axle_regular t
  obtain ⟨m, hc, hm⟩ := hg.limit
  refine ⟨?_, m, ?_, hm⟩
  · simpa only [Pi.sub_apply, sub_add_cancel] using
      ((tiltGap hh t).mono (by dominance only)).add hg.low
  · have hb := ((tiltGap hh t).clm unpackCLM).val
    change ordinary.Dom (tensor (gPlus h) (axle t) - tensor g0 (axle t)) _ at hb
    exact hc.perturb_bd (.of_dom hb.of_ordinary) (by norm_num)

lemma listen_cont (hh : Clean h) (t : ℋ ℝ) :
    Ev (ContinuousAt (torque (packetRead h)) t) := by
  obtain ⟨_, hg⟩ := Desk.gearsKit
  evt [(listen hh t).uc _ le_rfl, frame_reg t, pose (t := t), hg] with hc hr hz hg
  have hx : ContinuousAt axle t := by
    have hp := (hz.smooth_fwd Cyl.focus).continuousAt
    have hs := hp.comp (f := fun t => ((uframe t).1, Cyl.focus))
      (hr.continuousAt.fst.prodMk_nhds continuousAt_const)
    exact continuousAt_id.xcons hs
  exact hg.wind_reg.continuousAt.clm_apply
    ((hc.tape (l := 0) d (by simp [d1])).continuousAt.comp hx)

omit [IsEar] [Desk] [Ladder] in
lemma tapeDifference {P : Gauge} {s : ℋ ℝ}
    (h : P.Sym d1 (g - g') (axle t) (fun _ => 1) s) (hr : Ev (CAt d g' (axle t))) :
    P.Dom (site t g - site t g') s :=
  (h.lower le_d1).tape_difference hr

/-- Combine the two Taylor expansions.
Both metric tapes are within -39 of the host. Their difference is exactly
the tape of the low variation divided by jump. After applying winder we may
replace by packet readout, as the difference of these readings has size -8. -/
lemma secantTilt (hh : Clean h) (t : ℋ ℝ) :
    K.Bd (-1) (jump • projectL (error t (site t (gPlus h)) - error t (site t g0)) -
      torque (packetRead h) t) := by
  have ht : K.Bd (-39) (site t g0 - site t gHost) := .of_dom
    ((tapeDifference (axle_close t) ((host_regular _).low.uc d le_d1)).trans
      (by dominance only))
  have hv := (axle_regular t).low.uc d le_d1
  have hu : K.Bd (-39) (site t (gPlus h) - site t gHost) := by
    have he := Scale.Bd.of_dom (tapeDifference (tiltGap hh t).of_ordinary hv)
    simpa only [sub_add_sub_cancel] using he.add ht
  have hw := (lowReg hh t).uc d le_d1
  have hb : ordinary.Dom (winder t) 1 := by
    obtain ⟨C, hg⟩ := Desk.gearsKit
    exact (Gauge.Dom.const C).mono_left (hg.mono fun g => (g.wind_bound t).trans (le_abs_self _))
  have h₁ := ((scale.bd.smul ((secant hu).sub (secant ht))).mono
    (show 40 + -78 ≤ (-1:ℝ) by norm_num))
  have h₂ := hb.eval (tapeDifference (two_reads hh t) hw)
  apply (h₁.sub (.of_dom ((Gauge.Dom.of_ordinary h₂).trans (by dominance only)))).congr
  evt [hv, hw]
  have htape : site t (gPlus h) =
      site t g0 + jump⁻¹ • site t (low h) := by
    refine (tape_add hv (hw.const_smul jump⁻¹)).trans ?_
    exact congrArg _ (tape_clm (jump⁻¹ • ContinuousLinearMap.id ℝ (Ten ℝ)) hw)
  rw [sub_sub_sub_comm, ← map_sub, sub_sub_sub_cancel_right,
    ← map_sub, sub_sub_sub_cancel_right, htape, add_sub_cancel_left, map_smul,
    smul_sub, smul_inv_smul₀ jump_ne, map_sub (winder t),
    sub_sub_sub_cancel_right]
  rfl

omit [IsEar] in
lemma errorPrint {G : ℋ Glass} (h : Regular g (axle t))
    (he : Ev (printPair s G =ᶠ[𝓝 pole] framePair t g)) :
    Ev (CAt (cfg.N+1) (phase G s) pole ∧
      error t (site t g) = extract cfg (phase G s) (angle G s) - target cfg rates) := by
  have hr : ordinary.Sym d (printPair s G) pole (fun _ => 1) 1 :=
    (Regular.lowPair (by simpa only [event_pole] using h) zone_pole).congr he
  evt [he, pose (t := t), h.temporal, hr.fst.uc d le_rfl] with he hz hg hd
  refine ⟨hd.lower (by simp [d]), ?_⟩
  dsimp only [error, site, d, axle]
  rw [frameError_eq _ hz
    (cAt_tensor_iff.mp (hg.smooth.lower (by simp [d1, d]))) hg.temporal, Frame.error]
  congr 1
  exact Prod.ext (read_congr _ (he.mono fun _ h => congrArg Prod.fst h.symm))
    (congrArg (Prod.snd (α := ℝ)) he.self_of_nhds.symm)

lemma torqueGap (hh : Clean h) (s : ℋ ℝ) (i : ℋ ℤ) :
    K.Bd (-1) (project (extract cfg (jump • (phase (plusG h i) s - phase baseG s))
      (jump • (angle (plusG h i) s - angle baseG s))) - torque (packetRead h) (s + earlyTime i)) := by
  let t : ℋ ℝ := s + earlyTime i
  have hr := tiltRegular hh t
  have he : Ev (printPair s (plusG h i) =ᶠ[𝓝 pole] framePair t (gPlus h)) :=
    Regular.print (l := tilted h) (by simp only [event_pole]; exact hr) zone_pole
  refine (secantTilt hh t).congr ?_
  evt [errorPrint hr he, errorPrint (axle_regular t) (print_base i s zone_pole)] with ht hb
  rw [ht.2, hb.2, sub_sub_sub_cancel_right, ← map_smul]
  congr 1
  exact congrArg project (Prod.ext (((read_smul cfg (ht.1.sub hb.1) jump).trans
    (congrArg _ (read_sub cfg ht.1 hb.1))).symm) rfl)

/-! ## Scale potential term

The frozen scale covector changes linearly along low variations,
reading out the scale sequence in the time component. Since the
moving chart preserves time (up to a constant shift), the amplitude
gain in both glasses is just the negative of this component. -/

section
omit [IsEar] [Ladder]

lemma z_line (h : ℋ TenF) :
    Ev (∀ x r, Raw.z ((frozen (r • linLowLF h)).a x) =
      -(1 - r * scaleZ (scaleCoeff h) (x 0)) • dtCov) := by
  evt [Desk.fir.now] with hf
  intro x r
  let Z := scaleZ (scaleCoeff h) (x 0)
  have he : X.cons Z 0 = Z • (dtCov : X 4) :=
    funext (Fin.cases ((mul_one Z).symm) (fun _ => (mul_zero Z).symm))
  change Raw.z (frozenStar.a x) + r • (Raw.z (gaugeMap h x) + X.cons Z 0) = _
  rw [hf.z, hf.gaugeMap_z, he, zero_add, smul_smul, neg_sub, sub_smul, one_smul, add_comm]
  rfl

lemma gain_line (h : ℋ TenF) (i : ℋ ℤ) :
    Ev (∀ w, baseG.gain w = 1 ∧
      jump * ((plusG h i).gain w - 1) = -scaleZ (scaleCoeff h) (w.1 0 + earlyTime i)) := by
  evt [Desk.film.data, z_line h] with hf hz
  intro w
  let Z := scaleZ (scaleCoeff h) (w.1 0 + earlyTime i)
  have hm (r : ℝ) : (printGlass false i (r • linLowLF h)).gain w = 1 - r * Z := by
    let G := printGlass false i (r • linLowLF h)
    let φ := fromPrint false i
    let y := (G.path w).1
    rw [Glass.gain, hf.frozen]
    change -((jac φ w.1).tp.mv (Raw.z ((frozen _).a (φ w.1))) ⬝ᵥ y) = _
    have hw : (jac φ w.1).mv y 0 = 1 := by
      have he : jac φ w.1 0 = dtCov := by
        unfold φ; rw [← hf.jac (l := 0), hf.row]
      rw [Mat.mv, he]
      exact dtCov_dot _
    rw [dotProduct_comm, Mat.dot_tp_mv, hz]
    rw [smul_dotProduct, dtCov_dot, hw, smul_eq_mul, mul_one, neg_neg]
    rfl
  constructor
  · simpa only [baseG, zero_smul, hf.base false i, zero_mul, sub_zero] using hm 0
  · rw [plusG, hm, sub_right_comm, sub_self, zero_sub, mul_neg, mul_inv_cancel_left₀ jump_ne]
end

lemma step : GeometryStep := by
  intro h hh i
  exact {
    gain := gain_line h i
    bounded := fun _ => bounded _
    host := fun _ => host _ _
    torque := fun _ => torqueGap hh _ i
    cont := fun _ => listen_cont hh _
  }

end Spool

end

-- end internal

open scoped Tactic.Generic

public theorem geometryStep : Usually GeometryStep := /-impl-/ by
  generic e =>
    have : Desk := demand% Desk.usually
    have : Ladder := demand% ladder
    have : IsEar := demand% isEar
    intro h hh
    exact Spool.step hh

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Gap
