module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.Step.VelocityAux.PointwiseBoundsFromAnnularTests
public import OAI.Analysis.AsymptoticField.AnalyticDisc.RigBall
public import OAI.Analysis.AsymptoticField.Offset
public import OAI.Analysis.AsymptoticField.MatrixCD
public import OAI.Analysis.AsymptoticField.Point

/-! # Low-frequency field in a moving frame

Tame frame drift and SlowField estimate. The key fact is that the
low-frequency field around an observation position is smooth in
(observation, cutoff) jointly, through the cutoff scale. For high
derivatives we can use analyticity in the sharp field. To get the
gain of one cutoff length needed for estimates on the gradient, we
center the field; its oscillation on the ball is then controlled
using the estimate on its spatial derivative and the estimate on the annuli
between nearby cutoffs.

-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SpatialIntegral OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.Tip.Step.VelocityAux

open Analysis.AsymptoticField Set Filter
open scoped Matrix Matrix.Norms.Elementwise Topology FastCol

variable [Scale]

open Metric

/-! ## Centered jets -/

theorem jac_center {f : AsymptoticVector3 → AsymptoticVector3}
    {x : AsymptoticVector3} {r A : ℝ} (hr : 0 < r)
    (h : CJetOffset (box r) f x A) :
    JetBound (box r) (jacobianWithin univ f) x (A / r) := by
  have he : jacobianWithin univ (fun y => f y - f x) =
    jacobianWithin univ f := funext fun _ => jacobianWithin_sub_const ..
  rw [← he]
  exact h.offset.cjac hr (fun _ hv => mem_closedBall_zero_iff.mp hv)

theorem offset_mulVec {c : AsymptoticVector3 → Mat} {v : AsymptoticVector3 → AsymptoticVector3}
    {P : Set AsymptoticVector3} {x : AsymptoticVector3}
    {A B}
    (hc : CJetOffset P c x A)
    (hv : CJetOffset P v x B) :
    CJetOffset P (fun y => c y *ᵥ v y) x (max ((max A ‖c x‖) * B) (A * ‖v x‖)) := by
  have h := (hc.cjet_max.mulVec hv.offset).add (hc.offset.mulVec (JetBound.const (v x)))
  simpa only [CJetOffset, Matrix.mulVec_sub, Matrix.sub_mulVec, sub_add_sub_cancel] using h

variable [Params]

namespace World

/-! ## Low field and its dependence on position and cutoff -/

variable (M : World) {h : 𝓡} {x : AsymptoticVector3}

def field (p : 𝓡 × AsymptoticVector3) := M.B p.1 p.2

section Joint

omit [Params] in
theorem ball_data {p : 𝓡 × AsymptoticVector3} (hh : 0 < h) (hp : p ∈ Metric.ball (h, x) ‖h‖) :
    0 < p.1 ∧ ‖p.1‖ = ‖h‖ ∧ ‖x - p.2‖ ≤ ‖h‖ := by
  rw [mem_ball, Prod.dist_eq, dist_eq_norm, dist_eq_norm, max_lt_iff] at hp
  dsimp at hp
  refine ⟨?_, by trop [hp.1], by rw [norm_sub_rev]; exact hp.2.le⟩
  by_contra! hn
  apply hp.1.not_ge
  rw [norm_sub_rev]
  exact norm_mono hh.le (by linarith only [hn])

/-- On a joint ball: for annuli beyond cutoff, moving observation
points no more than their radius ensures analytic dependence.
Work directly on the kernel, without moving sources. -/
theorem rig_field (hh : 0 < h) (x) :
    RigOn M.field (Metric.ball (h, x) ‖h‖) := by
  intro p dp hp
  have db z hz := ball_data hh (hp z hz)
  have di i vs :
      Disc (fun z => cds univ vs (NearlyInternal.cLo (p z).1 (fun y => M.w y i)) (p z).2) := by
    have rg := M.source.reg.apply i
    have cp := M.source.compact.apply i
    apply NearlyInternal.disc_cds_cLo_via_shell (fun z hz => (db z hz).1)
      (fun _ _ => rg) (fun _ _ => cp)
    intro t ht
    have hr z hz := mul_pos (one_pos.trans_le ht) (db z hz).1
    apply Disc.spaceIntegral
    · intro y
      refine Disc.mul (NearlyInternal.disc_cds_cAnn vs ((Disc.const t).mul dp.fst) hr ?_
        (dp.snd.sub (Disc.const y)) ?_) (Disc.const _)
      · intro z hz
        rw [norm_mul, norm_mul, (db z hz).2.1, (db 0 (by simp)).2.1]
      · intro z hz
        rw [sub_sub_sub_cancel_right]
        apply le_max_of_le_left
        rw [show (p z).2 - (p 0).2 = (x - (p 0).2) - (x - (p z).2)
              from (sub_sub_sub_cancel_left ..).symm]
        have db₀ := db 0 (by simp)
        trop [db₀.2.1, db₀.2.2, (db z hz).2.2, norm_mono zero_le_one ht]
    · intro z hz
      exact Spaceable.smul_left ⟨rg.ni, cp⟩
        (((NearlyInternal.regular_cAnn (hr z hz)).cds uniqueDiffOn_univ vs).ni.after
          ((NearlyInternalOn.const _).sub NearlyInternalOn.id))
  exact Disc.pi fun i =>
    ((di _ _).sub (di _ _)).congr fun z hz =>
      (M.source.cBsLo_apply (db z hz).1 (p z).2 i).symm

variable [FarApart]

theorem field_osc (hh : 0 < h) (hf : M.Far x ‖h‖) (p) (hp : p ∈ Metric.ball (h, M.Φ x) ‖h‖) :
    ‖M.field p - M.field (h, M.Φ x)‖ ≤ de (-1.8) * ‖h‖ := by
  -- The required 'Far' property is robust throughout this ball.
  obtain ⟨k, Y⟩ := p
  obtain ⟨hk, he, hd⟩ := ball_data hh hp
  dsimp only at hk he hd
  -- First vary cutoff to k, then position to Y.
  have vary {a b : 𝓡} (ha : 0 < a) (hab : a ≤ b) (ea : ‖a‖ = ‖h‖) (eb : ‖b‖ = ‖h‖) :
      ‖M.B a (M.Φ x) - M.B b (M.Φ x)‖ ≤ de (-1.8) * ‖h‖ := by
    refine NearlyInternal.Annular.Paid.band M.push.reg M.source.compact ha hab ?_
    rw [ea, eb]
    rintro q lo hi
    rw [le_antisymm hi lo]
    exact fun g hg i => (M.far hf hg i).trans (by trop [hg.pos])
  have hvar : ‖M.B k (M.Φ x) - M.B h (M.Φ x)‖ ≤ de (-1.8) * ‖h‖ :=
    (le_total k h).elim (fun l => vary hk l he rfl) fun l => um_symm (vary hh l rfl he)
  refine um_trans (x := M.B k Y) ?_ hvar
  let v := Y - M.Φ x
  have hv : ‖v‖ ≤ ‖h‖ := um_symm hd
  rw [show Y = M.Φ x + v from (add_sub_cancel ..).symm]
  have reg : Regular (M.B k) :=
    (NearlyInternal.regular_vLo hk M.push.reg M.source.compact).ccurl uniqueDiffOn_univ
  apply reg.ni.segment_le reg.diff (fun _ _ => trivial)
  intro t ht
  obtain ⟨y, hy⟩ := M.chart.bijective.2 (M.Φ x + t • v)
  have fy : M.Far y ‖k‖ := by
    rw [he]
    refine fun hm => M.also_far hf hm ?_
    apply um_symm
    rw [hy, add_sub_cancel_left]
    trop [hv, col_unit_le ht]
  rw [← hy, ← jacobianWithin_mulVec]
  exact (norm_mulVec_le ..).trans (by trop [(M.far_low hk fy).2, hv])

theorem field_center (hh : 0 < h) (hf : M.Far x ‖h‖) :
    CJetOffset (box ‖h‖) M.field (h, M.Φ x)
      (de (-1.8) * ‖h‖) := by
  let z := (h, M.Φ x)
  have hr : RegularOn M.field (Metric.ball z ‖h‖) :=
    M.source.joint_cBsLo.mono fun _ hp => (ball_data hh hp).1
  refine cjet_of_rigOn_ball (norm_pos_iff.mpr hh.ne') ?_ (hr.ni.sub (NearlyInternalOn.const _)) ?_
  · exact fun p dp hp => (M.rig_field hh (M.Φ x) dp hp).sub (Disc.const _)
  · exact fun _ hp => M.field_osc hh hf _ hp

end Joint

/-! ## Far tail -/

/-- Far velocity at physical position corresponding to a label,
with cutoff moving as a function of label. -/
def tail (x : AsymptoticVector3) := M.field (cut M.s x, M.Φ x)

/-- Frame regularity scale. -/
abbrev rad (x : AsymptoticVector3) := M.s.clip x / M.R

theorem rad_pos (x) : 0 < M.rad x :=
  div_pos (lt_min (M.good.height_pos x) one_pos)
    (zero_lt_one.trans_le M.rates.base)

theorem tail_regular : Regular M.tail := by
  unfold tail field B
  exact M.source.joint_cBsLo.comp (f := fun x => (cut M.s x, M.Φ x))
    ((cut_regular M.good).prod M.chart.reg) (fun x _ => cut_pos M.good x)

variable [FarApart]

theorem tail_value (x) : ‖M.tail x‖ ≤ de (-1.8) :=
  (M.far_low (cut_pos M.good x) (M.far_cut x)).1

theorem tail_center (hx : ‖x‖ ≤ 1) :
    CJetOffset (box (M.rad x)) M.tail x
      (de (-1.79) * M.rad x) := by
  have he : M.rad x = M.s.height x / M.R := by
    rw [rad, Shape.clip, min_eq_left (M.good.height_le hx)]
  have hp := M.good.height_pos x
  have hm : PositiveOrderJetBound (box (M.rad x)) M.Φ x (box ‖cut M.s x‖) := by
    refine PositiveOrderJetBound.of_jacobianWithin_ball M.chart.reg.atPoint (M.chart.jet x hx) ?_
    rw [he, norm_cut hx]
    trop [hp, M.rates.pos, M.rates.fromPose, M.rates.fromFar]
  have hc := ((jet_cut M.good hx).mono_set (box_mono (show M.rad x ≤ _ by
    rw [he]; trop [hp, M.rates.base]))).map
  have ha : PositiveOrderJetBound (box (M.rad x)) (fun x => (cut M.s x, M.Φ x)) x
      (box ‖cut M.s x‖) := (hc.prod hm).mono (fun p hv =>
        show max ‖p.1‖ ‖p.2‖ ≤ _ from max_le hv.1 hv.2)
  unfold tail
  refine ((M.field_center (cut_pos M.good x) (M.far_cut x))
    |>.comp (f := fun x => (cut M.s x, M.Φ x)) ha).mono ?_
  rw [norm_cut hx, he]
  trop [hp, M.rates.frame, M.rates.base]

omit [FarApart] in
theorem tail_eq (y) : M.tail y = M.B (cut M.s y) (M.Φ y) := rfl

theorem tail_jac (hx : ‖x‖ ≤ 1) :
    JetBound (box (M.rad x)) (jacobianWithin univ M.tail) x (de (-1.79)) :=
  (jac_center (M.rad_pos x) (M.tail_center hx)).mono (by trop [M.rad_pos x])

end World

/-! ## Frame drift estimate -/

section Coefficient

/-- Matrix multiplying the low velocity in the frame formula. -/
def lowCoeff (s : Shape) (p : AsymptoticVector3 → AsymptoticVector3) (z : AsymptoticVector3) : Mat :=
  frameCut s.radius z • (jacobianWithin univ p z)⁻¹

variable {s : Shape} {r : ℝ} {p : AsymptoticVector3 → AsymptoticVector3} (hs : s.Good) (hp : Pose r p)

include hs hp

theorem lowCoeff_jet {z : AsymptoticVector3} (hz : ‖z‖ ≤ 1) :
    JetBound (box r⁻¹) (lowCoeff s p) z (r ^ 2) := by
  have hd : JetBound (box r⁻¹) (fun z => (jacobianWithin univ p z).det) z 1 := by
    simp only [hp.det]
    exact (JetBound.const 1).mono (norm_one.le)
  have hi := (hp.jac_jet hz).matInv_of_det hd
    (by simp [hp.det]) (by simp [hp.det])
  exact (((jet_frameCut hs z).mono_set (box_mono (by trop [hp.one]))).smul hi).mono
    (by norm_num)

end Coefficient

variable [FarApart]

namespace World

variable (M : World)

theorem dot_inside {p y : AsymptoticVector3 → AsymptoticVector3}
    (h : Scene M.s M.r M.R p y) {x} (hx : ‖x‖ ≤ 1)
    {d : AsymptoticVector3 → AsymptoticVector3}
      (he : ∀ z, d z = lowCoeff M.s p (z + y z) *ᵥ M.tail z) :
    ‖d x‖ ≤ de (-1.775) ∧
    CJetOffset (box (M.rad x)) d x (M.rad x * de (-1.775)) := by
  have hp := M.rad_pos x
  have hr := M.rates.pos
  have hl : M.rad x ≤ M.r⁻¹ := by
    unfold rad Shape.clip
    trop [hr, M.rates.wide]
  have hm : PositiveOrderJetBound (box (M.rad x)) (fun x => x + y x) x (box (M.rad x)) :=
    PositiveOrderJetBound.of_jacobianWithin_ball h.tame.plusReg.atPoint
      (h.tame.plusJet (by trop) _) (one_mul _).le
  have hu : ‖x + y x‖ ≤ 1 := (h.tame.plusUnit (by trop)).mpr hx
  have hc := lowCoeff_jet h.good h.pose hu
  have hcc := hc.toOffset.narrow hp hl le_rfl
  constructor
  · rw [he]
    exact (norm_mulVec_le ..).trans (by trop [hr, M.rates.pose, hc.norm, M.tail_value x])
  rw [funext he]
  refine (offset_mulVec (hcc.comp (f := fun x => x + y x) hm) (M.tail_center hx)).mono ?_
  trop [hc.norm, M.tail_value x, hp, hl, hr, M.rates.pose]

/-- Frame drift update: beats frame bounds, at the same rate R. -/
theorem dot_tame {p y d : AsymptoticVector3 → AsymptoticVector3} (h : Scene M.s M.r M.R p y)
    (hr : Regular d) (he : ∀ z, d z = lowCoeff M.s p (z + y z) *ᵥ M.tail z) :
    M.s.Tame M.R (de (-1.775)) d := by
  have ht (x) : ‖d x‖ ≤ de (-1.775) ∧
      CJetOffset (box (M.rad x)) d x (M.rad x * de (-1.775)) := by
    by_cases hx : ‖x‖ ≤ 1
    · exact M.dot_inside h hx he
    have hn : d =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds (not_le.mp hx))]
        with z hz
      have hh : 1 < ‖z + y z‖ := lt_of_not_ge fun hh =>
        (show 1 < ‖z‖ from hz).not_ge ((h.tame.plusUnit (by trop)).mp hh)
      rw [he, lowCoeff, frameCut_zero h.good hh, zero_smul, Matrix.zero_mulVec]
    have hd : d x = 0 := hn.self_of_nhds
    constructor
    · rw [hd, norm_zero]
      trop
    · exact ((CJetOffset.const _).congr hn).mono (by trop [M.rad_pos x])
  exact ⟨hr, fun x => (ht x).1, fun x =>
    (jac_center (M.rad_pos x) (ht x).2).mono (by trop [M.rad_pos x])⟩

/-! ## For the trimming step -/

theorem field_jet (hh : 0 < (farScale : 𝓡)) (X) :
    JetBound (box ‖farScale‖) M.field (farScale, X) (de (-1.8)) := by
  obtain ⟨x, rfl⟩ := M.chart.bijective.2 X
  have hf : M.Far x ‖farScale‖ := fun hx => by trop [(M.good.box hx).short_le]
  exact (M.field_center hh hf).cjet_max.mono (max_le (by trop) (M.far_low hh hf).1)

theorem slow_jet {p : AsymptoticVector3 → AsymptoticVector3} (hs : Pose 1 p) (x) :
    JetBound (box ‖farScale‖) (frameField M.s.radius p M.w farScale) x (de (-1.77)) := by
  by_cases hx : ‖x‖ ≤ 1
  · have hh : ‖(farScale : 𝓡)‖ ≤ (1 : ℝ)⁻¹ := by trop
    have hc := (lowCoeff_jet M.good hs hx).mono_set (box_mono hh)
    have hm : PositiveOrderJetBound (box ‖farScale‖) p x (box ‖farScale‖) :=
      PositiveOrderJetBound.of_jacobianWithin_ball hs.reg.atPoint
        ((hs.jac_jet hx).mono_set (box_mono hh)) (one_mul _).le
    have hpm : PositiveOrderJetBound (box ‖farScale‖) (fun z => (farScale, p z)) x (box ‖farScale‖) :=
      ((JetBound.const _).map.prod hm).mono
        (fun v hv => show max ‖v.1‖ ‖v.2‖ ≤ _ from max_le hv.1 hv.2)
    have hv := hc.mulVec
      ((M.field_jet (cpowN_pos _) (p x)).comp (f := fun z => (farScale, p z)) hpm)
    refine (hv.mono (by trop)).congr (Eventually.of_forall fun z => ?_)
    simp only [frameField, field, lowCoeff, Matrix.smul_mulVec, B]
  · refine ((JetBound.const 0).mono (by trop)).congr ?_
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds (not_le.mp hx))]
      with z hz
    simp only [frameField, frameCut_zero M.good (show 1 < ‖z‖ from hz), zero_smul]

end World

section Assembly

variable {s : Shape} {r R : ℝ} {p y ω : AsymptoticVector3 → AsymptoticVector3}
  (h : Scene s r R p y) (hw : s.Splits ω)

/-- Work at an instant. -/
def instant (h : Scene s r R p y) (hw : s.Splits ω) : World :=
  ⟨s, r, R, chart p y, ω, vorticity (chart p y) ω, h.good, h.rates, h.chart_ok, hw,
    h.chart_ok.pushed h.good hw⟩

include h hw

theorem tame : s.Tame R (de (-1.775)) (frameDot s p y ω) := by
  refine (instant h hw).dot_tame h (regular_dot h (instant h hw).source) ?_
  intro z
  rw [World.tail_eq]
  simp only [frameDot, frameField, lowCoeff, instant, World.B, Matrix.smul_mulVec,
    chart, Function.comp_apply, Pi.add_apply, id_eq]

/-- In case of a twisting trim step, far cutoff is constant.
Frame velocity can be formulated as a field on the twist target
(`eq_vel`). The field has a low rate if the pose with twist removed is
smooth (cf. “idle” control in trim steps). -/
theorem slowField {slow twist : AsymptoticVector3 → AsymptoticVector3}
    (hm : s.m = 1)
    (ht : Regular twist) (hrot : ∀ x, ∃ θ, twist x = O2.rotate θ x)
    (hs : Pose 1 slow) (hp : p = slow ∘ twist) :
    SlowField s p y ω slow twist := by
  refine ⟨regular_field _ hs (instant h hw).source (fun _ => cpowN_pos _)
      (RegularOn.const _) RegularOn.id,
    (instant h hw).slow_jet hs, fun x => ?_⟩
  let z := x + y x
  have he : jacobianWithin univ p z =
      jacobianWithin univ slow (twist z) * jacobianWithin univ twist z := by
    rw [hp]
    exact jacobianWithin_comp hs.reg.atPoint.diff ht.atPoint.diff
  have hf : (jacobianWithin univ slow (twist z))⁻¹ =
      jacobianWithin univ twist z * (jacobianWithin univ p z)⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [← Matrix.mul_assoc, ← he, Matrix.mul_nonsing_inv]
    rw [h.pose.det]
    exact isUnit_one
  have hr : frameCut s.radius (twist z) = frameCut s.radius z := by
    obtain ⟨θ, hθ⟩ := hrot z
    change twist z = (O2.proper θ).act z at hθ
    rw [hθ, frameCut_act]
  have hxp : p z = slow (twist z) := congrFun hp z
  rw [frameDot, frameField, frameField, cut, Shape.gauge_eq_one hm, mul_one]
  dsimp only [z] at hf hr hxp
  rw [hxp, hf, hr, Matrix.mulVec_smul, Matrix.mulVec_mulVec]

end Assembly

end HarmonicTransfer.Tip.Step.VelocityAux

export HarmonicTransfer.Tip.Step.VelocityAux (slowField)

end

end OAI.MathematicalPhysics.NavierStokes
