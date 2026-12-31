module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KillingReady.WorldKilling
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Setup
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MergerReport
public import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Ward.RenderWeakPatch
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSpaceIso
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManScalar

/-!
# Transporting Killing exclusion into the finished spacetime

A fixed ball in I suffices. We have Killing exclusion on that ball
for the base station from a ward. We have convergence there in high
regularity. Thus the exclusion persists; the same ball can be used in
every late stage and any connected spacetime containing I.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KillingReady

set_option autoImplicit false

public section

section
open scoped VacuumCollapse.Extensions.Matrix

open Merger World Coord Filter Set Metric
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
open scoped Topology ContDiff

sb_fix_matrix

private lemma same_witness {g h : V 4 → Mat 4 4} {U}
    (w : NoKilling g U) (e : ∀ x ∈ U, h =ᶠ[𝓝 x] g) :
    NoKilling h U := by
  intro X c hc hX he
  refine w X c hc hX (fun x hx => ?_)
  simpa only [symgrad, christ, pd, Pi.smul_apply, (e x hx).fderiv_eq, (e x hx).eq_of_nhds] using he hx

private lemma patch {w : Workspace} (hw : w.Frame) {g}
    (hm : BoxMatchGerm w.g w.ic iCoords g)
    {z : V 4} {r : ℝ} (hr : 0 < r) (hb : ball z r ⊆ iCoords)
    (h : NoKilling g (ball z r)) {M} (hM : w.I ⊆ M) :
    w.N.KillingPatch w.g.mat M := by
  have hs := hb.trans hw.ibox.target
  have c := hw.ibox.chart
  refine ⟨w.ic.symm, z, r, hr, fun x hx => hM ?_, w.ic.symm.injOn.mono hs, fun x hx => ?_,
    same_witness h (fun x hx => hm.mat x (hb hx))⟩
  · rw [← hw.ibox.image]
    exact mem_image_of_mem _ (hb hx)
  · exact ⟨(c.symm_cdAt (hs hx)).of_le (by decide),
      (c.of_le (by decide)).det_jac_symm_ne (hs hx)⟩

private noncomputable def point : V 3 := Pi.single 0 0.099

private lemma point_rad : rad point = 0.099 := by
  unfold rad point
  rw [Real.sqrt_eq_iff_mul_self_eq (by simp; positivity) (by norm_num)]
  norm_num

private lemma in_box : closedBall (tx 1 point) 0.00001 ⊆ iCoords := by
  let z := tx 1 point
  intro x hx
  have hd : ‖x - z‖ ≤ 0.00001 := by rw [← dist_eq_norm]; exact hx
  constructor
  · have h : |x 0 - 1| ≤ 0.00001 :=
      (norm_le_pi_norm (x - z) 0).trans hd
    linarith [neg_le_abs (x 0 - 1)]
  · change rad (sp x) ≤ 1 / 8
    calc
      rad (sp x) ≤ rad (sp (x-z)) + rad (sp z) := by
        simpa [sp_sub] using rad_add_le (sp (x-z)) (sp z)
      _ ≤ 2 * 0.00001 + 0.099 := by
        rw [show sp z = point by simp [z], point_rad]
        exact add_le_add_left ((rad_le _).trans (mul_le_mul
          (by rw [Real.sqrt_le_iff]; norm_num)
          ((norm_sp_le _).trans hd) (norm_nonneg _) (by norm_num))) _
      _ ≤ _ := by norm_num

open Attach

variable [Run] [BaseStation] [IField] [ITracks]
  [Target] [Setup] [SetupOK] [Seated]

omit [Target] [Setup] [SetupOK] [Seated] in
private lemma limit {x} (hx : x ∈ iCoords) :
    TendsCAt 50 atTop IField.phys BaseStation.gi x := by
  refine (ITracks.«local» ((neg_lt_zero.mpr IField.margin_pos).trans_le hx.1)
    ((show rad (sp x) ≤ rim from hx.2).trans_lt (by norm_num [rim]))).of_le ?_
  exact_mod_cast (show 50 ≤ order Run.r by unfold order; omega)

private lemma metric {x} (hx : x ∈ iCoords) :
    IsMetricAt 50 BaseStation.gi x := by
  refine ⟨(limit hx).contDiffAt, .of_forall fun y => ?_, ?_⟩
  · rw [Seated.gi, ← Cyl.exp_back .i]
    exact (Cyl.back_symm ..).smul _
  · rw [Seated.gi, pullback, pull, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    have h := (SetupOK.stage.floor.base.good _ (Cyl.place_ne .i x)).det_ne
    exact mul_ne_zero (mul_ne_zero (Cyl.jac_place_det .i x) h) (Cyl.jac_place_det .i x)

omit [Target] [Setup] [SetupOK] [Seated] in
private lemma stage_metric :
    ∀ᶠ n in atTop, ∀ x ∈ iCoords, IsMetricAt 2 (IField.phys n) x := by
  filter_upwards [ITracks.smooth] with n h x hx
  have ht := (neg_lt_zero.mpr IField.margin_pos).trans_le hx.1
  have hr : rad (sp x) < 0.1302 :=
    (show rad (sp x) ≤ rim from hx.2).trans_lt (by norm_num [rim])
  refine ⟨(h _ ht hr).1.of_le (by decide), ?_, (h _ ht hr).2.det_ne⟩
  filter_upwards [(continuous_apply (0 : Fin 4)).continuousAt.eventually (lt_mem_nhds ht),
    (continuous_rad.comp continuous_sp).continuousAt.eventually (gt_mem_nhds hr)] with y hy hy'
  exact (h y hy hy').2.isSymm

open scoped Assembly.Merger in
theorem provider [BaseOK] [Stride] [EField]
    [RobustAPI] [Mfd.KillingPatch.API] : KillingReady where
  ready := by
    have ward : WBall BaseStation.gi (tx 1 point) 0.00001 :=
      Seated.gi.symm ▸ SetupOK.wards.inner _ _ point_rad
    obtain ⟨c, hc, -, hw⟩ := ward
    let r := 0.00001 / (16*c)
    have hr : 0 < r := by unfold r; positivity
    have hb : closedBall (tx 1 point) r ⊆ iCoords :=
      (closedBall_subset_closedBall
        (div_le_self (by norm_num) (one_le_mul_of_one_le_of_one_le (by norm_num) hc.le))).trans in_box
    obtain ⟨ε, hp, he⟩ := RobustAPI.local_ball hw.noKilling hr (fun _ hx => metric (hb hx))
    filter_upwards [stage_metric, Cyl.Ward.close_eventually (isCompact_closedBall _ _) hp
      (fun _ hx => (limit (hb hx)).of_le (by decide))] with n hn close w hw hm M hM ho hc hg
    have witness := he _ (fun _ hx => hn _ (hb hx)) close.val close.der
    exact (patch hw hm hr (ball_subset_closedBall.trans hb) witness hM).noKilling ho hc
      hg.reg (fun _ hx => hg.isMetricAt hx)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.KillingReady.provider

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KillingReady
