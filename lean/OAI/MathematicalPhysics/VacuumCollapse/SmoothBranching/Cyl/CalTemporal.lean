module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.CalMetric
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Change
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact

/-!
# Chamber orientation and band geometry

Cf. Za3.1 (cylinder charts).
Also passage of weak comparisons (Z and X).

* Consequences of the strict tests `Base`, including rising latitude
  across the cap collar. The second chamber time is increasing
  even over the full corresponding disk.
* Metric and time-orientation compatibility, Cᵏ convergence.
* Stability of the strict tests, assuming convergence on bounded
  regions after recentering.
* Passage of ray and corrected ray comparison into chamber coordinates.
  The domain here can be taken maximal: all of the region where
  the limiting time is temporal in the given chart.
* Both directions of ray conjugacy in the inner chamber.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl

set_option autoImplicit false
@[expose] public section
noncomputable section
open SmoothBranching.Extensions
open Real World _root_.Set _root_.Filter
open scoped Matrix.Norms.Elementwise
open scoped _root_.Matrix _root_.ContDiff Topology

section Bands
open Cone.Extensions

variable {g : Fabric} {c c' : Ch} {x v : V 4}

theorem ori_g (c : Ch) (g : Fabric) (x : V 4) :
    (ori c g x).g = back c g x := rfl

theorem Good.cone (h : Good g) (c : Ch) (x : V 4) :
    (ori c g x).Good :=
  Cone.pull_good_iff.mpr ⟨(h _ (place_ne _ _)).good, frame_det _ _⟩

theorem causal_ori (c : Ch) (g : Fabric) (x v : V 4) :
    (ori c g x).causal v ↔
      (Cone.ofSlice (met g (place c x))).causal (fderiv ℝ (place c) x v) := by
  rw [ori, Cone.pull_causal _ (frame_det c x), frame, Matrix.smul_mulVec,
    Cone.causal_smul_iff _ (exp_pos _), jacmat_mulVec]

private theorem slice_time_smul (m : Mat 4 4) {r : ℝ} (hr : 0 < r) (v : V 4) :
    (Cone.ofSlice m).time (r • v) ↔ (Cone.ofSlice m).time v := by
  rw [Cone.ofSlice_time, Cone.ofSlice_time, Pi.smul_apply, bil_smul_left, bil_smul_right]
  have e (a : ℝ) : r * a < 0 ↔ a < 0 := by simpa using (mul_lt_mul_iff_right₀ hr (b := a) (c := 0))
  simp only [smul_eq_mul, e, mul_pos_iff_of_pos_left hr]

theorem time_ori (c : Ch) (g : Fabric) (x v : V 4) :
    (ori c g x).time v ↔
      (Cone.ofSlice (met g (place c x))).time (fderiv ℝ (place c) x v) := by
  rw [ori, Cone.pull_time, frame, Matrix.smul_mulVec, slice_time_smul _ (exp_pos _), jacmat_mulVec]

theorem ori_eq (c : Ch) (g : Fabric) (x : V 4) :
    ori c g x =
      ((Cone.ofSlice (met g (place c x))).pull (jacmat (place c) x)).scale
        (exp (-(2 * scaleLog c x))) := by
  apply Cone.eq
  · rw [ori_g, back, frame, pull_smul, sq, ← exp_add, ← neg_add, ← two_mul]
    rfl
  intro v
  rw [time_ori, Cone.scale_time, Cone.pull_time, jacmat_mulVec]

structure Over (c c' : Ch) (f : V 4 → V 4) (x : V 4) : Prop where
  diff : DifferentiableAt ℝ f x
  agrees : place c =ᶠ[𝓝 x] place c' ∘ f

variable {f : V 4 → V 4}
namespace Over
variable (h : Over c c' f x)
include h

theorem eq : place c x = place c' (f x) := h.agrees.self_of_nhds

theorem jac :
    jacmat (place c) x = jacmat (place c') (f x) * jacmat f x := by
  rw [← jacmat_comp ((contDiff_place c').differentiable (by simp) _) h.diff]
  ext i j
  rw [jacmat_apply, jacmat_apply, pd, pd, h.agrees.fderiv_eq]

theorem det : (jacmat f x).det ≠ 0 := by
  have h0 := jac_place_det c x
  rw [h.jac, Matrix.det_mul] at h0
  exact (mul_ne_zero_iff.mp h0).2

theorem orientation (g : Fabric) :
    ori c g x = ((ori c' g (f x)).pull (jacmat f x)).scale
      (exp (2 * (scaleLog c' (f x) - scaleLog c x))) := by
  rw [ori_eq, ori_eq, Cone.pull_scale, Cone.scale_scale, ← exp_add, mul_sub,
    show ∀ a b : ℝ, a - b + -a = -b by intros; ring, h.eq, h.jac, Cone.pull_mul]

theorem metric (g : Fabric) :
    back c g x = exp (2 * (scaleLog c' (f x) - scaleLog c x)) •
      pull (back c' g (f x)) (jacmat f x) :=
  congrArg Cone.g (h.orientation g)

end Over

theorem over_ie (x : V 4) : Over .i .e switch x :=
  ⟨contDiff_switch.differentiable (by simp) _, .of_forall (by simp [ofE])⟩

theorem over_ei (x : V 4) : Over .e .i switch x :=
  ⟨contDiff_switch.differentiable (by simp) _, .rfl⟩

theorem gi_eq (g : Fabric) (x : V 4) :
    gi g x = exp (2 * radClock (sp x)) • pull (ge g (switch x)) (jacmat switch x) := by
  simpa only [scaleLog, switch_time, Ch.sgn, one_mul, neg_mul, sub_neg_eq_add,
    sub_add_cancel] using (over_ie x).metric g

theorem ge_eq (g : Fabric) (x : V 4) :
    ge g x = exp (-(2 * radClock (sp x))) • pull (gi g (switch x)) (jacmat switch x) := by
  have he : scaleLog .i (switch x) - scaleLog .e x = -radClock (sp x) := by
    simp only [scaleLog, switch_time, Ch.sgn]
    ring
  simpa only [he, mul_neg] using (over_ei x).metric g

/-! ## Temporal functions -/

def Rising (C : Cone 4) (x : V 4) (a : V 4 → ℝ) : Prop :=
  ∀ v, C.causal v → v ≠ 0 → 0 < fderiv ℝ a x v

variable {C : Cone 4} {a b : V 4 → ℝ}

theorem rising_congr (h : a =ᶠ[𝓝 x] b) : Rising C x a ↔ Rising C x b := by
  simp only [Rising, h.fderiv_eq]

theorem rising_pull (hf : DifferentiableAt ℝ f x) (hd : (jacmat f x).det ≠ 0)
    (ha : DifferentiableAt ℝ a (f x)) {r : ℝ} (hr : 0 < r) :
    Rising ((C.pull (jacmat f x)).scale r) x (a ∘ f) ↔ Rising C (f x) a := by
  simp only [Rising, Cone.scale_causal _ hr, Cone.pull_causal _ hd, fderiv_comp _ ha hf,
    ContinuousLinearMap.comp_apply]
  simp_rw [← jacmat_mulVec f]
  constructor
  · intro h v
    obtain ⟨u, rfl⟩ := mulVec_surjective_iff_det_ne.mpr hd v
    exact fun hc hv => h u hc (fun e => hv (by rw [e, Matrix.mulVec_zero]))
  · exact fun h v hc hv => h _ hc (mulVec_ne_zero (mulVec_injective_iff_det_ne.mpr hd) hv)

theorem rising_place (ha : DifferentiableAt ℝ a (place c x)) :
    Rising (ori c g x) x (a ∘ place c) ↔
      Rising (Cone.ofSlice (met g (place c x))) (place c x) a := by
  rw [ori_eq]
  exact rising_pull ((contDiff_place _).differentiable (by simp) _) (jac_place_det _ _) ha
    (exp_pos _)

theorem Over.rising (h : Over c c' f x) (ha : DifferentiableAt ℝ a (f x)) :
    Rising (ori c g x) x (a ∘ f) ↔ Rising (ori c' g (f x)) (f x) a := by
  rw [h.orientation]
  exact rising_pull h.diff h.det ha (exp_pos _)

theorem rising_comp (ha : DifferentiableAt ℝ a x) {u : ℝ → ℝ} {u' : ℝ}
    (hu : HasDerivAt u u' (a x)) (hu' : 0 < u') :
    Rising C x (u ∘ a) ↔ Rising C x a := by
  rw [Rising, (hu.hasFDerivAt.comp _ ha.hasFDerivAt).fderiv]
  simp [Rising, mul_pos_iff_of_pos_right hu']

theorem Rising.add (h : Rising C x a) (h' : Rising C x b) (ha : DifferentiableAt ℝ a x)
    (hb : DifferentiableAt ℝ b x) :
    Rising C x (a + b) := by
  rw [Rising, fderiv_add ha hb]
  exact fun v hc hv => add_pos (h v hc hv) (h' v hc hv)

private theorem diff_tm : DifferentiableAt ℝ (fun u => u 0) x :=
  differentiable_apply _ _

theorem rising_time :
    Rising C x (fun u => u 0) ↔ C.temporal (Pi.single 0 1) := by
  simp only [Cone.temporal, single_dotProduct, one_mul]
  rw [show Rising C x (fun u => u 0) =
        Rising C x (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 4)) from rfl,
      Rising, ContinuousLinearMap.fderiv]
  rfl

theorem Good.rising_q (h : Good g) (c : Ch) (x : V 4) :
    Rising (ori c g x) x (fun u => place c u 0) :=
  (rising_place diff_tm).mpr (rising_time.mpr (h _ (place_ne _ _)).temporal)

private theorem diff_rad_sp (hx : sp x ≠ 0) :
    DifferentiableAt ℝ (fun y => rad (sp y)) x :=
  (differentiableAt_rad hx).comp _ (spCLM 3).differentiableAt

private theorem cont_rad_sp : Continuous (fun y : V 4 => rad (sp y)) :=
  continuous_rad.comp (spCLM 3).continuous

theorem rising_rad (hx : sp x ≠ 0) :
    Rising C x (fun u => rad (sp u)) ↔ C.temporal (tx 0 (sp x)) := by
  have e (v : V 4) :
      tx 0 (sp x) ⬝ᵥ v = sp x ⬝ᵥ sp v := by
    simp only [dotProduct]
    rw [Fin.sum_univ_succ]
    simp [sp_apply]
  have d := fderiv_fun_comp x (differentiableAt_rad hx) (spCLM 3).differentiableAt
  rw [show fderiv ℝ sp x = spCLM 3 from (spCLM 3).fderiv] at d
  rw [Rising, d, Cone.temporal]
  simp only [ContinuousLinearMap.comp_apply, fderiv_rad hx, e, spCLM_apply, dir, smul_dotProduct,
    smul_eq_mul, mul_pos_iff_of_pos_left (inv_pos.mpr (rad_pos_iff.mpr hx))]

theorem rising_radClock (hx : 1 / 32 < rad (sp x)) :
    Rising C x (fun u => radClock (sp u)) ↔ Rising C x (fun u => rad (sp u)) := by
  let f : ℝ → ℝ := fun r => 100 * log (8 * r)
  have hr : 0 < rad (sp x) := lt_trans (by norm_num) hx
  have hf : HasDerivAt f (100 * (8 * 1 / (8 * rad (sp x)))) (rad (sp x)) :=
    (((hasDerivAt_id' _).const_mul 8).log (by dsimp; positivity)).const_mul 100
  refine Iff.trans ?_ (rising_comp (diff_rad_sp (rad_pos_iff.mp hr)) hf (by positivity))
  apply rising_congr
  filter_upwards [cont_rad_sp.continuousAt.eventually (eventually_gt_nhds hx)] with y hy
  exact radClock_eq hy.le

theorem Good.temporal_e (h : Good g) (hx : radiusAt (1 / 2) < rad (sp x)) :
    (ori .e g x).temporal (Pi.single 0 1) := by
  rw [← rising_time, ← rising_comp diff_tm (hasDerivAt_exp _) (exp_pos _)]
  have e : (fun y => place .e y 0) =ᶠ[𝓝 x] exp ∘ (fun y => y 0) := by
    filter_upwards [cont_rad_sp.continuousAt.eventually (eventually_gt_nhds hx)] with y hy
    exact ofE_time hy.le
  exact (rising_congr e).mp (h.rising_q _ _)

theorem Good.temporal_i (h : Good g) (hx : rad (sp x) < radiusAt (-1 / 2)) :
    (ori .i g x).temporal (Pi.single 0 1) := by
  have hf : HasDerivAt (fun r => -exp (-r)) (exp (-(x 0))) (x 0) := by
    convert! (hasDerivAt_id' (x 0)).neg.exp.neg using 1
    simp
  rw [← rising_time, ← rising_comp diff_tm hf (exp_pos _)]
  have e : (fun y => place .i y 0) =ᶠ[𝓝 x] ((fun r => -exp (-r)) ∘ (fun y => y 0)) := by
    filter_upwards [cont_rad_sp.continuousAt.eventually (eventually_lt_nhds hx)] with y hy
    simp [ofI_left hy.le]
  exact (rising_congr e).mp (h.rising_q _ _)

namespace Base

variable (h : Base g)
include h

theorem temporal_e (hx : 0.112 ≤ rad (sp x)) :
    (ori .e g x).temporal (Pi.single 0 1) := by
  rcases le_or_gt (rad (sp x)) 0.14 with hu|hu
  · exact h.t _ ⟨hx, hu⟩
  · exact h.good.temporal_e (radiusAt_half.trans ((by norm_num : (0.126:ℝ) < 0.14).trans hu))

theorem sliced_i (hx : rad (sp x) ≤ 0.14) : Sliced (gi g x) :=
  (h.good.cone _ _).sliced (h.tau _ hx)

theorem sliced_e (hx : 0.112 ≤ rad (sp x)) : Sliced (ge g x) :=
  (h.good.cone _ _).sliced (h.temporal_e hx)

theorem ori_i (hx : rad (sp x) ≤ 0.14) : ori .i g x = Cone.ofSlice (gi g x) :=
  ((h.good.cone _ _).slice_eq (h.tau _ hx)).symm

theorem ori_e (hx : 0.112 ≤ rad (sp x)) : ori .e g x = Cone.ofSlice (ge g x) :=
  ((h.good.cone _ _).slice_eq (h.temporal_e hx)).symm

theorem i_switch (hx : 0.112 ≤ rad (sp x)) :
    Rising (ori .i g x) x (fun y => switch y 0) :=
  ((over_ie x).rising diff_tm).mpr (rising_time.mpr (h.temporal_e (by rwa [sp_switch])))

theorem e_switch (hx : rad (sp x) ≤ 0.14) :
    Rising (ori .e g x) x (fun y => switch y 0) :=
  ((over_ei x).rising diff_tm).mpr (rising_time.mpr (h.tau _ (by rwa [sp_switch])))

omit h in
private theorem rad_overlap
    (h0 : (C.temporal (Pi.single 0 1)))
    (h1 : Rising C x (fun y => switch y 0))
    (hx : 0.112 ≤ rad (sp x)) :
    Rising C x (fun y => rad (sp y)) := by
  have h2 := h1.add (rising_time.mpr h0)
    (diff_tm.comp x ((over_ie x).diff)) diff_tm
  rw [← rising_radClock (lt_of_lt_of_le (by norm_num) hx)]
  exact (rising_congr (by filter_upwards with y; simp [switch_time])).mp h2

theorem rad_i (hx : rad (sp x) ∈ Icc 0.112 0.14) :
    Rising (Cone.ofSlice (gi g x)) x (fun y => rad (sp y)) := by
  rw [← h.ori_i hx.2]
  exact rad_overlap (h.tau _ hx.2) (h.i_switch hx.1) hx.1

theorem rad_e (hx : rad (sp x) ∈ Icc 0.112 0.14) :
    Rising (Cone.ofSlice (ge g x)) x (fun y => rad (sp y)) := by
  rw [← h.ori_e hx.1]
  exact rad_overlap (h.temporal_e hx.1) (h.e_switch hx.2) hx.1

theorem rad_e_rear (hx : rad (sp x) ∈ Icc 0.182 0.203) :
    Rising (Cone.ofSlice (ge g x)) x (fun y => rad (sp y)) := by
  rw [← h.ori_e (le_trans (by norm_num) hx.1)]
  exact (rising_rad (rad_pos_iff.mp (lt_of_lt_of_le (by norm_num) hx.1))).mpr (h.rear _ hx)

end Base

theorem rising_coords (hx : x ∈ dom c) (ha : DifferentiableAt ℝ a (coords c x)) :
    Rising (Cone.ofSlice (met g x)) x (a ∘ coords c) ↔
      Rising (ori c g (coords c x)) (coords c x) a := by
  have h := ha.comp x ((contDiffAt_coords hx).differentiableAt (by simp))
  have hh := h
  rw [← place_coords hx] at hh
  have e := rising_place (g := g) hh
  rw [show (a ∘ coords c) ∘ place c = a by funext y; simp only [Function.comp_apply, coords_place],
    place_coords hx] at e
  exact e.symm

theorem Base.tau_x (h : Base g) (hx : x ∈ domI) (hr : rad (sp (toI x)) ≤ 0.14) :
    Rising (Cone.ofSlice (met g x)) x (fun y => toI y 0) :=
  (rising_coords (c := .i) hx diff_tm).mpr (rising_time.mpr (h.tau _ hr))

theorem Base.t_x (h : Base g) (hx : x ∈ domI) (hr : 0.112 ≤ rad (sp (toE x))) :
    Rising (Cone.ofSlice (met g x)) x (fun y => toE y 0) :=
  (rising_coords (c := .e) hx diff_tm).mpr (rising_time.mpr (h.temporal_e hr))

theorem rising_lat_iff (hx : radiusAt (1 / 2) < rad (sp x)) :
    Rising (Cone.ofSlice (met g (ofE x))) (ofE x) lat ↔
      Rising (ori .e g x) x (fun y => rad (sp y)) := by
  have e : lat ∘ place .e =ᶠ[𝓝 x] cut ∘ (fun y => rad (sp y)) := by
    filter_upwards [cont_rad_sp.continuousAt.eventually (eventually_gt_nhds hx)] with y hy
    simpa [ofE] using lat_ofI_eq (u := switch y) (by rw [sp_switch]; exact hy.le)
  have hr := (radiusAt_pos _).trans hx
  exact ((rising_place (c := .e)
      ((contDiffAt_lat (k := ∞) (ofE_ne x)).differentiableAt (by simp))).symm.trans
    ((rising_congr e).trans (rising_comp (diff_rad_sp (rad_pos_iff.mp hr))
      ((contDiffAt_cut (k := ∞) hr).differentiableAt (by simp)).hasDerivAt
      (deriv_cut_pos hr))))

theorem Base.rising_lat (h : Base g) (hx : lat x ∈ Icc (cut 0.182) (cut 0.203)) :
    Rising (Cone.ofSlice (met g x)) x lat := by
  have hm : x ∈ domI := mem_domI_of_lat
    (by rintro rfl; have := pos_of_lat_pos ((cut_pos _).trans_le hx.1); simp at this)
    (hx.2.trans_lt (cut_lt_one (by norm_num)))
  rw [← ofE_toE hm] at hx ⊢
  have hl := (le_lat_ofE (radiusAt_half.le.trans (by norm_num))).mp hx.1
  have hr := (lat_ofE_le (radiusAt_half.le.trans (by norm_num))).mp hx.2
  rw [rising_lat_iff (radiusAt_half.trans_le (le_trans (by norm_num) hl)),
    h.ori_e (le_trans (by norm_num) hl)]
  exact h.rad_e_rear ⟨hl, hr⟩

/-! ## Full expanding disk -/

/-- Radius in disk coordinates on D for an E sphere of radius b. -/
def diskRadius (b : ℝ) : ℝ := b * exp (-(100 * log (8 * b)))

variable {r : ℝ} {w : V 3}

theorem diskRadius_pos (hr : 0 < r) : 0 < diskRadius r := mul_pos hr (exp_pos _)

theorem rad_toDisk (w : V 3) : rad (toDisk w) = diskRadius (rad w) := by
  rw [toDisk, rad_smul, abs_of_pos (exp_pos _), mul_comm]
  rfl

theorem diskRadius_ofDisk (w : V 3) : diskRadius (rad (ofDisk w)) = rad w := by
  rw [← rad_toDisk, toDisk_ofDisk]

theorem hasDerivAt_diskRadius (hr : 0 < r) :
    HasDerivAt diskRadius (-99 * exp (-(100 * log (8 * r)))) r := by
  convert! (hasDerivAt_id' r).mul
    ((((hasDerivAt_id' r).const_mul 8).log (show 8 * r ≠ 0 by positivity)).const_mul 100).neg.exp
    using 1
  dsimp
  field_simp
  ring

theorem diskRadius_strictAntiOn : StrictAntiOn diskRadius (Ioi 0) :=
  strictAntiOn_of_deriv_neg (convex_Ioi _)
    (fun _ hr => (hasDerivAt_diskRadius hr).continuousAt.continuousWithinAt)
    (fun _ hr => by
      rw [(hasDerivAt_diskRadius (interior_subset hr)).deriv]
      exact mul_neg_of_neg_of_pos (by norm_num) (exp_pos _))

theorem ofDisk_le (hw : w ≠ 0) (hr : 0 < r) :
    rad (ofDisk w) ≤ r ↔ diskRadius r ≤ rad w := by
  have h := rad_pos_iff.mpr (ofDisk_eq_zero.not.mpr hw)
  rw [← diskRadius_ofDisk w, diskRadius_strictAntiOn.le_iff_ge hr h]

theorem le_ofDisk (hw : w ≠ 0) (hr : 0 < r) :
    r ≤ rad (ofDisk w) ↔ rad w ≤ diskRadius r := by
  have h := rad_pos_iff.mpr (ofDisk_eq_zero.not.mpr hw)
  rw [← diskRadius_ofDisk w, diskRadius_strictAntiOn.le_iff_ge h hr]

def ontoDisk (y : V 4) : V 4 := tx (y 0) (toDisk (sp y))
def offDisk (x : V 4) : V 4 := tx (x 0) (ofDisk (sp x))

@[simp] theorem sp_ontoDisk (y : V 4) : sp (ontoDisk y) = toDisk (sp y) := sp_tx ..
@[simp] theorem sp_offDisk (x : V 4) : sp (offDisk x) = ofDisk (sp x) := sp_tx ..

@[simp] theorem time_ontoDisk (y : V 4) : ontoDisk y 0 = y 0 := tx_zero ..
@[simp] theorem time_offDisk (x : V 4) : offDisk x 0 = x 0 := tx_zero ..

@[simp] theorem off_ontoDisk (y : V 4) : offDisk (ontoDisk y) = y := by simp [offDisk]
@[simp] theorem onto_offDisk (x : V 4) : ontoDisk (offDisk x) = x := by simp [ontoDisk]

theorem contDiffAt_ontoDisk (hx : sp x ≠ 0) : ContDiffAt ℝ ∞ ontoDisk x :=
  ((txCLE 3).contDiff.contDiffAt.comp x
    ((contDiff_apply ℝ ℝ _).contDiffAt.prodMk
      ((contDiffAt_toDisk hx).comp x (spCLM 3).contDiff.contDiffAt)))

theorem contDiffAt_offDisk (hx : sp x ≠ 0) : ContDiffAt ℝ ∞ offDisk x :=
  ((txCLE 3).contDiff.contDiffAt.comp x
    ((contDiff_apply ℝ ℝ _).contDiffAt.prodMk
      ((contDiffAt_ofDisk hx).comp x (spCLM 3).contDiff.contDiffAt)))

theorem over_ed (hx : 1 / 32 < rad (sp x)) : Over .e .d ontoDisk x := by
  have hx' := rad_pos_iff.mp (lt_trans (by norm_num) hx)
  refine ⟨(contDiffAt_ontoDisk hx').differentiableAt (by simp), ?_⟩
  filter_upwards [cont_rad_sp.continuousAt.eventually (eventually_gt_nhds hx)] with y hy
  simpa [ontoDisk] using ofE_tx (y 0) hy.le

theorem over_de (hx : 1 / 32 < rad (sp (offDisk x))) : Over .d .e offDisk x := by
  have hx' : sp x ≠ 0 := by
    rw [sp_offDisk] at hx
    exact ofDisk_eq_zero.not.mp (rad_pos_iff.mp (lt_trans (by norm_num) hx))
  refine ⟨(contDiffAt_offDisk hx').differentiableAt (by simp), ?_⟩
  have ee := (over_ed hx).agrees.comp_tendsto (contDiffAt_offDisk hx').continuousAt
  filter_upwards [ee] with y hy
  simpa using hy.symm

theorem ge_eq_d (g : Fabric) (hx : 1 / 32 < rad (sp x)) :
    ge g x = pull (gd g (ontoDisk x)) (jacmat ontoDisk x) := by
  simpa [scaleLog] using (over_ed hx).metric g

theorem gd_eq_e (g : Fabric) (hx : 1 / 32 < rad (sp (offDisk x))) :
    gd g x = pull (ge g (offDisk x)) (jacmat offDisk x) := by
  simpa [scaleLog] using (over_de hx).metric g

theorem Base.temporal_d (h : Base g) (hx : rad (sp x) ≤ diskRadius 0.112) :
    (ori .d g x).temporal (Pi.single 0 1) := by
  by_cases hw : sp x = 0
  · rw [← rising_time, ← rising_comp diff_tm (hasDerivAt_exp _) (exp_pos _)]
    have e : (fun y => place .d y 0) =ᶠ[𝓝 x] exp ∘ (fun y => y 0) := by
      have hs : rad (sp x) < radiusAt (-99 * (1 / 2)) := by
        rw [hw, rad_zero]
        exact radiusAt_pos _
      filter_upwards [cont_rad_sp.continuousAt.eventually (eventually_lt_nhds hs)] with y hy
      simp [ofD_right hy.le]
    exact (rising_congr e).mp (h.good.rising_q _ _)
  have hh : 0.112 ≤ rad (sp (offDisk x)) := by
    rw [sp_offDisk]
    exact (le_ofDisk hw (by norm_num)).mpr hx
  have hp := (over_de (lt_of_lt_of_le (by norm_num) hh)).rising (g := g) diff_tm
  rw [show (fun u => u 0) ∘ offDisk = (fun u => u 0) from funext time_offDisk,
    rising_time, rising_time] at hp
  exact hp.mpr (h.temporal_e hh)

theorem Base.sliced_d (h : Base g) (hx : rad (sp x) ≤ diskRadius 0.112) : Sliced (gd g x) :=
  (h.good.cone _ _).sliced (h.temporal_d hx)

theorem Base.ori_d (h : Base g) (hx : rad (sp x) ≤ diskRadius 0.112) :
    ori .d g x = Cone.ofSlice (gd g x) :=
  ((h.good.cone _ _).slice_eq (h.temporal_d hx)).symm

theorem rising_inward_iff (hx : 1 / 32 < rad (sp x)) :
    Rising (ori .d g (ontoDisk x)) (ontoDisk x) (fun y => -rad (sp y)) ↔
      Rising (ori .e g x) x (fun y => rad (sp y)) := by
  have hh : 0 < rad (sp x) := lt_trans (by norm_num) hx
  have hne : sp (ontoDisk x) ≠ 0 := by simpa using rad_pos_iff.mp hh
  refine ((over_ed hx).rising (g := g) (diff_rad_sp hne).neg).symm.trans ?_
  have e : (-(fun y => rad (sp y))) ∘ ontoDisk =
      (-diskRadius) ∘ (fun y => rad (sp y)) := by funext; simp [rad_toDisk]
  rw [e]
  exact rising_comp (diff_rad_sp (rad_pos_iff.mp hh)) (hasDerivAt_diskRadius hh).neg
    (neg_pos.mpr (mul_neg_of_neg_of_pos (by norm_num) (exp_pos _)))

theorem Base.rad_d (h : Base g)
    (hx : rad (sp x) ∈ Icc (diskRadius 0.14) (diskRadius 0.112)) :
    Rising (Cone.ofSlice (gd g x)) x (fun y => -rad (sp y)) := by
  have hw := rad_pos_iff.mp ((diskRadius_pos (by norm_num)).trans_le hx.1)
  have hr : rad (sp (offDisk x)) ∈ Icc 0.112 0.14 := by
    rw [sp_offDisk]
    exact ⟨(le_ofDisk hw (by norm_num)).mpr hx.2, (ofDisk_le hw (by norm_num)).mpr hx.1⟩
  rw [← h.ori_d hx.2, ← onto_offDisk x, rising_inward_iff (lt_of_lt_of_le (by norm_num) hr.1),
      h.ori_e hr.1]
  exact h.rad_e hr

/-! ## Regularity -/

theorem contDiff_scaleLog (c : Ch) : ContDiff ℝ ∞ (scaleLog c) :=
  contDiff_const.mul (contDiff_apply ℝ ℝ _)

theorem contDiff_frame (c : Ch) : ContDiff ℝ ∞ (frame c) :=
  (contDiff_scaleLog c).neg.exp.smul
    (contDiff_iff_contDiffAt.mpr fun _ =>
      (contDiff_place c).contDiffAt.jacmat (by simp))

variable {ι : Type*} {L : Filter ι} {n : ℕ∞ω} {gg : ι → Fabric}

theorem tendsCAt_met (h : TendsCAt n L gg g x) :
    TendsCAt n L (fun i => met (gg i)) (met g) x :=
  h.andThen EAlg.mat.contDiff.contDiffAt.tendsCAt

private theorem cd_pull :
    ContDiff ℝ n (fun z : Mat 4 4 × Mat 4 4 => pull z.1 z.2) :=
  (contDiff_snd.matrix_transpose.matrix_mul contDiff_fst).matrix_mul contDiff_snd

theorem tendsCAt_back (hn : n ≤ ∞) (h : TendsCAt n L gg g (place c x)) :
    TendsCAt n L (fun i => back c (gg i)) (back c g) x := by
  have h₁ := ((contDiff_place c).of_le hn).contDiffAt.tendsCAt.andThen (tendsCAt_met h)
  have h₂ := h₁.prodMk (((contDiff_frame c).of_le hn).contDiffAt.tendsCAt)
  exact h₂.andThen cd_pull.contDiffAt.tendsCAt

theorem tendsCOn_back (hn : n ≤ ∞) (h : TendsCOn n L gg g X) (c : Ch) :
    TendsCOn n L (fun i => back c (gg i)) (back c g) univ :=
  fun _ _ => tendsCAt_back hn (h _ (place_ne _ _))

theorem contDiffAt_met (h : ContDiffAt ℝ n g x) : ContDiffAt ℝ n (met g) x :=
  EAlg.mat.contDiff.contDiffAt.comp x h

theorem contDiffAt_back (hn : n ≤ ∞) (h : ContDiffAt ℝ n g (place c x)) :
    ContDiffAt ℝ n (back c g) x :=
  (tendsCAt_back (L := 𝓝 x) hn h.tendsCAt).contDiffAt

theorem contDiff_back (hn : n ≤ ∞) (h : ContDiffOn ℝ n g X) (c : Ch) :
    ContDiff ℝ n (back c g) :=
  contDiff_iff_contDiffAt.mpr fun _ =>
    contDiffAt_back hn (h.contDiffAt (isOpen_X.mem_nhds (place_ne _ _)))

/-! ## Stability

In fixed period, Base is uniform over a compact representative set. The
Uniform version doesn't require a period on the nearby test itself.
-/

theorem tendsto_ori_met {y : ι → V 4} (hs : Sliced (met g (place c x)))
    (hm : Tendsto (fun i => met (gg i) (place c (y i))) L (𝓝 (met g (place c x))))
    (hy : Tendsto y L (𝓝 x)) :
    Tendsto (fun i => ori c (gg i) (y i)) L (𝓝 (ori c g x)) :=
  (hm.cone_ofSlice hs (.of_forall fun _ => met_symm _ _)).cone_pull
    (((contDiff_frame c).continuous.tendsto _).comp hy) hs.good (frame_det _ _)

theorem tendsto_ori {y : ι → V 4} (hs : Sliced (met g (place c x)))
    (h : Tendsto (fun i => gg i (place c (y i))) L (𝓝 (g (place c x))))
    (hy : Tendsto y L (𝓝 x)) :
    Tendsto (fun i => ori c (gg i) (y i)) L (𝓝 (ori c g x)) := by
  have hm : Tendsto (fun i => met (gg i) (place c (y i))) L (𝓝 (met g (place c x))) :=
    (EAlg.mat.continuous.tendsto _).comp h
  exact tendsto_ori_met hs hm hy

variable {p : ℕ}

private theorem ev_int {P : ι → ℤ → Prop} (h : ∀ k : ι → ℤ, ∀ᶠ i in L, P i (k i)) :
    ∀ᶠ i in L, ∀ k, P i k := by
  classical
  filter_upwards [h (fun i => Classical.epsilon fun k => ¬P i k)] with i hi k
  by_contra hn
  exact (Classical.epsilon_spec (p := fun k => ¬ P i k) ⟨k, hn⟩) hi

theorem ori_shift (c : Ch) (g : Fabric) (x : V 4) (a : ℝ) :
    ori c g (x + tx a 0) = ori c (fun y => g (exp (c.sgn * a) • y)) x := by
  rw [ori, place_shift, frame_shift]
  rfl

theorem ori_recenter (c : Ch) (g : Fabric) (x : V 4) (k : ℤ) :
    ori c (fun y => g (dy k y)) x = ori c g (x + tx (c.sgn * shift k) 0) := by
  rw [ori_shift, show c.sgn * (c.sgn * shift k) = shift k by cases c <;> simp, exp_shift]
  rfl

theorem Base.recenter (h : Base g) (k : ℤ) : Base (fun y => g (dy k y)) := by
  constructor
  · intro x hx
    exact h.good (dy k x) (by simpa using hx)
  · intro x hx
    rw [ori_recenter]
    exact h.tau _ (by simpa [sp_add])
  · intro x hx
    rw [ori_recenter]
    exact h.t _ (by simpa [sp_add])
  · intro x hx
    rw [ori_recenter]
    have he := h.rear (x + tx (Ch.e.sgn * shift k) 0) (by simpa [sp_add])
    rwa [sp_add, sp_tx, add_zero] at he

private theorem strip (c : Ch) (t : ℝ) (hp : 0 < p) :
    ∃ k : ℤ, t - c.sgn * shift (k * p) ∈ Icc 0 (0 + shift p) := by
  obtain ⟨k, hk⟩ :=
    (existsUnique_add_zsmul_mem_Ico (shift_pos (Int.natCast_pos.mpr hp)) t 0).exists
  suffices ∃ j : ℤ, -(c.sgn * shift (j * p)) = k • shift p by
    obtain ⟨j, hj⟩ := this
    exact ⟨j, by rw [sub_eq_add_neg, hj]; exact Ico_subset_Icc_self hk⟩
  cases c
  · exact ⟨k, by simp [shift_mul]⟩
  · exact ⟨-k, by simp [shift_mul]⟩
  · exact ⟨-k, by simp [shift_mul]⟩

private def Returns (gg : ι → Fabric) (L : Filter ι) (p : ℕ) : Prop :=
  ∀ k : ι → ℤ, ∃ g, Base g ∧ ∀ x ∈ X,
    Tendsto (fun z => met (gg z.1) (dy (k z.1 * p) z.2)) (L ×ˢ 𝓝 x) (𝓝 (met g x))

private theorem Returns.good (ht : Returns gg L p) (hp : 0 < p) :
    ∀ᶠ i in L, Good (gg i) := by
  have hall : ∀ᶠ i in L, ∀ k : ℤ, ∀ x ∈ band 0 (0 + shift p),
      Sliced (met (gg i) (dy (k * p) x)) := by
    refine ev_int fun k => ?_
    obtain ⟨g, hg, h⟩ := ht k
    apply (isCompact_band ..).eventually_forall_within
    intro x hx
    refine ((h x hx.1).eventually_sliced (hg.good x hx.1)
      (.of_forall fun _ => met_symm _ _)).filter_mono
      (Filter.prod_mono le_rfl nhdsWithin_le_nhds)
  filter_upwards [hall] with i hi x hx
  obtain ⟨m, hm⟩ := exists_dy_mem_band hx 0 (Int.natCast_pos.mpr hp)
  simpa only [neg_mul, dy_neg_dy] using hi (-m) _ hm

private theorem Returns.temporal (ht : Returns gg L p) (hp : 0 < p)
    {K : Set (V 3)} (hK : IsCompact K) {ξ : V 3 → V 4} (hξ : Continuous ξ)
    (test : ∀ g, Base g → ∀ x, sp x ∈ K → (ori c g x).temporal (ξ (sp x))) :
    ∀ᶠ i in L, ∀ x, sp x ∈ K → (ori c (gg i) x).temporal (ξ (sp x)) := by
  let R := (txCLE 3) '' (Icc 0 (0 + shift p) ×ˢ K)
  have hR : IsCompact R := (isCompact_Icc.prod hK).image (txCLE 3).continuous
  have hall : ∀ᶠ i in L, ∀ k : ℤ, ∀ x ∈ R,
      (ori c (fun y => gg i (dy (k * p) y)) x).temporal (ξ (sp x)) := by
    refine ev_int fun k => ?_
    obtain ⟨g, hg, h⟩ := ht k
    apply hR.eventually_forall_within
    intro x hx
    have hx' : sp x ∈ K := by
      obtain ⟨⟨t, y⟩, hy, rfl⟩ := hx
      show sp (tx t y) ∈ K
      rw [sp_tx]
      exact hy.2
    have hy : Tendsto Prod.snd (L ×ˢ 𝓝[R] x) (𝓝 x) :=
      tendsto_snd.mono_right nhdsWithin_le_nhds
    have hm := (h _ (place_ne c x)).comp (tendsto_fst.prodMk
        (((contDiff_place c).continuous.tendsto _).comp hy))
    have ho := tendsto_ori_met (gg := fun (z : ι × V 4) y => gg z.1 (dy (k z.1 * p) y))
      (y := Prod.snd) (L := L ×ˢ 𝓝[R] x)
      (hg.good _ (place_ne c x)) hm hy
    exact (ho.prodMk_nhds (((hξ.comp (spCLM 3).continuous).tendsto _).comp hy))
      (Cone.isOpen_temporal.mem_nhds (test g hg x hx'))
  filter_upwards [hall] with i hi x hx
  obtain ⟨m, hm⟩ := strip c (x 0) hp
  have ha := hi m (tx _ (sp x)) ⟨(_, _), ⟨hm, hx⟩, rfl⟩
  rwa [ori_recenter, sp_tx, ← tx_add, sub_add_cancel, add_zero, tx_sp] at ha

private theorem Returns.stable (ht : Returns gg L p) (hp : 0 < p) :
    ∀ᶠ i in L, Base (gg i) := by
  have hK (a b : ℝ) : IsCompact {y : V 3 | rad y ∈ Icc a b} :=
    (isCompact_rad_le b).of_isClosed_subset
      (isClosed_Icc.preimage continuous_rad) (fun _ hy => hy.2)
  have hξ : Continuous (fun y : V 3 => tx 0 y) :=
    (txCLE 3).continuous.comp (continuous_const.prodMk continuous_id)
  filter_upwards [ht.good hp,
    ht.temporal hp (isCompact_rad_le _) continuous_const (fun _ h => h.tau),
    ht.temporal hp (hK _ _) continuous_const (fun _ h => h.t),
    ht.temporal hp (hK _ _) hξ (fun _ h => h.rear)] with i h0 h1 h2 h3
  exact ⟨h0, h1, h2, h3⟩

/-- Stability with recentering. The limits need not be periodic. -/
theorem stable_base_met (hp : 0 < p)
    (ht : ∀ k : ι → ℤ, ∃ g, Base g ∧
      TendsCOn n L (fun i x => met (gg i) (dy (k i * p) x)) (met g) X) :
    ∀ᶠ i in L, Base (gg i) := by
  refine Returns.stable ?_ hp
  intro k
  obtain ⟨g, hg, h⟩ := ht k
  exact ⟨g, hg, fun x hx => (h x hx).tendsto⟩

theorem stable_base (hp : 0 < p)
    (ht : ∀ k : ι → ℤ, ∃ g, Base g ∧
      TendsCOn n L (fun i x => gg i (dy (k i * p) x)) g X) :
    ∀ᶠ i in L, Base (gg i) := by
  refine stable_base_met (n := n) hp (fun k => ?_)
  obtain ⟨g, hg, h⟩ := ht k
  exact ⟨g, hg, fun x hx => tendsCAt_met (h x hx)⟩

theorem Base.stable (h : Base g) (hp : 0 < p)
    (ht : ∀ k : ι → ℤ, TendsCOn n L (fun i x => gg i (dy (k i * p) x)) g X) :
    ∀ᶠ i in L, Base (gg i) :=
  stable_base hp fun k => ⟨g, h, ht k⟩

theorem Base.stable_echo (h : Base g) (hp : 0 < p)
    (ht : TendsCOn n L gg g X) (he' : ∀ᶠ i in L, Echo p (gg i)) :
    ∀ᶠ i in L, Base (gg i) := by
  refine h.stable (n := n) hp fun k x hx => (ht x hx).congr ?_ .rfl
  filter_upwards [tendsto_fst.eventually he'] with z hz
  exact (hz.int_mul _ _).symm

private abbrev plus (g : Fabric) (u : EAlg.Ten ℝ) : Fabric :=
  fun x => g x + u

private theorem plus_base (hp : 0 < p) (he : Echo p g)
    (hc : ContinuousOn g X) (hg : Base g) :
    ∀ᶠ u in 𝓝 0, Base (plus g u) := by
  refine Returns.stable ?_ hp
  intro k
  refine ⟨g, hg, ?_⟩
  intro x hx
  simp only [met, plus, he.int_mul]
  have ha := (hc.continuousAt (isOpen_X.mem_nhds hx)).tendsto
  have hb : Tendsto Prod.fst (𝓝 (0 : EAlg.Ten ℝ) ×ˢ 𝓝 x) (𝓝 0) := tendsto_fst
  simpa only [Function.comp_def, add_zero] using
    (EAlg.mat.continuous.tendsto _).comp ((ha.comp tendsto_snd).add hb)

theorem Base.uniform (h : Base g) (hp : 0 < p) (he : Echo p g) (hc : ContinuousOn g X) :
    ∃ ε > (0 : ℝ), ∀ f : Fabric, (∀ x ∈ X, dist (f x) (g x) < ε) → Base f := by
  obtain ⟨ε, hε, hu⟩ := Metric.eventually_nhds_iff.mp (plus_base hp he hc h)
  refine ⟨ε, hε, ?_⟩
  intro f hf
  let F := fun x => plus g (f x - g x)
  have hF (x) (hx : x ∈ X) : Base (F x) :=
    hu (by simpa [dist_eq_norm_sub] using hf x hx)
  have e (x) : met f x = met (F x) x := by
    simp [met, F]
  have e' (c x) : ori c f x = ori c (F (place c x)) x := by
    rw [ori, ori, e]
  constructor
  · intro x hx
    rw [e]
    exact (hF x hx).good _ hx
  · intro x hx
    rw [e']
    exact (hF _ (place_ne _ _)).tau _ hx
  · intro x hx
    rw [e']
    exact (hF _ (place_ne _ _)).t _ hx
  · intro x hx
    rw [e']
    exact (hF _ (place_ne _ _)).rear _ hx

end Bands

/-! ## Ray passage -/

open Bichar hiding shift

/-- Conformal change of coordinates from chamber to Cartesian. -/
def atlas (c : Ch) : Change :=
  ⟨place c, fun x => exp (-(scaleLog c x)), 1⟩

/-- Correction in chamber coordinates, with macro metric b. -/
def backCorr (c : Ch) (b g : Fabric) (d : Corr) : Corr :=
  (atlas c).backCorr (met b) (met g) d

/-- Chart time temporal (on Cartesian rays). -/
def face (c : Ch) (g : Fabric) : Set (V 4) :=
  {x | (ori c g x).temporal (Pi.single 0 1)}

/-- Physical C² regularity and slice condition. -/
def Live (g : Fabric) : Prop := ∀ x ∈ X, Regular (met g) x

variable {g b : Fabric} {c : Ch} {x : V 4}

theorem atlas_frame (c : Ch) : (atlas c).frame = frame c := rfl
theorem atlas_metric (c : Ch) (g : Fabric) : (atlas c).metric (met g) = back c g := rfl

theorem Good.live (h : Good g) (hc : ContDiffOn ℝ 2 g X) : Live g :=
  fun _ hx => ⟨contDiffAt_met (hc.contDiffAt (isOpen_X.mem_nhds hx)),
    (isOpen_X.eventually_mem hx).mono h⟩

theorem Live.good (h : Live g) : Good g :=
  fun x hx => (h x hx).sliced_near.self_of_nhds

theorem Live.face_open (h : Live g) (c : Ch) : IsOpen (face c g) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have he := h _ (place_ne c x)
  have ht : Tendsto (ori c g) (𝓝 x) (𝓝 (ori c g x)) :=
    tendsto_ori_met (gg := fun _ => g) (h.good _ (place_ne c x))
      (he.cd.continuousAt.tendsto.comp ((contDiff_place c).continuous.tendsto _))
      tendsto_id
  exact (ht.prodMk_nhds (tendsto_const_nhds (x := Pi.single 0 1)))
    (Cone.isOpen_temporal.mem_nhds hx)

theorem Base.face_i (h : Base g) (hx : rad (sp x) ≤ 0.14) : x ∈ face .i g := h.tau _ hx

theorem Base.face_e (h : Base g) (hx : 0.112 ≤ rad (sp x)) : x ∈ face .e g :=
  h.temporal_e hx

theorem Base.face_d (h : Base g) (hx : rad (sp x) ≤ diskRadius 0.112) : x ∈ face .d g :=
  h.temporal_d hx

theorem atlas_cd_w (c : Ch) : ContDiff ℝ ∞ (atlas c).w :=
  (contDiff_scaleLog _).neg.exp

theorem atlas_ready (h : Regular (met g) (place c x)) (hx : x ∈ face c g) :
    (atlas c).Ready (met g) x := by
  have hs := h.sliced_near.self_of_nhds
  have hc : (ori c g x).Good := Cone.pull_good_iff.mpr ⟨hs.good, frame_det _ _⟩
  refine ⟨h, ((contDiff_place _).of_le (by decide)).contDiffAt,
    ((atlas_cd_w _).of_le (by decide)).contDiffAt, exp_pos _, one_pow _,
    hc.sliced hx, ?_⟩
  obtain ⟨v, hv⟩ := hc.exists_time
  refine ⟨v, (hc.slice_eq hx).symm ▸ hv, ?_⟩
  change 0 < 1 * (jacmat (place c) x *ᵥ v) 0
  rw [one_mul, jacmat_mulVec]
  exact ((time_ori ..).mp hv).2

theorem Live.ready (h : Live g) (x) (hx : x ∈ face c g) :
    (atlas c).Ready (met g) x :=
  atlas_ready (h _ (place_ne _ _)) hx

theorem Live.atlas_at [ChangeAPI] (h : Live g) (x) (hx : x ∈ face c g) :
    (atlas c).At (back c g) (met g) x :=
  (h.ready x hx).toAt

variable {d : Corr}

/-- Chamber correction after recentering; right hand side echo dilation. -/
theorem backCorr_shift (c : Ch) (b g : Fabric) (d : Corr) (a : ℝ) :
    (backCorr c b g d).shift a =
      backCorr c (fun x => b (exp (c.sgn * a) • x)) (fun x => g (exp (c.sgn * a) • x))
        ⟨fun x => d.fwd (exp (c.sgn * a) • x), fun x => d.bwd (exp (c.sgn * a) • x)⟩ := by
  have hf : (atlas c).f = place c := rfl
  unfold Corr.shift Bichar.shift
  simp only [backCorr, Change.backCorr, Change.ofFrame,
    Change.toFrame, hf, place_shift, atlas_frame, frame_shift, atlas_metric, back_shift, met]

theorem backCorr_period (c : Ch) {p : ℕ} (hb : Echo p b) (hg : Echo p g)
    (hf : Echo p d.fwd) (hk : Echo p d.bwd) :
    (backCorr c b g d).shift (shift p) = backCorr c b g d := by
  have he {A : Type} {f : V 4 → A} (h : Echo p f) :
      (fun x => f (exp (c.sgn * shift p) • x)) = f := by
    funext x
    cases c <;> simp only [Ch.sgn, neg_mul, one_mul, ← shift_neg, exp_shift]
    · exact h.neg x
    · exact h x
    · exact h x
  rw [backCorr_shift, he hb, he hg, he hf, he hk]

theorem regular_backCorr [ChangeAPI] {k : ℕ∞ω} (hk : k ≤ ∞)
    (hb : Live b) (hg : Live g)
    (cb : ContDiffOn ℝ k b X) (cg : ContDiffOn ℝ k g X)
    (hx : x ∈ face c b) (hx' : x ∈ face c g)
    (hd : d.Regular k (place c x)) :
    (backCorr c b g d).Regular k x := by
  have hk' : k + 1 ≤ ∞ := calc
    _ ≤ ∞ + 1 := add_le_add_left hk 1
    _ = _ := by simp
  refine (hg.ready x hx').backCorr_regular (hb.ready x hx) ?_ hd
  refine .of_forall fun y => ⟨((contDiff_place _).of_le hk').contDiffAt,
    ((atlas_cd_w _).of_le hk).contDiffAt,
    contDiffAt_met (cg.contDiffAt (isOpen_X.mem_nhds (place_ne c y))),
    contDiffAt_met (cb.contDiffAt (isOpen_X.mem_nhds (place_ne c y)))⟩

/-! ## Weak comparison -/

variable {ι : Type} {L : Filter ι} {gg bb : ι → Fabric} {dd : ι → Corr}

theorem tendsCOn_met {k : ℕ∞ω} {U : Set (V 4)} (h : TendsCOn k L gg g U) :
    TendsCOn k L (fun i => met (gg i)) (met g) U :=
  fun x hx => tendsCAt_met (h x hx)

private theorem regular_at (hs : Sliced (met g x)) (hc : ContDiffAt ℝ 2 (met g) x) :
    Regular (met g) x :=
  ⟨hc, hc.continuousAt.tendsto.eventually_sliced hs (.of_forall (met_symm _))⟩

theorem baseLimit_met (hg : Good g) (ht : TendsCOn 2 L gg g X) :
    BaseLimit L (fun i => met (gg i)) (met g) X := by
  have hm := tendsCOn_met ht
  refine ⟨isOpen_X, (hg.live ht.contDiffOn), ?_, hm.of_le (by decide)⟩
  intro x hx
  filter_upwards [(hm x hx).eventually_contDiffAt le_rfl (by decide),
      (hm x hx).tendsto.eventually_sliced (hg x hx)
        (.of_forall fun _ => met_symm _ _)] with y hy hs
  exact regular_at hs hy

theorem lite_back [ChangeAPI] (h : Lite L (fun i => met (gg i)) (met g) X) (c : Ch) :
    Lite L (fun i => back c (gg i)) (back c g) (face c g) := by
  have hl : Live g := h.regular
  exact h.changeLite (C := atlas c) (Ci := fun _ => atlas c)
    (hl.face_open c) (fun x _ => place_ne c x) hl.ready
    (fun x hx => (hl.ready x hx).fixed)

theorem weak_back [ChangeAPI]
    (h : Weak L (fun i => met (gg i)) dd (met g) X) (hb : TendsCOn 2 L bb g X) (c : Ch) :
    Weak L (fun i => back c (gg i))
      (fun i => backCorr c (bb i) (gg i) (dd i)) (back c g) (face c g) := by
  have hl : Live g := h.regular
  exact h.changeWeak (C := atlas c) (Ci := fun _ => atlas c)
    (hl.face_open c) (fun x _ => place_ne c x) hl.ready
    (fun x hx => (hl.ready x hx).fixed) (baseLimit_met hl.good hb)
    ((tendsCOn_met hb).of_le (by decide))

theorem plus_back [ChangeAPI]
    (h : Plus L (fun i => met (gg i)) dd (met g) X) (hb : TendsCOn 2 L bb g X) (c : Ch) :
    Plus L (fun i => back c (gg i))
      (fun i => backCorr c (bb i) (gg i) (dd i)) (back c g) (face c g) := by
  have hl : Live g := h.regular
  exact h.changePlus (C := atlas c) (Ci := fun _ => atlas c)
    (hl.face_open c) (fun x _ => place_ne c x) hl.ready
    (fun x hx => (hl.ready x hx).fixed) (baseLimit_met hl.good hb)
    ((tendsCOn_met hb).of_le (by decide))

/-! ## Inner rays

In the interior of the shrinking chamber changes on time slices are exact
Cartesian dilation. We record the particularly simple ray relation there,
including the converse for images of arbitrary tubes.
-/

def qTime (s : ℝ) : ℝ := -exp (-s)

theorem qTime_strictMono : StrictMono qTime :=
  fun _ _ h => neg_lt_neg (exp_lt_exp.mpr (neg_lt_neg h))

def resize (s : ℝ) (e : Phase) : Phase :=
  (exp (-s) • e.1, exp s • e.2)

def inside : Set (V 4) := {x | rad (sp x) < radiusAt (-1 / 2)}

variable {s t : ℝ} {e : Phase} {U : Set (V 4)}

theorem inside_117 (hx : rad (sp x) ≤ 0.117) : x ∈ inside := by
  suffices h : (0.117 : ℝ) < radiusAt (-1 / 2) from hx.trans_lt h
  unfold radiusAt rim
  linarith only [Real.add_one_le_exp (-1 / 2 / 100)]

theorem inside_14 (hx : x ∈ inside) : rad (sp x) ≤ 0.14 :=
  (le_of_lt (show rad (sp x) < radiusAt (-1 / 2) from hx)).trans
    (le_trans (radiusAt_strictMono.monotone (by norm_num)) radiusAt_upper.le)

theorem inside_place (hx : x ∈ inside) :
    ofI x = tx (qTime (x 0)) (exp (-(x 0)) • sp x) := by
  change rad (sp x) < radiusAt (-1 / 2) at hx
  rw [ofI_left hx.le, ← tx_smul, mul_neg_one]
  rfl

theorem inside_open : IsOpen inside :=
  isOpen_Iio.preimage (continuous_rad.comp (spCLM 3).continuous)

private theorem line_deriv (x v : V 4) :
    HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
  simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x

theorem inside_dilation (hx : x ∈ inside) :
    (atlas .i).Dilation x (exp (-(x 0))) := by
  refine ⟨exp_pos _, rfl, ?_⟩
  intro v
  change jacmat ofI x *ᵥ tx 0 v = _
  rw [jacmat_mulVec]
  let f := fun t : ℝ => x + t • tx 0 v
  have hf : HasDerivAt f (tx 0 v) 0 := line_deriv x _
  have hf0 : f 0 = x := by simp [f]
  have hd := (contDiff_ofI.differentiable (by simp) (f 0)).hasFDerivAt.comp_hasDerivAt _ hf
  rw [hf0] at hd
  refine hd.unique ((line_deriv (ofI x) _).congr_of_eventuallyEq ?_)
  filter_upwards [hf.continuousAt (inside_open.mem_nhds (hf0.symm ▸ hx))] with t ht
  change ofI (f t) = _
  rw [inside_place hx, inside_place ht, ← tx_smul, ← tx_add]
  simp [f, sp_add, sp_smul, smul_add, smul_comm t]

theorem jac_place_time (c : Ch) (x : V 4) (a : ℝ) :
    jacmat (place c) x *ᵥ tx a 0 = (c.sgn * a) • place c x := by
  let f := fun t : ℝ => x + t • tx a 0
  have hf : HasDerivAt f (tx a 0) 0 := line_deriv x _
  have hd := ((contDiff_place c).differentiable (by simp) (f 0)).hasFDerivAt.comp_hasDerivAt _ hf
  rw [show f 0 = x by simp [f]] at hd
  rw [jacmat_mulVec]
  apply hd.unique
  have he := (((hasDerivAt_id' (0 : ℝ)).mul_const a).const_mul c.sgn).exp.smul_const (place c x)
  have eq : place c ∘ f = fun t => exp (c.sgn * (t * a)) • place c x := by
    funext t
    simp only [Function.comp_apply, f, ← tx_smul, smul_zero]
    exact place_shift ..
  rw [eq]
  simpa using he

theorem inside_frame (hx : x ∈ inside) (z : V 4) :
    frame .i x *ᵥ z = tx (z 0) (sp z - z 0 • sp x) := by
  have hjac : jacmat (place .i) x *ᵥ tx 0 (sp z) = _ := (inside_dilation hx).jac _
  conv_lhs =>
    rw [show z = tx (z 0) 0 + tx 0 (sp z) by simp [← tx_add]]
  rw [frame, Matrix.smul_mulVec, Matrix.mulVec_add, jac_place_time, hjac]
  simp only [scaleLog, Ch.sgn, place, inside_place hx, qTime, smul_add, ← tx_smul,
    ← tx_add]
  simp only [neg_mul, one_mul, neg_neg, add_zero, mul_neg]
  rw [mul_left_comm _ (z 0), smul_comm _ (-(z 0))]
  simp only [smul_smul, ← exp_add, add_neg_cancel, exp_zero, one_smul, mul_one]
  rw [neg_smul, add_comm, sub_eq_add_neg]

theorem inside_time (hx : x ∈ inside) : (atlas .i).time x = qTime (x 0) := by
  change ofI x 0 = _
  rw [inside_place hx, tx_zero]

private theorem start {M : Met} (h : Through M U s e t) : tx s e.1 ∈ U := by
  have hs := h.mem s left_mem_uIcc
  unfold ray at hs
  rw [Evolution.flow_self] at hs
  exact hs

variable [ChangeAPI]

theorem inside_at (h : Live g) (hx : x ∈ inside) :
    (atlas .i).At (gi g) (met g) x :=
  h.atlas_at _ (h.good.temporal_i hx)

theorem inside_phase (h : Live g) (he : tx s e.1 ∈ inside) :
    (atlas .i).phase (gi g) s e = resize s e := by
  rw [Change.phase, (inside_at h he).push_dilation (inside_dilation he)]
  change (sp (ofI _), _) = _
  rw [sp_ofI, tx_zero, sp_tx, exp_neg, inv_inv, resize, exp_neg]

theorem ray_resize (h : Live g) (hU : U ⊆ inside) (ht : Through (gi g) U s e t) :
    ray (met g) (qTime s) (resize s e) (qTime t) = resize t (ray (gi g) s e t) := by
  have h0 := hU (start ht)
  have h1 := hU (ht.mem _ right_mem_uIcc)
  have hr := ht.ray_map (fun _ hx => inside_at h (hU hx))
  rwa [inside_time h0, inside_time h1, tx_zero, tx_zero,
    inside_phase h h0, inside_phase h h1] at hr

omit [ChangeAPI] in
private theorem resize_mem (hU : U ⊆ inside)
    (hm : tx (qTime s) (resize s e).1 ∈ ofI '' U) : tx s e.1 ∈ U := by
  obtain ⟨x, hx, he⟩ := hm
  rw [inside_place (hU hx)] at he
  have hs : x 0 = s :=
    qTime_strictMono.injective (by simpa using congrFun he 0)
  subst s
  have hp : sp x = e.1 := by
    simpa [resize, smul_right_inj (exp_pos _).ne'] using congrArg sp he
  rwa [← hp, tx_sp]

private abbrev invI : Change := (atlas .i).inverse toI

omit [ChangeAPI] in
private theorem invI_time (hU : U ⊆ inside) (hx : x ∈ ofI '' U) (he : x 0 = qTime s) :
    invI.time x = s := by
  obtain ⟨y, hy, rfl⟩ := hx
  change toI (ofI y) 0 = _
  rw [toI_ofI]
  rw [inside_place (hU hy), tx_zero] at he
  exact qTime_strictMono.injective he

omit [ChangeAPI] in
private theorem diff_toI (x : V 4) : ContDiffAt ℝ 2 toI (ofI x) :=
  (contDiffAt_toI (ofI_mem x)).of_le (by decide)

private theorem invI_at (h : Live g) (hU : U ⊆ inside) (x) (hx : x ∈ ofI '' U) :
    invI.At (met g) (gi g) x := by
  obtain ⟨y, hy, rfl⟩ := hx
  exact (inside_at h (hU hy)).inverse (diff_toI y) (.of_forall toI_ofI)

private theorem invI_phase (h : Live g) (he : tx s e.1 ∈ inside) :
    invI.phase (met g) (qTime s) (resize s e) = e := by
  have ha := inside_at h he
  rw [← inside_phase h he, ← show (atlas .i).time (tx s e.1) = _ from
    (inside_time he).trans (congrArg qTime (tx_zero ..))]
  have hb := ha.push_inverse (diff_toI _) (.of_forall toI_ofI)
  change invI.push _ _ = _ at hb
  simp only [Change.phase, Change.time, tx_sp, hb, ha.back_push]
  change (sp (toI (ofI _)), _) = _
  rw [toI_ofI, sp_tx]

theorem through_resize (h : Live g) (hU : U ⊆ inside) :
    Through (met g) (ofI '' U) (qTime s) (resize s e) (qTime t) ↔
      Through (gi g) U s e t := by
  constructor
  · intro ht
    have h0 := start ht
    have h1 := ht.mem _ right_mem_uIcc
    have hU' : invI.f '' (ofI '' U) = U := by
      rw [← image_comp, show invI.f ∘ ofI = id from funext toI_ofI, image_id]
    have hr := ht.map (invI_at h hU)
    rwa [hU', invI_time hU h0 (tx_zero ..), invI_time hU h1 (tx_zero ..),
      invI_phase h (hU (resize_mem hU h0))] at hr
  · intro ht
    have h0 := hU (start ht)
    have h1 := hU (ht.mem _ right_mem_uIcc)
    have hr := ht.map (fun _ hx => inside_at h (hU hx))
    rwa [inside_time h0, inside_time h1, tx_zero, tx_zero, inside_phase h h0] at hr

theorem mult_resize (h : Live g) (hU : U ⊆ inside) (ht : Through (gi g) U s e t) :
    mult (met g) (qTime s) (resize s e) (qTime t) = exp (s - t) * mult (gi g) s e t := by
  rw [mult, mult, ray_resize h hU ht, exp_sub]
  simp only [resize, rad_smul, abs_of_pos (exp_pos _), div_mul_div_comm]

theorem pRay_resize (h : Live g) (hU : U ⊆ inside) (ht : Through (gi g) U s e t) :
    pRay (met g) (qTime s) (resize s e) (qTime t) =
      (exp (-t) • (pRay (gi g) s e t).1, (pRay (gi g) s e t).2) := by
  rw [pRay, ray_resize h hU ht]
  simp only [pRay, normed, rescale, resize, rad_smul, abs_of_pos (exp_pos _),
    smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ (exp_pos _).ne', mul_one]

theorem inside_corr (hb : Live b) (hg : Live g) (hx : x ∈ inside)
    (hd : d.Fiber (ofI x)) :
    (backCorr .i b g d).fwd x = d.fwd (ofI x) ∧ (backCorr .i b g d).bwd x = d.bwd (ofI x) :=
  (hg.ready x (hg.good.temporal_i hx)).backCorr_dilation
    (hb.ready x (hb.good.temporal_i hx)) hd (inside_dilation hx)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl
