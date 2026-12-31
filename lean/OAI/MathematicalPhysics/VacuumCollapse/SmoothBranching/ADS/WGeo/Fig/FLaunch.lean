module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Fig.FCurve
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Focus
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.LaunchFig
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.PufferOK
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.PrismGaugeAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price

/-!
# The launch signal in the yard gauge

Here we don't use late brightness: instead we need predictable
curvature through a launch window. Again only first variation
contributes. In particular the `sweep` term of the launch fit drops out.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Fig

set_option autoImplicit false

public section

noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

section
open _root_.Filter Cal Ext.EE Ultra Wave Wave.WStable
open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise
sb_fix_matrix

variable [GeoCurveTheory] [Theory] [ConformalAPI]

section

omit [GeoCurveTheory] [Theory] [ConformalAPI] in
private theorem cd_z : ContDiff ℝ ∞ defZ :=
  ((sph.contDiff_factor _).comp contDiff_sp).sub contDiff_const

omit [Theory] [ConformalAPI] in
private theorem pure {k : Rep} {x} (F : ℝ → Rep)
    (hs : SmoothNear (Function.uncurry F) (0, x)) (hz : F 0 =ᶠ[𝓝 x] bg)
    (hd : (fun y => deriv (fun t => F t y) 0) =ᶠ[𝓝 x] k)
    (hw : ∀ᶠ t in 𝓝 0, Coord.weyl (F t) x = 0) :
    niceM k x ∧ Spot.linWeyl bg k x = 0 := by
  obtain ⟨h,q⟩ := vary hs hz hd
  refine ⟨h, q.unique ?_⟩
  exact (hasDerivAt_const _ 0).congr_of_eventuallyEq hw

/-- A compact gauge variation vanishing in a wall collar emits no
linearized Weyl. -/
theorem sweep_lin {X : V 4 → V 4} (s : ContDiff ℝ ∞ X)
    {r : ℝ} (hr : 0 < r) (hc : ∀ x, defZ x ≤ r → X x = 0) (x : V 4) :
    niceM (sweep X) x ∧ Spot.linWeyl bg (sweep X) x = 0 := by
  have cg : ContDiff ℝ ∞ bg :=
    contDiff_iff_contDiffAt.mpr fun y => (GeoCurveTheory.bg_metric y).contDiffAt
  let f (t : ℝ) (y) := y + t • X y
  have f0 : f 0 = id := funext fun _ => by simp [f]
  let a t y := defZ y / defZ (f t y)
  by_cases hx : defZ x = 0
  · refine pure (fun _ => bg) (Eventually.of_forall fun _ =>
      (cg.comp contDiff_snd).contDiffAt) (.refl ..) ?_
      (Eventually.of_forall fun _ => GeoCurveTheory.bg_weyl x)
    have h : ∀ᶠ y in 𝓝 x, X y = 0 :=
      (cd_z.continuous.continuousAt.eventually (gt_mem_nhds (hx ▸ hr))).mono
        fun y hy => hc y (le_of_lt hy)
    filter_upwards [eventually_eventually_nhds.mpr h] with y hy
    change deriv (fun _ : ℝ => bg y) 0 =
      deriv (fun t => wear (f t) (a t) bg y) 0
    have e (t : ℝ) :
        wear (f t) (a t) bg y = (defZ y / defZ y)^2 • bg y := by
      have eq : f t =ᶠ[𝓝 y] id :=
        hy.mono fun z hz => by simp [f, hz]
      have j : jacmat (f t) y = 1 := by
        rw [← jacmat_id (z := y)]
        simp only [jacmat, pd, eq.fderiv_eq]
      rw [wear, j, pull_one]
      simp only [a, eq.self_of_nhds, id_eq]
    simp only [e, deriv_const']
  have cf : ContDiff ℝ ∞ (Function.uncurry f) :=
    contDiff_snd.add (contDiff_fst.smul (s.comp contDiff_snd))
  have cj : ContDiff ℝ ∞ (fun p : ℝ × V 4 => jacmat (f p.1) p.2) :=
    (matCL 4 4).symm.contDiff.comp <|
      ContDiff.fderiv (f := fun p => f p.1)
        (cf.comp (contDiff_fst.fst.prodMk contDiff_snd)) contDiff_snd (by decide)
  have ca : SmoothNear (Function.uncurry a) (0,x) := by
    have q := cd_z.comp cf
    filter_upwards [q.continuous.continuousAt.eventually_ne (x := (0,x)) (y := 0)
      (by simpa [Function.uncurry, f0] using hx)] with p hp
    exact (cd_z.comp contDiff_snd).contDiffAt.div q.contDiffAt hp
  have a0 (y) (hy : defZ y ≠ 0) : a 0 y = 1 := by simp [a, f0, hy]
  refine pure (fun t => wear (f t) (a t) bg) ?_ ?_ (.refl ..) ?_
  · exact ca.mono fun p hp => (hp.pow 2).smul
      ((((cj.matrix_transpose).matrix_mul (cg.comp cf)).matrix_mul cj).contDiffAt)
  · filter_upwards [cd_z.continuous.continuousAt.eventually_ne hx] with y hy
    rw [wear, a0 y hy, f0, jacmat_id, pull_one, one_pow, one_smul, id_eq]
  · have ta : a 0 x ≠ 0 := by rw [a0 x hx]; exact one_ne_zero
    have tj : (jacmat (f 0) x).det ≠ 0 := by rw [f0, jacmat_id]; simp

    have e : ∀ᶠ p in 𝓝 (0,x),
        Coord.weyl (wear (f p.1) (a p.1) bg) p.2 = 0 := by
      filter_upwards [ca.eventually, ca.continuousAt.eventually_ne ta,
        cj.continuous.matrix_det.continuousAt.eventually_ne tj] with p sp ap jp
      refine wear_bg (Eventually.of_forall fun _ =>
        (cf.comp (contDiff_const.prodMk contDiff_id)).contDiffAt) ?_ jp ap
      exact sp.comp (Eventually.of_forall fun _ =>
        (contDiff_const.prodMk contDiff_id).contDiffAt)
    exact (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually e

end

variable [Request] [Design] [SecMetric] [References]

open scoped Real

theorem launch [Moment] {q : Tune} {g : Rep} (h : Echoes q g)
    {x} (hx : Within 0 x) :
    ∃ k, niceM k x ∧ launchFig q x = Spot.linWeyl bg k x ∧
      jnorm 2 (g - bg - √M • k) x ≤ M ^ (0.9 : ℝ) := by
  obtain ⟨X,s,-,hc,-,e⟩ := h.fits
  obtain ⟨sw,no⟩ := sweep_lin s (inv_pos.mpr low_pos) hc x
  obtain ⟨_,hc⟩ := References.free_sum q 1
  have hw := niceM_real.mpr (hc x hx.2).1.var
  have v : niceM (castHue 1 (xray q) + sweep X) x := hw.add sw
  refine ⟨_, v, ?_, (jnorm_mono (by decide : 2 ≤ 100)).trans (e x hx)⟩
  rw [← first v, jet_add hw sw, map_add, first sw, no, add_zero, first hw]
  exact (vary_line hw).deriv

end

/-! ## Yard to past -/

open _root_.Filter Cal Ext.EE Ultra Wave Wave.WStable Canvas
open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise Real
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise
sb_fix_matrix

private theorem bg_flip (x) : Canvas.rev bg x = bg x := by
  simp [Canvas.rev, pull, eta, bg, Matrix.diagonal_mul_diagonal]
  intro i
  split_ifs <;> norm_num

local notation "B" => Budget.base

private theorem cd_flip : ContDiff ℝ ∞ timeFlip := (matCL 4 4 (eta 4)).contDiff

private theorem jet_past {a : Hy ℝ} {x : Hy (V 4)} {g : Hy Rep}
    (h : JetAt B 3 a (g - bg) (timeFlip x)) :
    JetAt B 3 a (Canvas.rev g - bg) x := by
  have j : JetAt B 3 1 (fun y => timeFlip y - timeFlip x) x :=
    (JetAt.comp_add_left (-x)
      ((JetAt.of_near (k := 3) ((cd_flip.of_le (by decide)).contDiffAt) (Near.const 0)).congr_point
        (.of_forall (neg_add_cancel x).symm))).congr
          (.of_forall (Eventually.of_forall fun y => by
            simp only [← sub_eq_neg_add, timeFlip, Matrix.mulVec_sub]))
  let L : Mat 4 4 →ₗ[ℝ] Mat 4 4 :=
    { toFun := fun A => pull A (eta 4)
      map_add' := by simp [pull, mul_add, add_mul]
      map_smul' := by simp [pull] }
  refine ((h.comp_centered j (.const ..)).map L.toContinuousLinearMap).congr ?_
  exact .of_forall (Eventually.of_forall fun y => by
    change _ - _ = L (_ - _)
    rw [map_sub, ← bg_flip y]
    rfl)

variable [Request] [Design] [Scene]

local notation "a" => M ^ (0.44 : ℝ)

theorem tiny : a ≺ 1 := by price []

section
variable [GeoCurveTheory] [Puffer] [PufferOK]

omit [GeoCurveTheory] in
theorem puff_nice (x : Hy (V 4)) : Ev (niceM Puffer.g x) :=
  PufferOK.gloss.mono fun h => niceM_real.mpr (.of_forall fun _ => h.smooth.contDiffAt)

/-- Through the wall; does not require sparse scales. -/
theorem puff_jet {x : Hy (V 4)} (hx : Ev (Puffer.active x)) :
    JetAt B 3 a (Puffer.g - bg) x := by
  refine JetAt.of_bound ?_ (((puff_nice x).and hx).and (PufferOK.small 3) |>.mono fun h =>
    ⟨((niceM_real.mp h.1.1).self_of_nhds.sub (GeoCurveTheory.bg_metric x).contDiffAt).of_le
        (by decide),
     h.2 x h.1.2⟩)
  exact Budget.bound_base.mpr (by price [])

omit [GeoCurveTheory] in
theorem past_nice (x : Hy (V 4)) : Ev (niceM Yard.past x) :=
  PufferOK.gloss.mono fun h => niceM_real.mpr (.of_forall fun _ =>
    ((contDiff_const.matrix_mul (h.smooth.comp cd_flip)).matrix_mul contDiff_const).contDiffAt)

private theorem past_jet {x : Hy (V 4)} (ht : Ev (|x 0| ≤ 20 / m)) (hx : Ev (x ∈ tube)) :
    JetAt B 3 a (Yard.past - bg) x :=
  jet_past (puff_jet ((ht.and hx).mono fun ⟨ht,h⟩ =>
    ⟨by simpa, (neg_nonpos.mpr (pow_pos d_pos _).le).trans
      (by simpa [defZ] using DiskChart.tube_iff.mp h)⟩))

end

private theorem slack {E : Type} [NormedAddCommGroup E] {x : Hy E} (h : Size (a*a) x) :
    Ev (‖x‖ ≤ M ^ (0.8 : ℝ)) :=
  have t : a*a ≺ M ^ (0.8 : ℝ) := by price []
  (h.trans_strict t).lt.mono fun h => (le_abs_self _).trans
    (h.le.trans_eq (abs_of_pos (Real.rpow_pos_of_pos M_pos _)))

variable [Sparse]

private theorem small {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Hy (V 4 → E)} {T} (h : Yard.Small f T) (x : Hy (V 4)) (j : ℕ)
    (hs : Ev (ContDiffAt ℝ ∞ f x)) : JetAt B j a f x := by
  obtain ⟨b,e⟩ := h.bound j
  refine JetAt.of_bound ?_ ((hs.and e).mono fun h =>
    ⟨h.1.of_le (WithTop.coe_le_coe.mpr le_top), h.2 x⟩)
  exact Budget.bound_base.mpr (by price [])

variable [Yard] [YardOK]

private theorem yard_warp (x : Hy (V 4)) : Warp a Yard.psi Yard.scale x where
  tiny := tiny
  nz := .of_forall (Real.rpow_pos_of_pos M_pos _).ne'
  jac := small YardOK.small x _ (YardOK.gauge.mono fun h =>
    h.smooth.contDiffAt.sub contDiffAt_id)
  scale := small YardOK.small_scale x _ (YardOK.gauge.mono fun h =>
    h.smooth_scale.contDiffAt.sub contDiffAt_const)
  diffeo := YardOK.gauge.mono fun h => .of_forall fun _ => h.smooth.contDiffAt
  gain := YardOK.gauge.mono fun h => .of_forall fun _ => h.smooth_scale.contDiffAt

private theorem segment_yard {x : Hy (V 4)}
    (ht : Ev (|x 0| ≤ Yard.reach)) (hz : Ev (0 ≤ defZ x)) :
    Ev (∀ y ∈ segment ℝ (Yard.psi x) x, |y 0| ≤ 20/m ∧ y ∈ tube) := by
  have b := Budget.bound_base.mp (yard_warp x).jac.val
  have h : Ev (‖Yard.psi x - x‖ ≤ 1) := (b.trans_strict tiny).lt.mono fun h =>
    (le_abs_self _).trans (by simpa using h.le)
  have r : Ev (Yard.reach + 1 ≤ 20/m) := .of_forall (by
    intro
    unfold Yard.reach
    have hm := m_lt_M.trans ((M_lt_h.trans h_lt_d).trans d_lt_one)
    rw [div_add_one m_pos.ne']
    exact div_le_div_of_nonneg_right (by linarith only [hm]) m_pos.le)
  filter_upwards [ht,hz,h,r,YardOK.gauge] with i ht hz hb r g y hy
  constructor
  · have ey : dist (y 0) (x 0) ≤ 1 :=
      (dist_le_pi_dist y x 0).trans ((convex_closedBall x 1).segment_subset
        (by rwa [Metric.mem_closedBall,dist_eq_norm]) (Metric.mem_closedBall_self zero_le_one) hy)
    exact (show |y 0| ≤ |x 0| + |y 0 - x 0| by simpa using abs_add_le (x 0) (y 0 - x 0)).trans
      ((add_le_add ht ey).trans r)
  · apply DiskChart.convex_tube.segment_subset _ (DiskChart.tube_iff.mpr hz) hy
    rw [g.ratio] at hz
    exact DiskChart.tube_iff.mpr (nonneg_of_mul_nonneg_right hz (g.scale_pos x))

variable [Puffer] [PufferOK] [YardGate]
variable [GeoCurveTheory] [Theory] [ConformalAPI]

private theorem yard_past {x : Hy (V 4)}
    (ht : Ev (|x 0| ≤ Yard.reach)) (hz : Ev (0 ≤ defZ x)) :
    JetAt B 2 a (Yard.past - bg) x ∧
      Size (a*a) (Coord.weyl Yard.g x - Coord.weyl Yard.past x) := by
  have gs : Ev (niceM Yard.g x) := YardOK.setup.mono fun h =>
    niceM_real.mpr (.of_forall fun _ => h.long.smooth.contDiffAt)
  have k (y : Hy (V 4)) (hy : Ev (y ∈ segment ℝ (Yard.psi x) x)) :=
    past_jet (((segment_yard ht hz).and hy).mono fun h => (h.1 y h.2).1)
      (((segment_yard ht hz).and hy).mono fun h => (h.1 y h.2).2)
  have w := yard_warp x
  refine ⟨(k x (.of_forall (right_mem_segment ..))).of_le
    (.of_forall (by intro; decide)),
    w.compare (hz.mono fun h => DiskChart.tube_iff.mpr h)
      (small YardOK.long.small x 2 (gs.mono fun h =>
        (niceM_real.mp h).self_of_nhds.sub (GeoCurveTheory.bg_metric x).contDiffAt))
      gs k (past_nice _) ?_⟩
  refine JetAt.of_bound («B» := m^1) (Budget.bound_base.mpr (by price [])) ?_
  filter_upwards [gs, w.nice (past_nice _), ht,hz,YardGate.tracks.negligible 2 1]
    with i g p t z e
  exact ⟨(niceM_real.mp (g.sub p)).self_of_nhds.of_le (by decide), e x t z⟩

theorem yard_cost {x : Hy (V 4)}
    (ht : Ev (|x 0| ≤ Yard.reach)) (hz : Ev (0 ≤ defZ x)) :
    Ev (‖Coord.weyl Yard.g x - Coord.weyl Yard.past x‖ ≤ M ^ (0.8 : ℝ)) :=
  slack (yard_past ht hz).2

variable [SecMetric] [Signal] [SignalOK] [References]

theorem launchFigTheory : LaunchFig where
  accurate := by
    refine ev_forall.mpr fun x => ev_imp.mpr fun t => ev_imp.mpr fun z => ?_
    have ht := (t.and (show Ev (1 ≤ Yard.reach) by unfold Yard.reach; price [])).mono
      fun h => h.1.trans h.2
    have hw := (t.and z).mono fun ⟨t,z⟩ => show Within 0 x from
      ⟨by rw [sub_zero]; exact t.trans (Real.one_le_rpow_of_pos_of_le_one_of_nonpos
          d_pos d_lt_one.le (by norm_num)), z⟩
    obtain ⟨k,hk⟩ := ev_exists.mp ((SignalOK.echoes.and hw).mono fun h => launch h.1 h.2)
    obtain ⟨jp,y⟩ := yard_past ht z
    refine slack ((y.add (approx_line (z.mono fun h => DiskChart.tube_iff.mpr h) tiny jp
      (past_nice _) (hk.mono fun h => h.1) (t := √M) ?_)).change ?_)
    · refine JetAt.of_bound ?_ ((jp.cd.and hk).mono fun h =>
        ⟨h.1.sub (contDiffAt_const.smul
          ((niceM_real.mp h.2.1).self_of_nhds.of_le (by decide))), h.2.2.2⟩)
      exact Budget.bound_base.mpr (by price [])
    · exact hk.mono fun h => by rw [h.2.1, sub_add_sub_cancel]

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.WGeo.Fig.launchFigTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Fig
