module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Vertical.Recolor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wall.BoundaryVerticalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectWallBoundaryExtension
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundarySection
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEPath

/-!
# Crossing by vertical continuation

Internal to the reflecting greatest development argument: extend the
identification at would-be bad pairs, working here in threaded charts
(panes). We move vertically:

* Lift the identification to an equality of normal Cartan connections
  up to a smoothly varying gauge. Thus a vertical ODE.
* The gauge along a converging central line is bounded, since speeds
  in both panes are integrable.
* Vertical integration, with data from a cut just below the pair,
  gives smooth continuation through. Relative closedness ensures
  agreement wherever required, not just centrally.
* Correct for wall position and pull back. Then apply the recoloring
  and PEC uniqueness argument (see `Recolor`).

Here too, the initial extension of a matching spacelike cut,
by straightening and gluing local adhesion germs.

* `Overlap.through`: extension in the pane problem
* `vertical`: vertical continuation for general walls (`Wall.VerticalAPI`)
* `adhere`: matching spacelike cuts (`Wall.AdhereAPI`)

Compare ABV §15; here it is essential that this works also at the wall.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Vertical

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open Cartan Sweep
open _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

attribute [local irreducible] CdWithinAt HasJacWithinAt UniqueJacWithinAt

section Through
variable {W Y : Wall (flat 4)} {U E D T : Set (V 4)} {f : V 4 → V 4}
  {p q x : V 4}

/-- A pane identification in the vicinity of a would-be bad pair.
D is the common part (as seen in the source pane); it needn't
yet be known to map across to the target pane. E is the part
known to do so; assume relative closedness as would hold if both
panes are charts on Hausdorff solutions. The hypothesis on
approach along all strict predecessors is stronger than needed
for this step; just ask for the vertical line. -/
structure Overlap (W Y : Wall (flat 4)) (U D E T : Set (V 4)) (f : V 4 → V 4)
    (p q : V 4) : Prop extends Spike W U D p where
  target : Y.Pane ∞ T
  finish : q ∈ T
  region : RelOpen E D
  imm : W.Imm Y ∞ E T f
  stay : ∀ x ∈ D, ∀ y ∈ T, (x, y) ∈ closure ((fun z => (z, f z)) '' E) → x ∈ E
  axis : ∀ᶠ t in 𝓝[<] (p 0), tx t (sp p) ∈ E
  tends : Tendsto (fun t => f (tx t (sp p))) (𝓝[<] (p 0)) (𝓝 q)

variable (h : Overlap W Y U D E T f p q)

/-! ## Conformal lift -/

def Back (W Y : Wall (flat 4)) (f : V 4 → V 4) (x : V 4) (r : ℝ) : Prop :=
  0 < r ∧ W.Ω x = r * Y.Ω (f x) ∧ W.h.cone x =
    ((Y.h.cone (f x)).pull (jac (flat 4) (flat 4) f x)).scale (r^2)

lemma back {a : ℝ} (e : W.Conformal Y f x a) : Back W Y f x a⁻¹ := by
  refine ⟨inv_pos.mpr e.1, by rw [e.2.1, inv_mul_cancel_left₀ e.1.ne'], ?_⟩
  rw [e.2.2, Cone.scale_scale, inv_pow, inv_mul_cancel₀ (pow_pos e.1 2).ne', Cone.scale_one]

def conn (W : Wall (flat 4)) : Conn := canon W.h.mat fun x => sliceCoframe (W.h.mat x)

lemma prep [PaneAPI] [GeometryAPI] (w : W.Pane ∞ U) (m : x ∈ U) :
    ∀ᶠ z in 𝓝 x, Regular (conn W) ∞ z ∧ Normal (conn W) z ∧
      metric (conn W z) = W.h.mat z := by
  obtain ⟨O, sub, b⟩ := w.regularNear
  have me := b.isOpen.eventually_mem (sub m)
  have sl := (b.contDiffAt (sub m)).continuousAt.tendsto.eventually_sliced (w.sliced m)
    (me.mono fun _ h => (b.good _ h).isSymm)
  filter_upwards [me, sl.eventually_nhds] with z mz sz
  have f := Framed.slice (b.contDiffAt mz) sz
  exact ⟨regular_canon f, normal_canon (f.of_le (by decide)), f.canon_metric⟩

namespace Overlap
include h

lemma small : RelOpen E U := h.region.trans h.ro

lemma basic : W.Basic ∞ E := h.pane.toBasic.mono h.small

lemma maps : MapsTo f E T := h.imm.maps h.basic

lemma cd (m : x ∈ E) : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ f z :=
  (h.imm.cdNear.eventually m).mono fun _ => (cdAt_iff_contDiffAt (flat 4) (flat 4)).mp

end Overlap

structure Lift (W Y : Wall (flat 4)) (f : V 4 → V 4) (G : V 4 → Mat 6 6) (x : V 4) :
    Prop where
  cd : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ G z
  gauge : IsGauge (G x)
  back : Back W Y f x (factor (G x))
  along : changeGauge (pullback (conn Y) f) G x = conn W x

section Lift
variable [PaneAPI] [GeometryAPI] [GaugeAPI]

include h in
lemma Overlap.lift : ∃ G, ∀ x ∈ E, Lift W Y f G x := by
  obtain ⟨a, ca, ha⟩ := h.imm.conformal h.basic h.target.toBasic
  let r := a⁻¹
  let A := conn W
  let B := pullback (conn Y) f
  let G := gaugeLift B A r
  have pos {x} (m : x ∈ E) := (back (ha x m)).1
  have near {x} (m : x ∈ E) : ∀ᶠ z in 𝓝 x,
      Regular B ∞ z ∧ Normal B z ∧ metric (B z) = pull (Y.h.mat (f z)) (jacmat f z) ∧
      ContDiffAt ℝ ∞ r z ∧ r z ≠ 0 := by
    have cf := (h.cd m).self_of_nhds
    have ane := (ha x m).1.ne'
    filter_upwards [h.cd m, cf.continuousAt.eventually (prep h.target (h.maps m)),
      ca.eventually m, (ca.cdAt m).continuousAt.eventually_ne ane,
      (cf.jacmat (r := ∞) le_rfl).continuousAt.matrix_det.eventually_ne (h.imm.det x m)]
      with z cz pre cr ne det
    exact ⟨pre.1.pullback cz det,
      normal_pullback (pre.1.of_le (by decide)) (cz.of_le (by decide)) det pre.2.1,
      by rw [metric_pullback, pre.2.2],
      ((cdAt_iff_contDiffAt (flat 4) line).mp cr).inv ne, inv_ne_zero ne⟩
  have src {x} (m : x ∈ E) := prep h.pane (h.small.subset m)
  have same {x} (m : x ∈ E) : metric (A x) = r x ^ 2 • metric (B x) := by
    rw [(src m).self_of_nhds.2.2, (near m).self_of_nhds.2.2.1]
    exact congr_arg Cone.g (back (ha x m)).2.2
  refine ⟨G, fun x m => ?_⟩
  have cg : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ G z := by
    filter_upwards [src m, near m] with z s n using cd_gaugeLift n.1 s.1 n.2.2.2.1 n.2.2.2.2
  have srcX := (src m).self_of_nhds.1
  have nearX := (near m).self_of_nhds.1
  have gauge : IsGauge (G x) :=
    liftPoint_isGauge nearX.good (pos m).ne' srcX.good (same m) _
  have eq : factor (G x) = r x := liftPoint_factor nearX.good (pos m).ne' _
  refine ⟨cg, gauge, eq.symm ▸ back (ha x m), ?_⟩
  -- Gauge law by density from the open interior.
  refine tendsto_nhds_unique_of_frequently_eq
    (cd_changeGauge nearX.cd cg.self_of_nhds gauge.det_ne).continuousAt
    srcX.cd.continuousAt
    ((mem_closure_iff_frequently.mp (h.basic.closure m)).mono fun z mz => ?_)
  have m := interior_subset mz
  obtain ⟨bn, -, -, cr, ne⟩ := (near m).self_of_nhds
  exact lift_normal (bn.of_le (by decide))
    ((src m).self_of_nhds.1.of_le (by decide)) (cr.of_le (by decide)) ne
    ((near m).mono fun _ e => e.2.1)
    ((src m).mono fun _ e => e.2.1)
    ((isOpen_interior.eventually_mem mz).mono fun _ m => same (interior_subset m))

end Lift

/-! ## ODE -/

variable {t : ℝ} {u : V 3}

lemma vertical_deriv {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : V 4 → F}
    (cg : ContDiffAt ℝ ∞ g (tx t u)) :
    HasDerivAt (fun s => g (tx s u)) (pd 0 g (tx t u)) t :=
  (cg.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_tx_left' t u)

lemma line_in {S : Set (V 4)} (o : RelOpen S tube) (m : tx t u ∈ S) :
    ∀ᶠ s in 𝓝 t, tx s u ∈ S :=
  ((hasDerivAt_tx_left' t u).continuousAt.eventually
    (eventually_nhdsWithin_iff.mp (o.mem _ m))).mono fun _ e =>
      e (tx_mem_tube.mpr (tx_mem_tube.mp (o.subset m)))

variable {G : V 4 → Mat 6 6} (lift : ∀ x ∈ E, Lift W Y f G x)

lemma Lift.deriv (l : Lift W Y f G (tx t u)) :
    HasDerivAt (fun s => G (tx s u))
      (G (tx t u) * evalOne (conn Y (f (tx t u))) (pd 0 f (tx t u)) -
        conn W (tx t u) 0 * G (tx t u)) t := by
  rw [← l.along, changeGauge, mul_assoc, mat_inv_mul l.gauge.det_ne, mul_one]
  change HasDerivAt _ (?a - (?a - pd 0 G (tx t u))) t
  rw [sub_sub_cancel]
  exact vertical_deriv l.cd.self_of_nhds

def rhs (W Y : Wall (flat 4)) (z : V 4 × Phase) : Phase :=
  cartanField (conn Y z.2.1) (conn W z.1 0) z.2.2

include h lift in
lemma Overlap.eqn [PaneAPI] [GeometryAPI] [GaugeAPI] (m : tx t u ∈ E) :
    HasDerivAt (fun s => (f (tx s u), G (tx s u)))
      (rhs W Y (tx t u, f (tx t u), G (tx t u))) t := by
  have d := (lift _ m).deriv
  have gauge : ∀ᶠ r in 𝓝[univ] t, IsGauge (G (tx r u)) :=
    ((line_in (h.small.trans h.pane.tube) m).filter_mono nhdsWithin_le_nhds).mono
      fun _ m => (lift _ m).gauge
  have e := eq_cartanVel (H := fun r => G (tx r u)) (mem_univ t) uniqueDiffWithinAt_univ
    (prep h.target (h.maps m)).self_of_nhds.1.good
    ((prep h.pane (h.small.subset m)).self_of_nhds.1.good.sk 0)
    gauge d.hasDerivWithinAt
  simp only [rhs, cartanField, ← e]
  exact (vertical_deriv (h.cd m).self_of_nhds).prodMk d

/-! ## Cluster along a converging fiber -/

/-- Grönwall estimate with rate controlled by a clock of finite variation. -/
lemma cluster_left {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace F]
    {g : ℝ → F} {τ : ℝ → ℝ} {c d : ℝ}
    (lim : Tendsto τ (𝓝[<] c) (𝓝 d))
    (b : ∀ᶠ t in 𝓝[<] c, DifferentiableAt ℝ g t ∧ DifferentiableAt ℝ τ t ∧
      0 ≤ deriv τ t ∧ ‖deriv g t‖ ≤ deriv τ t * ‖g t‖) :
    ∃ m, MapClusterPt m (𝓝[<] c) g := by
  have n := lim.eventually (Ioo_mem_nhds (show d - 1/4 < d by linarith)
    (show d < d + 1/4 by linarith))
  obtain ⟨a, ha, ba⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp (n.and b)
  have hi : ∀ᶠ t in 𝓝[<] c, g t ∈ Metric.closedBall 0 (2 * ‖g a‖) := by
    filter_upwards [Ico_mem_nhdsLT ha] with t ht
    rw [Metric.mem_closedBall, dist_zero_right]
    have bt {s} (hs : s ∈ Icc a t) := ba (show s ∈ Ico a c from ⟨hs.1, hs.2.trans_lt ht.2⟩)
    have cg : ContinuousOn g (Icc a t) := fun _ h =>
      (bt h).2.1.continuousAt.continuousWithinAt
    obtain ⟨s, hs, mx⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht.1) cg.norm
    let B (x : ℝ) := (τ x - τ a) * ‖g s‖ + ‖g a‖
    have dB (x) (hx : x ∈ Icc a t) : HasDerivAt B (deriv τ x * ‖g s‖) x :=
      (((bt hx).2.2.1.hasDerivAt.sub_const _).mul_const _).add_const _
    have e : ‖g s‖ ≤ B s := image_norm_le_of_norm_deriv_right_le_deriv_boundary'
      (f' := deriv g) (B' := fun x => deriv τ x * ‖g s‖) cg
      (fun x hx => (bt (Ico_subset_Icc_self hx)).2.1.hasDerivAt.hasDerivWithinAt)
      (by simp [B]) (fun _ hx => (dB _ hx).continuousAt.continuousWithinAt)
      (fun x hx => (dB x (Ico_subset_Icc_self hx)).hasDerivWithinAt)
      (fun _ hx =>
        have h := Ico_subset_Icc_self hx
        (bt h).2.2.2.2.trans (mul_le_mul_of_nonneg_left (mx h) (bt h).2.2.2.1))
      hs
    apply le_trans (mx (right_mem_Icc.mpr ht.1))
    change ‖g s‖ ≤ _
    have h : τ s - τ a ≤ 1/2 := by
      linarith only [(bt hs).1.2, (bt (left_mem_Icc.mpr ht.1)).1.1]
    unfold B at e
    linarith only [e, mul_le_mul_of_nonneg_right h (norm_nonneg (g s))]
  obtain ⟨m, -, cp⟩ := isCompact_closedBall _ _
    (show map g (𝓝[<] c) ≤ _ from le_principal_iff.mpr hi)
  exact ⟨m, cp⟩

lemma norm_ode {A : Fiber} {B : Mat 6 6} {v : V 4} {a b t : ℝ}
    (ha : ‖A‖ ≤ a) (hb : ‖B‖ ≤ b) (hv : ‖v‖ ≤ t) (g : Mat 6 6) :
    ‖g * evalOne A v - B * g‖ ≤ (24 * a * t + 6 * b) * ‖g‖ := by
  have ev : ‖evalOne A v‖ ≤ 4 * (t * a) := by
    calc
      _ ≤ ∑ _ : Fin 4, t * a := norm_sum_le_of_le _ fun i _ => (norm_smul_le _ _).trans
        (mul_le_mul ((norm_le_pi_norm _ _).trans hv) ((norm_le_pi_norm _ _).trans ha)
          (norm_nonneg _) ((norm_nonneg _).trans hv))
      _ = _ := by simp
  refine (norm_sub_le _ _).trans ((add_le_add (norm_mat_mul_le _ _) (norm_mat_mul_le _ _)).trans ?_)
  refine (add_le_add (mul_le_mul_of_nonneg_left ev (by positivity)) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hb (by positivity)) (norm_nonneg _))).trans ?_
  norm_num
  exact le_of_eq (by ring)

include h in
lemma Overlap.time [PaneAPI] (m : x ∈ E) :
    bil (Y.h.mat (f x)) (pd 0 f x) (pd 0 f x) < 0 ∧ 0 < pd 0 f x 0 := by
  have t := (h.imm.time_iff h.basic h.target.toBasic m).mpr
    (h.pane.time _ (h.small.subset m))
  rw [Lor.time, tx_single_zero, ← jacmat_eq_jac, jacmat_mulVec,
    h.target.cone_eq (h.maps m), Cone.ofSlice_time] at t
  exact t

lemma mat_cd (w : W.Basic ∞ U) (m : x ∈ U) : ContDiffAt ℝ ∞ W.h.mat x := by
  obtain ⟨_, sub, b⟩ := w.regularNear
  exact b.contDiffAt (sub m)

include h lift in
lemma Overlap.cluster [PaneAPI] [GeometryAPI] :
    ∃ g, MapClusterPt g (𝓝[<] (p 0)) (fun t => G (tx t (sp p))) := by
  have along := (axis_limit (p := p)).mono_left (nhdsWithin_le_nhds (s := Iio (p 0)))
  have w := (prep h.pane h.mem).self_of_nhds.1.cd.continuousAt.tendsto
  have y := (prep h.target h.finish).self_of_nhds.1.cd.continuousAt.tendsto
  obtain ⟨a, ha⟩ := (y.comp h.tends).norm.isBoundedUnder_le
  obtain ⟨b, hb⟩ := (w.comp along).norm.isBoundedUnder_le
  obtain ⟨C, -, speed⟩ := (h.target.sliced h.finish).eventually_speed
  have tm := (mat_cd h.target.toBasic h.finish).continuousAt.tendsto.comp h.tends
  have tt := ((continuous_apply (0 : Fin 4)).tendsto q).comp h.tends
  -- The gauge obeys a linear ODE with rate dominated by the
  -- derivative of this combined clock.
  let τ (t : ℝ) := 24 * a * (C * f (tx t (sp p)) 0) + (6 * b) * t
  apply cluster_left (τ := τ) (((tt.const_mul C).const_mul _).add
    ((tendsto_id.mono_left nhdsWithin_le_nhds).const_mul _))
  filter_upwards [h.axis, tm.eventually speed, ha, hb] with t m speed ha hb
  have df := hasDerivAt_pi.mp (vertical_deriv (h.cd m).self_of_nhds) 0
  have dτ : HasDerivAt τ (24 * a * (C * pd 0 f (tx t (sp p)) 0) + 6 * b) t := by
    simpa only [mul_one] using!
      ((df.const_mul C).const_mul (24 * a)).add ((hasDerivAt_id' t).const_mul (6 * b))
  have dg := (lift _ m).deriv
  have u := h.time m
  have v := speed _ u.2.le u.1.le
  refine ⟨dg.differentiableAt, dτ.differentiableAt, ?_, ?_⟩
  · have va := (norm_nonneg _).trans ha
    have vb := (norm_nonneg _).trans hb
    rw [dτ.deriv]
    exact add_nonneg (mul_nonneg (by positivity) ((norm_nonneg _).trans v)) (by positivity)
  · rw [dτ.deriv, dg.deriv]
    exact norm_ode ha ((norm_le_pi_norm _ 0).trans hb) v _

/-! ## Continue up a thread -/

section Continue
variable [PaneAPI] [GeometryAPI] [GaugeAPI]
include h lift

/-- On a vertical segment in D, a solution staying in the prepared
box and agreeing at the base agrees throughout. In particular, the
identification cannot exit the target patch. -/
lemma Overlap.thread {z : V 4 → Phase} {a : ℝ} {J : Set ℝ}
    (con : IsPreconnected J)
    (inD : ∀ t ∈ J, tx t u ∈ D)
    (solves : ∀ t ∈ J, Sol (rhs W Y) z ∞ (tx t u))
    (box : ∀ t ∈ J, (z (tx t u)).1 ∈ tube → (z (tx t u)).1 ∈ T)
    (aj : a ∈ J) (inE : tx a u ∈ E)
    (init : z (tx a u) = (f (tx a u), G (tx a u))) :
    ∀ t ∈ J, tx t u ∈ E ∧ z (tx t u) = (f (tx t u), G (tx t u)) := by
  refine Evolution.induction_clopen con aj _ ⟨inE, init⟩ ?_ ?_
  · rintro t tj ⟨m, eq⟩
    obtain ⟨b, pos, sub⟩ := Metric.mem_nhds_iff.mp
      (line_in (h.small.trans h.pane.tube) m)
    have conn : IsPreconnected (J ∩ Metric.ball t b) :=
      (con.ordConnected.inter (convex_ball t b).isPreconnected.ordConnected).isPreconnected
    have e := unique conn (fun _ hj => solves _ hj.1)
      (fun _ hj => h.eqn lift (sub hj.2)) ⟨tj, Metric.mem_ball_self pos⟩ eq
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds t pos)] with r rj rb
    exact ⟨sub rb, e r ⟨rj, rb⟩⟩
  · intro t tj fr
    have cz := (solves t tj).deriv.continuousAt.continuousWithinAt (s := J)
    have cx := (hasDerivAt_tx_left' t u).continuousAt.continuousWithinAt (s := J)
    have y : (z (tx t u)).1 ∈ T := by
      apply box t tj
      refine isClosed_tube.mem_of_frequently_of_tendsto ?_ cz.fst
      exact fr.mono fun _ h' => by
        rw [h'.2]
        exact h.target.tube.subset (h.maps h'.1)
    have m : tx t u ∈ E := by
      apply h.stay _ (inD t tj) _ y
      refine isClosed_closure.mem_of_frequently_of_tendsto ?_ (cx.prodMk_nhds cz.fst)
      exact fr.mono fun _ h' => by
        rw [h'.2]
        exact subset_closure ⟨_, h'.1, rfl⟩
    exact ⟨m, tendsto_nhds_unique_of_frequently_eq cz (h.eqn lift m).continuousAt.continuousWithinAt
      (fr.mono fun _ h' => h'.2)⟩

lemma Overlap.continue [Lor.PathCalc] :
    ∃ z : V 4 → Phase, ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ z x ∧
      (x ∈ D → x ∈ E ∧ z x = (f x, G x)) := by
  obtain ⟨g, cluster⟩ := h.cluster lift
  let P (x : V 4) (z : Phase) := (x ∈ tube → x ∈ U) ∧ (z.1 ∈ tube → z.1 ∈ T)
  have hs := (prep h.pane h.mem).and (eventually_nhdsWithin_iff.mp (h.pane.tube.mem _ h.mem))
  have ht := (prep h.target h.finish).and
    (eventually_nhdsWithin_iff.mp (h.target.tube.mem _ h.finish))
  have ready : ∀ᶠ z in 𝓝 (p, q, g), ContDiffAt ℝ ∞ (rhs W Y) z ∧ P z.1 z.2 := by
    filter_upwards [continuousAt_fst.eventually hs, continuousAt_snd.fst.eventually ht]
      with z hs ht
    have cb := contDiffAt_pi.mp (hs.1.1.cd.comp z contDiffAt_fst) 0
    exact ⟨cd_cartanField (ht.1.1.cd.comp z contDiffAt_snd.fst) ht.1.1.good.det_coframe
      cb contDiffAt_snd.snd, hs.2, ht.2⟩
  obtain ⟨I, tends, op, con, R, near, run⟩ := flow (P := P) (by decide) le_rfl ready
  obtain ⟨_, n₁, _, n₂, sub⟩ := mem_nhds_prod_iff.mp near
  -- Choose a cut at a good cluster time.
  obtain ⟨a, n₂, n₁, ae, lt, ai⟩ := ((cluster.frequently n₂).and_eventually
    ((h.tends.eventually n₁).and (h.axis.and (eventually_mem_nhdsWithin.and
      ((op.eventually_mem tends).filter_mono nhdsWithin_le_nhds))))).exists
  have ca : ContDiff ℝ ∞ (tx (n := 3) a) := contDiff_const.tx contDiff_id
  obtain ⟨z, hz⟩ := run a ai (fun u => (f (tx a u), G (tx a u)))
    (((ca.continuous.tendsto _).eventually ((h.cd ae).and (lift _ ae).cd)).mono
      fun _ h => (h.1.prodMk h.2).comp _ ca.contDiffAt) (sub ⟨n₁, n₂⟩)

  -- Propagate agreement wherever in D.
  refine ⟨z, columns (inter_mem (op.mem_nhds tends) (Ioi_mem_nhds lt)) ?_⟩
  have base := eventually_nhdsWithin_iff.mp ((h.small.trans h.pane.tube).mem _ ae)
  filter_upwards [hz, (ca.continuous.tendsto _).eventually base]
    with u hz base t ti
  refine ⟨(hz.2 _ ti.1).1.cd, fun td => ?_⟩
  have seg := con.ordConnected.out ai ti.1
  have le := (show a < t from ti.2).le
  have tu (s) : tx s u ∈ tube := tx_mem_tube.mpr (tx_mem_tube.mp
    (h.pane.tube.subset (h.ro.subset td)))
  refine h.thread lift isPreconnected_Icc ?_
    (fun _ m => (hz.2 _ (seg m)).1) (fun _ m => (hz.2 _ (seg m)).2.2)
    (left_mem_Icc.mpr le) (base (tu _)) hz.1 t (right_mem_Icc.mpr le)
  exact fun _ m => h.past (along h.pane m.2 fun c hc =>
    (hz.2 _ (seg ⟨m.1.trans hc.1, hc.2⟩)).2.1 (tu c)) td

end Continue

/-! ## Trace of the identification -/

/-- Properties we have at and near p, of extensions of the position
and (positive) relative scale. -/
structure Trace (W Y : Wall (flat 4)) (D E : Set (V 4)) (f y : V 4 → V 4) (r : V 4 → ℝ)
    (x : V 4) : Prop where
  cy : ContDiffAt ℝ ∞ y x
  cr : ContDiffAt ℝ ∞ r x
  pos : 0 < r x
  agree : x ∈ D → x ∈ E ∧ y x = f x ∧ Back W Y f x (r x)

include h in
lemma Overlap.draw [PaneAPI] [GeometryAPI] [GaugeAPI] [Lor.PathCalc] :
    ∃ y r, y p = q ∧ ∀ᶠ x in 𝓝 p, Trace W Y D E f y r x := by
  obtain ⟨G, lift⟩ := h.lift
  obtain ⟨z, hz⟩ := h.continue lift
  let y := fun x => (z x).1
  -- These two matrix entries are reciprocal on the overlap.
  let r := fun x => (z x).2 0 0
  let s := fun x => ((z x).2 *ᵥ X) 1
  have cz := hz.self_of_nhds.1
  have cr : ContDiffAt ℝ ∞ r p := cz.snd.matrix_elem 0 0
  have cs : ContDiffAt ℝ ∞ s p :=
    contDiffAt_pi.mp (cz.snd.matrix_mulVec contDiffAt_const) 1
  have agree : ∀ᶠ x in 𝓝 p, x ∈ D →
      (x ∈ E ∧ y x = f x ∧ Back W Y f x (r x)) ∧ s x * r x = 1 := by
    filter_upwards [hz] with x hx m
    obtain ⟨xe, e⟩ := hx.2 m
    have l := lift x xe
    have re : r x = factor (G x) := by
      rw [show r x = (z x).2 0 0 from rfl, e]
      simpa using l.gauge.top (Pi.single 0 1)
    rw [re]
    refine ⟨⟨xe, congr_arg Prod.fst e, l.back⟩, ?_⟩
    have se : s x = (factor (G x))⁻¹ := by simp only [s, e, factor, inv_inv]
    rw [se, inv_mul_cancel₀ l.gauge.factor_ne]
  have ax := (axis_limit (p := p)).mono_left (nhdsWithin_le_nhds (s := Iio (p 0)))
  have both := h.toSpike.axis_mem.and (ax.eventually agree)
  have me : s p * r p = 1 := tendsto_nhds_unique_of_eventuallyEq
    ((cs.mul cr).continuousAt.tendsto.comp ax) tendsto_const_nhds
    (both.mono fun _ h => (h.2 h.1).2)
  have rp : 0 < r p := lt_of_le_of_ne
    (ge_of_tendsto (cr.continuousAt.tendsto.comp ax)
      (both.mono fun _ h => (h.2 h.1).1.2.2.1.le))
    (right_ne_zero_of_mul_eq_one me).symm
  refine ⟨y, r, tendsto_nhds_unique_of_eventuallyEq
    (cz.fst.continuousAt.tendsto.comp ax) h.tends (both.mono fun _ h => (h.2 h.1).1.2.1), ?_⟩
  filter_upwards [hz, cr.continuousAt (lt_mem_nhds rp), agree] with x hz pos e
  exact ⟨hz.1.fst, hz.1.snd.matrix_elem 0 0, pos, fun m => (e m).1⟩

/-! ## Adjust for wall position

Arrange exact scale agreement, not just on D. At the wall we adjust
the map by using scale as target coordinate. Away from wall, we
adjust the relative scale directly. Either way, the adjusted pair
still agrees on D. -/

lemma omega_cd (w : W.Basic ∞ U) (m : x ∈ U) :
    ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ W.Ω z :=
  (w.cdNear.eventually m).mono fun _ => (cdAt_iff_contDiffAt (flat 4) line).mp

variable {y : V 4 → V 4} {r : V 4 → ℝ}

lemma Trace.omega (t : Trace W Y D E f y r x) (xd : x ∈ D) :
    W.Ω x = r x * Y.Ω (y x) := by
  obtain ⟨_, e, b⟩ := t.agree xd
  rw [e]
  exact b.2.1

include h in
lemma Overlap.correct [PaneAPI] [GeometryAPI] [GaugeAPI] [Lor.PathCalc] :
    ∃ y r, y p = q ∧ ∀ᶠ x in 𝓝 p, Trace W Y D E f y r x ∧ W.Ω x = r x * Y.Ω (y x) := by
  obtain ⟨y, r, rfl, t⟩ := h.draw
  have a := omega_cd h.pane.toBasic h.mem
  have b := omega_cd h.target.toBasic h.finish
  have tp := t.self_of_nhds
  have yq := tp.cy.continuousAt
  have c := b.self_of_nhds.comp p tp.cy
  have eq : W.Ω p = r p * Y.Ω (y p) := by
    refine tendsto_nhds_unique_of_frequently_eq
      a.self_of_nhds.continuousAt (tp.cr.mul c).continuousAt ?_
    exact ((mem_closure_iff_frequently.mp h.toSpike.close).and_eventually t).mono
      fun _ h => h.2.omega (interior_subset h.1)
  rcases h.target.dichotomy h.finish with mi | mf
  · have ypos := h.target.pos mi
    have wpos := eq.symm ▸ mul_pos tp.pos ypos
    refine ⟨y, fun x => W.Ω x / Y.Ω (y x), rfl, ?_⟩
    have pos : ∀ᶠ x in 𝓝 p, 0 < W.Ω x ∧ 0 < Y.Ω (y x) :=
      (a.self_of_nhds.continuousAt.eventually (lt_mem_nhds wpos)).and
        (c.continuousAt.eventually (lt_mem_nhds ypos))
    filter_upwards [t, pos, a, yq.eventually b] with x t pos a b
    refine ⟨⟨t.cy, a.div (b.comp _ t.cy) pos.2.ne', div_pos pos.1 pos.2,
      fun xd => ?_⟩, (div_mul_cancel₀ _ pos.2.ne').symm⟩
    rw [t.omega xd, mul_div_cancel_right₀ _ pos.2.ne']
    exact t.agree xd
  · obtain ⟨e, m, ch, e0, -⟩ := h.target.chart mf
    let k (x) := tx (W.Ω x / r x) (sp (e (y x)))
    have km (x) (pos : 0 < r x) (eq : W.Ω x = r x * Y.Ω (y x)) :
        k x = e (y x) := by
      unfold k
      rw [eq, mul_div_cancel_left₀ _ pos.ne', ← e0, tx_sp]
    have kp := km p tp.pos eq
    have ck : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ k x ∧ y x ∈ e.source := by
      filter_upwards [t, a, yq (e.open_source.mem_nhds m)] with x t a mx
      have ce := (cdAt_iff_contDiffAt (flat 4) (flat 4)).mp
        (ch.cdOn.cdAt (e.open_source.mem_nhds mx))
      exact ⟨(a.div t.cr t.pos.ne').tx
        (contDiff_sp.contDiffAt.comp _ (ce.comp _ t.cy)), mx⟩
    have mt : k p ∈ e.target := kp.symm ▸ e.map_source m
    refine ⟨fun x => e.symm (k x), r, by simp only [kp, e.left_inv m], ?_⟩
    filter_upwards [t, ck, ck.self_of_nhds.1.continuousAt (e.open_target.mem_nhds mt)]
      with x t ck mt
    have ce := (cdAt_iff_contDiffAt (flat 4) (flat 4)).mp
      (ch.symm_cdOn.cdAt (e.open_target.mem_nhds mt))
    refine ⟨⟨ce.comp _ ck.1, t.cr, t.pos, fun xd => ?_⟩, ?_⟩
    · rw [km x t.pos (t.omega xd), e.left_inv ck.2]
      exact t.agree xd
    · rw [← e0, e.right_inv mt]
      simp only [k, tx_zero, mul_div_cancel₀ _ t.pos.ne']

/-! ## Aligning panes -/

def aligned (W Y : Wall (flat 4)) (y : V 4 → V 4) (r : V 4 → ℝ) : Wall (flat 4) where
  h := rescale (Y.h.pullback (flat 4) y) (fun x => r x ^ 2)
  Ω := W.Ω
  mark := Y.mark ∘ y

include h in
lemma aligned_agree (t : ∀ᶠ z in 𝓝 x, Trace W Y D E f y r z) (xd : x ∈ D) :
    W.h.cone x = (aligned W Y y r).h.cone x ∧
    (W.Ω x = 0 → W.mark x = (aligned W Y y r).mark x) := by
  obtain ⟨xe, eq, b⟩ := t.self_of_nhds.agree xd
  have j := h.basic.jac_congr xe
    (((cdAt_iff_contDiffAt (flat 4) (flat 4)).mpr t.self_of_nhds.cy).of_le (by decide))
    (h.imm.cdAt_one xe) (eventually_nhdsWithin_iff.mpr
      (t.mono fun _ t m => (t.agree (h.region.subset m)).2.1))
  change W.h.cone x =
      ((Y.h.cone (y x)).pull (jac (flat 4) (flat 4) y x)).scale (r x ^ 2) ∧
    (W.Ω x = 0 → W.mark x = Y.mark (y x))
  rw [eq, j]
  exact ⟨b.2.2, fun wall => (h.imm.mark ⟨xe, wall⟩).symm⟩

include h in
lemma Overlap.det [Lor.PathCalc] (yp : y p = q)
    (t : ∀ᶠ x in 𝓝 p, Trace W Y D E f y r x) :
    (jacmat y p).det ≠ 0 := by
  subst q
  have cx := (mat_cd h.pane.toBasic h.mem).continuousAt
  have cy := (mat_cd h.target.toBasic h.finish).continuousAt
  have tp := t.self_of_nhds
  have c := (tp.cr.continuousAt.pow 2).smul ((cy.comp tp.cy.continuousAt).pull
    (tp.cy.jacmat (r := ∞) le_rfl).continuousAt)
  have e : W.h.mat p = r p ^ 2 • pull (Y.h.mat (y p)) (jacmat y p) :=
    tendsto_nhds_unique_of_frequently_eq cx c
      (((mem_closure_iff_frequently.mp h.toSpike.close).and_eventually t.eventually_nhds).mono
        fun _ g => congr_arg Cone.g (aligned_agree h g.2 (interior_subset g.1)).1)
  have d : (W.h.mat p).det ≠ 0 := (h.pane.good h.mem).det_ne
  exact fun n => d (by rw [e, Matrix.det_smul, det_pull, n]; simp)

lemma pane_of_match [PaneAPI] [Lor.PathCalc] {Z : Wall (flat 4)}
    (s : Spike W U D p) (g : Z.Good ∞ U) (m : Match W Z D) :
    ∃ S, p ∈ S ∧ RelOpen S U ∧ Z.Pane ∞ S := by
  have e : W.h.cone p = Z.h.cone p := by
    by_contra n
    have n := eventually_nhdsWithin_iff.mp (s.pane.goodOn.eventually_ne g.goodOn s.mem n)
    obtain ⟨x, xd, ne⟩ := ((mem_closure_iff_frequently.mp s.close).and_eventually n).exists
    exact ne (s.ro.subset (interior_subset xd)) (m.cone (interior_subset xd))
  have c := s.pane.temporal _ s.mem
  have cz : Z.h.TemporalAt (fun x => x 0) p := by
    refine ⟨c.cdAt, ?_⟩
    intro v mv
    apply c.pos
    rw [Lor.causal, e]; exact mv
  have t : Z.h.time p (tx 1 0) := by
    rw [Lor.time, ← e]; exact s.pane.time _ s.mem
  obtain ⟨S, ps, sub, pane⟩ := g.pane_near (singleton_subset_iff.mpr s.mem) s.pane.tube
    (by rintro _ rfl; exact cz) (by rintro _ rfl; exact t)
  exact ⟨S, ps rfl, pane.tube.mono sub s.pane.tube.subset, pane⟩

variable [PaneAPI] [Lor.PathCalc] [GeometryAPI] [GaugeAPI] [CurvatureAPI]

include h in
lemma Overlap.align :
    ∃ Z : Wall (flat 4), ∃ S y, p ∈ S ∧ RelOpen S U ∧ Z.Pane ∞ S ∧ Match W Z (S ∩ D) ∧
      Z.Emb Y ∞ S T y ∧ y p = q ∧ S ∩ D ⊆ E ∧ EqOn y f (S ∩ D) := by
  obtain ⟨y, r, rfl, tr⟩ := h.correct
  have t := tr.mono fun _ h => h.1
  have det := h.det rfl t
  have cy := t.self_of_nhds.cy
  obtain ⟨e, me, eeq, -⟩ :=
    ((cdAt_iff_contDiffAt (flat 4) (flat 4)).mpr cy).local_inverse' (by decide) det
  obtain ⟨O, sub, op, po⟩ := mem_nhds_iff.mp
    (tr.eventually_nhds.and ((cy.continuousAt.eventually (h.target.eventually h.finish)).and
      (((cy.jacmat (r := ∞) le_rfl).continuousAt.matrix_det.eventually_ne det).and
        (e.open_source.eventually_mem me))))
  let R := U ∩ O
  have pr : p ∈ R := ⟨h.mem, po⟩
  have ro : RelOpen R U := (RelOpen.refl U).inter_open op
  have s := h.toSpike.restrict ro pr
  have tz {x} (m : x ∈ R) := (sub m.2).1.self_of_nhds
  have maps : MapsTo y R T := by
    intro x m
    apply (sub m.2).2.1.mpr
    rw [← mul_nonneg_iff_of_pos_left (tz m).1.pos, ← (tz m).2]
    exact h.pane.nonneg m.1
  have c : CdNear (flat 4) (flat 4) ∞ y R := cdNear_iff.mpr fun _ m =>
    (sub m.2).1.mono fun _ t => (cdAt_iff_contDiffAt (flat 4) (flat 4)).mpr t.1.cy
  have cr : CdNear (flat 4) line ∞ (fun x => r x ^ 2) R := cdNear_iff.mpr fun _ m =>
    (sub m.2).1.mono fun _ t => (cdAt_iff_contDiffAt (flat 4) line).mpr (t.1.cr.pow 2)

  -- Transfer solution to the aligned pane.
  let Z := aligned W Y y r
  have basic : Z.Basic ∞ R :=
    { s.pane.toBasic with
      regularNear := (RegNear.pullback h.target.regularNear h.pane.reg₂ c maps
        (fun _ m => (sub m.2).2.2.1)).scale cr (fun _ m => pow_pos (tz m).1.pos 2) }
  have emb : Z.Emb Y ∞ R T y := by
    refine ⟨Wall.Imm.of_conformal basic h.target.toBasic maps c ?_ (fun _ _ => rfl), ?_⟩
    · intro x m
      refine ⟨(r x)⁻¹, inv_pos.mpr (tz m).1.pos, ?_, ?_⟩
      · change _ = _ * W.Ω x
        rw [(tz m).2, inv_mul_cancel_left₀ (tz m).1.pos.ne']
      · change ?lhs = (Cone.scale ?lhs (r x ^ 2)).scale _
        rw [Cone.scale_scale, inv_pow, inv_mul_cancel₀ (pow_pos (tz m).1.pos 2).ne', Cone.scale_one]
    · rw [eeq]
      exact e.injOn.mono (fun _ m => (sub m.2).2.2.2)

  -- Use the match also to ensure valid threading.
  have m : Match W Z (R ∩ D) := by
    have both {x} (m : x ∈ R ∩ D) :=
      aligned_agree h ((sub m.1.2).1.mono fun _ t => t.1) m.2
    refine ⟨fun _ m => (both m).1, fun _ _ => rfl, fun _ m => (both m.1).2 ?_⟩
    exact ((face s.pane.toBasic (paneTube s.pane) m.1.1).mpr m.2).2
  obtain ⟨S, ps, sr, pane⟩ := pane_of_match s (h.target.toGood.transfer basic emb) m
  have agree {x} (m : x ∈ S ∩ D) := (tz (sr.subset m.1)).1.agree m.2
  exact ⟨Z, S, y, ps, sr.trans ro, pane, m.mono (inter_subset_inter_left _ sr.subset),
    emb.restrict sr.subset subset_rfl, rfl, fun _ m => (agree m).1, fun _ m => (agree m).2.1⟩

include h in
/-- Extend near the pair, agreeing on the required past set. -/
theorem Overlap.through [Gauge.SheetAPI] [Gauge.LiftAPI] [Gauge.PlateAPI] [Gauge.ThreadAPI]
    [CEFE.TransformAPI] [Propagation] [Lor.LimitAPI] :
    ∃ S y, p ∈ S ∧ RelOpen S U ∧ W.Emb Y ∞ S T y ∧
      y p = q ∧ S ∩ D ⊆ E ∧ EqOn y f (S ∩ D) := by
  obtain ⟨Z, R, y, pr, ro, pane, m, emb, yp, sub, eq⟩ := h.align
  obtain ⟨S, g, sr, ps, eg, gp, agree⟩ := cross (h.toSpike.restrict ro pr) pane m
  refine ⟨S, y ∘ g, ps, sr.trans ro, emb.comp eg (h.pane.toBasic.mono (sr.trans ro)),
    by simp only [Function.comp_apply, gp, yp],
    fun _ h => sub ⟨sr.subset h.1, h.2⟩, ?_⟩
  exact fun _ h =>
    let m := And.intro (sr.subset h.1) h.2
    (congr_arg y (agree ⟨h.1, m⟩)).trans (eq m)

end Through

/-! ## Working in charts -/

variable {M N : Mfd 4} {W : Wall M} {X : Wall N} {A Y : Wall (flat 4)}
    {U D P : Set M} {T Q : Set N} {S C : Set (V 4)} {x : M} {y : N}
    {a : V 4 → M} {b g : V 4 → N} {p q : V 4} {f : M → N}
    {σ : V 3 → M} {τ : V 3 → N} {z : V 3}

lemma straighten [CurvatureAPI] [Lor.PathCalc] [PaneAPI]
    (t : ℝ) (h : W.Local ∞ U) (m : σ z ∈ U)
    (c : ∀ᶠ w in 𝓝 z, CdAt (flat 3) M ∞ σ w)
    (pos : (W.h.first (flat 3) σ z).PosDef)
    (align : ∀ᶠ w in 𝓝 z, 0 ≤ W.Ω (σ w) ↔ w ∈ disk) :
    ∃ A : Wall (flat 4), ∃ S a, tx t z ∈ S ∧ A.Pane ∞ S ∧
      A.Emb W ∞ S U a ∧ a ∘ tx t =ᶠ[𝓝 z] σ := by
  obtain ⟨A, S, a, mem, ro, good, tp, tm, e, eq⟩ :=
    h.straighten m c pos align t (l := ∞) (by decide) le_rfl
  obtain ⟨S', m', sub, pane⟩ := good.pane_near (singleton_subset_iff.mpr mem) ro
    (by rintro _ rfl; exact tp) (by rintro _ rfl; exact tm)
  exact ⟨A, S', a, m' rfl, pane, e.restrict sub subset_rfl, eq⟩

lemma chart [CurvatureAPI] [Lor.PathCalc] [PaneAPI]
    (h : W.Local ∞ U) (m : x ∈ U) (hp : P ∈ 𝓝[U] x) :
    ∃ A : Wall (flat 4), ∃ S a p, p ∈ S ∧ A.Pane ∞ S ∧
      A.Emb W ∞ S U a ∧ a p = x ∧ 0 < p 0 ∧ MapsTo a S P := by
  obtain ⟨O, sub, op, mx⟩ := mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp hp)
  have w := h.mono ((RelOpen.refl U).inter_open op)
  have m' : x ∈ U ∩ O := ⟨m, mx⟩
  obtain ⟨z, -, σ, rfl, pos, c, align⟩ := w.exists_aligned m'
  obtain ⟨A, S, a, mem, pane, e, eq⟩ := straighten 1 w m' c pos align
  refine ⟨A, S, a, _, mem, pane, e.restrict subset_rfl inter_subset_left, eq.eq_of_nhds,
    zero_lt_one, fun _ h => ?_⟩
  obtain ⟨m, mx⟩ := e.maps pane.toBasic h
  exact sub mx m

lemma descend (w : W.Basic ∞ U) (s : A.Basic ∞ S)
    (e : A.Emb W ∞ S U a) (j : A.Emb X ∞ S T g) :
    RelOpen (a '' S) U ∧ ∃ f, W.Emb X ∞ (a '' S) T f ∧ EqOn (f ∘ a) g S := by
  have o := e.relOpen_image s w
  obtain ⟨r, i, inv⟩ := e.exists_inverse s w
  exact ⟨o, _, j.comp i (w.mono o), fun _ h => congr_arg g (inv h)⟩

/-! ## Controlling inverse overlap -/

lemma reach [Lor.PathCalc] {F : Set (V 4)} (pane : A.Pane ∞ S) (ps : p ∈ S)
    (o : RelOpen C S) (ax : ∀ᶠ t in 𝓝[<] (p 0), tx t (sp p) ∈ C)
    (sub : F ⊆ S) (past : A.h.PastSet S F) :
    ∀ᶠ q in 𝓝 p, q ∈ F → ∃ K, K ⊆ F ∧ q ∈ K ∧ IsPreconnected K ∧ (K ∩ C).Nonempty := by
  have txlim : Tendsto (fun z => tx z.1 z.2) (𝓝 (p 0, sp p)) (𝓝 p) := by
    simpa only [tx_sp] using (continuous_fst.tx continuous_snd).tendsto (p 0, sp p)
  obtain ⟨_, n, B, b, box⟩ := mem_nhds_prod_iff.mp (txlim.eventually
    (eventually_nhdsWithin_iff.mp (pane.tube.mem _ ps)))
  obtain ⟨l, u, m, i⟩ := mem_nhds_iff_exists_Ioo_subset.mp n
  obtain ⟨r, rc, ri, lt⟩ := (ax.and
    (((isOpen_Ioo.eventually_mem m).filter_mono nhdsWithin_le_nhds).and
      eventually_mem_nhdsWithin)).exists
  have base := eventually_nhdsWithin_iff.mp ((o.trans pane.tube).mem _ rc)
  apply columns (Ioo_mem_nhds lt m.2)
  have spatial : Continuous (tx (n := 3) r) := continuous_const.tx continuous_id
  filter_upwards [b, (spatial.tendsto _).eventually base] with x xb base t ti tf
  have le := ti.1.le
  have xt (s) : tx s x ∈ tube := tx_mem_tube.mpr
    (tx_mem_tube.mp (pane.tube.subset (sub tf)))
  refine ⟨(fun s => tx s x) '' Icc r t, ?_, mem_image_of_mem _ (right_mem_Icc.mpr le),
    isPreconnected_Icc.image _ (continuous_id.tx continuous_const).continuousOn,
    _, mem_image_of_mem _ (left_mem_Icc.mpr le), base (xt _)⟩
  rintro _ ⟨s, m, rfl⟩
  refine past (along pane m.2 fun v n => ?_) tf
  have vi := i (show v ∈ Ioo l u from
    ⟨ri.1.trans_le (m.1.trans n.1), n.2.trans_lt ti.2⟩)
  exact box (a := (v, x)) ⟨vi, xb⟩ (xt v)

/-- Suppose g, expressed on the source chart, already agrees with f
on the overlap. Using the target past assumption, nearby points
returning to the overlap necessarily started in the overlap. -/
lemma no_return [Lor.PathCalc] [Lor.GeoAPI]
    (w : W.Basic ∞ U) (n : X.Basic ∞ T)
    (od : RelOpen D U) (hf : W.Emb X ∞ D T f)
    (pane : A.Pane ∞ S) (ps : p ∈ S)
    (e : A.Emb W ∞ S U a) (j : A.Emb X ∞ S T g)
    (gm : MapsTo g S Q) (past : X.h.PastSet Q (f '' D))
    (ax : ∀ᶠ t in 𝓝[<] (p 0), a (tx t (sp p)) ∈ D)
    (eq : EqOn g (f ∘ a) (S ∩ a ⁻¹' D)) :
    ∀ᶠ q in 𝓝 p, q ∈ S → g q ∈ f '' D → a q ∈ D := by
  let F := S ∩ g ⁻¹' (f '' D)
  have : Nonempty M.carrier := ⟨a p⟩
  have s := pane.toBasic
  have o := od.preimage e.cdNear.cdOn.continuousOn (e.maps s)
  have of' : RelOpen F S := (hf.relOpen_image (w.mono od) n).preimage
    j.cdNear.cdOn.continuousOn (j.maps s)
  have sf := s.mono of'
  have pf : A.h.PastSet S F := fun _ _ c m =>
    ⟨c.left_mem, past (j.map_causal' s n subset_rfl gm c) m.2⟩
  have ax' : ∀ᶠ t in 𝓝[<] (p 0), tx t (sp p) ∈ S ∩ a ⁻¹' D := by
    filter_upwards [ax, axis pane ps] with t m c using ⟨c.1.left_mem, m⟩
  obtain ⟨r, i, inv⟩ := hf.exists_inverse (w.mono od) n
  have comp := i.comp (j.mono of'.subset (fun _ m => m.2)) sf
  filter_upwards [reach pane ps o ax' of'.subset pf] with q h qs qf
  have m : q ∈ F := ⟨qs, qf⟩
  obtain ⟨K, sub, mq, conn, z, mz, zc⟩ := h m
  have ez : a =ᶠ[𝓝[F] z] r ∘ g := by
    rw [of'.nhds_eq (sub mz)]
    filter_upwards [o.mem z zc] with v vc
    rw [Function.comp_apply, eq vc, Function.comp_apply, inv vc.2]
  have eq' := (e.restrict of'.subset subset_rfl).rigid
    (comp.restrict subset_rfl od.subset).toImm sf w sub conn mz ez mq
  rw [eq'.self_of_nhdsWithin m]
  exact comp.maps sf m

/-! ## Vertical continuation for general walls -/

/-- Express the input spike overlap in a target pane. -/
lemma lift_overlap [Lor.PathCalc]
    (s : Spike A S C p)
    (n : X.Basic ∞ T) (j : A.Imm X ∞ C T g)
    {B : Set (V 4)} (pane : Y.Pane ∞ B)
    (e : Y.Emb X ∞ B T b) (m : q ∈ B)
    (lim : Tendsto (fun t => g (tx t (sp p))) (𝓝[<] (p 0)) (𝓝 (b q))) :
    ∃ E g', Overlap A Y S C E B g' p q ∧ EqOn (b ∘ g') g E := by
  have o := e.relOpen_image pane.toBasic n
  have c := s.pane.toBasic.mono s.ro
  let E := C ∩ g ⁻¹' (b '' B)
  have ro := o.preimage j.cdNear.cdOn.continuousOn (j.maps c)
  obtain ⟨r, i, inv⟩ := e.exists_inverse pane.toBasic n
  have eq : EqOn (b ∘ (r ∘ g)) g E := by
    rintro u ⟨-, v, mv, eq⟩
    change b (r (g u)) = g u
    rw [← eq, inv mv]
  have mb := mem_image_of_mem b m
  refine ⟨E, r ∘ g, ⟨s, pane, m, ro, i.toImm.comp
    (j.mono inter_subset_left (fun _ h => h.2)) (c.mono ro), ?_, ?_, ?_⟩, eq⟩
  · intro u mu v mv cl
    refine ⟨mu, v, mv, tendsto_nhds_unique_of_frequently_eq
      ((e.cdAt_one mv).continuousAt.tendsto.comp (continuous_snd.tendsto (u, v)))
      ((j.cdAt_one mu).continuousAt.tendsto.comp (continuous_fst.tendsto (u, v)))
      ((mem_closure_iff_frequently.mp cl).mono ?_)⟩
    rintro _ ⟨z, m, rfl⟩
    exact eq m
  · filter_upwards [s.axis_mem,
      lim.eventually (eventually_nhdsWithin_iff.mp (o.mem _ mb))]
      with t m h using ⟨m, h (j.maps c m)⟩
  · simpa only [inv m] using! (i.cdAt_one mb).continuousAt.tendsto.comp lim

/-- Pull overlap and causal hypotheses into a pane. -/
lemma lift_spike [Lor.PathCalc]
    (w : W.Basic ∞ U) (od : RelOpen D U)
    (past : W.h.PastSet P D)
    (strict : {z | W.h.Causal P z (a p) ∧ z ≠ a p} ⊆ D)
    (lim : Tendsto f (𝓝[{z | W.h.Causal P z (a p) ∧ z ≠ a p}] (a p)) (𝓝 y))
    (pane : A.Pane ∞ S) (e : A.Emb W ∞ S U a) (ma : MapsTo a S P)
    (ps : p ∈ S) (pos : 0 < p 0) :
    Spike A S (S ∩ a ⁻¹' D) p ∧
      Tendsto (fun t => f (a (tx t (sp p)))) (𝓝[<] (p 0)) (𝓝 y) := by
  have o := od.preimage e.cdNear.cdOn.continuousOn (e.maps pane.toBasic)
  have map {u v} (c : A.h.Causal S u v) := e.map_causal' pane.toBasic w subset_rfl ma c
  have map' {u} (h : A.h.Causal S u p ∧ u ≠ p) :=
    And.intro (map h.1) (mt (e.injOn h.1.left_mem ps) h.2)
  refine ⟨⟨pane, o, ps, pos, (fun _ _ c h => ⟨c.left_mem, past (map c) h.2⟩),
    fun _ h => ⟨h.1.left_mem, strict (map' h)⟩⟩, lim.comp (tendsto_nhdsWithin_iff.mpr ?_)⟩
  exact ⟨(e.cdAt_one ps).continuousAt.tendsto.comp (axis_limit.mono_left nhdsWithin_le_nhds),
    (axis pane ps).mono fun _ h => map' h⟩

theorem vertical [PaneAPI] [Lor.PathCalc] [GeometryAPI] [GaugeAPI] [CurvatureAPI]
    [Gauge.SheetAPI] [Gauge.LiftAPI] [Gauge.PlateAPI] [Gauge.ThreadAPI]
    [CEFE.TransformAPI] [Propagation] [Lor.LimitAPI] [Lor.GeoAPI] : Wall.VerticalAPI where
  vertical {M N W X U D P T Q x y f} w n od hf mx my hp hq past past' strict lim := by
    obtain ⟨A, S, a, p, ps, pane, e, rfl, pos, ma⟩ := chart w mx hp
    obtain ⟨Y, B, b, q, mq, nb, eb, rfl, -, mb⟩ := chart n my hq
    obtain ⟨s, lim'⟩ := lift_spike w.toBasic od past strict lim pane e ma ps pos
    have emb := hf.comp (e.mono s.ro.subset (fun _ h => h.2)) (pane.toBasic.mono s.ro)
    obtain ⟨E, g, h, eq⟩ := lift_overlap s n.toBasic emb.toImm nb eb mq lim'
    obtain ⟨C, i, pc, o, ei, ip, sub, ie⟩ := h.through
    have agree : EqOn (b ∘ i) (f ∘ a) (C ∩ a ⁻¹' D) := by
      intro u m
      have m' := And.intro m.1 (And.intro (o.subset m.1) m.2)
      exact (congr_arg b (ie m')).trans (eq (sub m'))
    have pane' := (s.restrict o pc).pane
    have ea := e.restrict o.subset subset_rfl
    have j := eb.comp ei pane'.toBasic

    obtain ⟨O, safe, op, po⟩ := mem_nhds_iff.mp
      (no_return w.toBasic n.toBasic od hf pane' pc ea j
        (mb.comp (ei.maps pane'.toBasic)) past' (s.axis_mem.mono fun _ m => m.2) agree)
    have ro := (RelOpen.refl C).inter_open op
    obtain ⟨open', m, em, me⟩ := descend w.toBasic (pane'.toBasic.mono ro)
      (ea.restrict ro.subset subset_rfl) (j.restrict ro.subset subset_rfl)
    refine ⟨a '' (C ∩ O), m, ⟨p, ⟨pc, po⟩, rfl⟩, open', em, (me ⟨pc, po⟩).trans (congr_arg b ip), ?_, ?_⟩
    · rintro _ ⟨⟨u, hu, rfl⟩, d⟩
      exact (me hu).trans (agree ⟨hu.1, d⟩)
    · rintro _ ⟨u, hu, rfl⟩
      rw [show m (a u) = _ from me hu]
      exact ⟨safe hu.2 hu.1, fun d => ⟨_, d, (agree ⟨hu.1, d⟩).symm⟩⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Vertical.vertical

/-! ## Adhesion at a spacelike section -/

lemma lower (ro : RelOpen S tube) (m : tx 0 z ∈ S) :
    ∀ᶠ u in 𝓝[disk] z, tx 0 u ∈ S := by
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [((cd_tx (k := 0) 0 z).continuousAt.eventually
    (eventually_nhdsWithin_iff.mp (ro.mem _ m)))] with u h d using h (tx_mem_tube.mpr d)

lemma data_in_chart [SurfaceAPI] (w : W.Basic ∞ U) (pane : A.Pane ∞ S)
    (i : A.Imm W ∞ S U a) (m : tx 0 z ∈ S)
    (eq : a ∘ tx 0 =ᶠ[𝓝 z] σ) :
    ∀ᶠ u in 𝓝[interior disk] z,
      A.floorData u = ((W.data σ).h u, (W.data σ).k u) := by
  filter_upwards [(lower pane.tube m).filter_mono (nhdsWithin_mono _ interior_subset),
    eq.eventually_nhds.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
    with u m e d
  have mi : tx 0 u ∈ interior S := by
    rw [pane.tube.interior_eq]
    exact ⟨m, mem_interior_tube.mpr (by rwa [sp_tx])⟩
  have e : a ∘ tx 0 =ᶠ[𝓝 u] σ := e
  rw [Wall.data_h d, Wall.data_k d,
    ← Lor.first_congr (M := flat 3) (g := W.g) .rfl e,
    ← Lor.dataK_congr (M := flat 3) (g := W.g) .rfl e]
  exact Prod.ext (i.phys.first_comp (cd_tx 0 u) mi).symm
    ((i.phys.of_le pane.one_le).dataK_comp (w.phys.of_le pane.one_le) (cd_tx 0 u)
      mi (Wall.spacelike_phys (pane.spacelike _ _ m))).symm

lemma mark_in_chart (pane : A.Pane ∞ S) (i : A.Imm W ∞ S U a)
    (m : tx 0 z ∈ S) (eq : a ∘ tx 0 =ᶠ[𝓝 z] σ) :
    ∀ᶠ u in 𝓝[disk] z, u ⬝ᵥ u = 1 → A.mark (tx 0 u) = W.mark (σ u) := by
  filter_upwards [lower pane.tube m, eq.filter_mono nhdsWithin_le_nhds]
    with u m e sphere
  rcases pane.dichotomy m with mi | mf
  · have d := mem_interior_tube.mp (interior_mono pane.tube.subset mi)
    rw [sp_tx] at d
    exact ((diskZ_pos.mpr d).ne' (diskZ_zero.mpr sphere)).elim
  · rw [← e]; exact (i.mark mf).symm

variable {B : Set (V 3)}

lemma adhere_here [PaneAPI] [SurfaceAPI] [Lor.PathCalc] [CurvatureAPI] [AdhesionAPI]
    (s : W.Section ∞ B σ) (t : X.Section ∞ B τ)
    (w : W.Local ∞ U) (n : X.Local ∞ T)
    (face : ∀ θ : sph 2, θ.val ∈ B → W.Ω (σ θ.val) = 0)
    (face' : ∀ θ : sph 2, θ.val ∈ B → X.Ω (τ θ.val) = 0)
    (first : EqOn (W.data σ).h (X.data τ).h B)
    (second : EqOn (W.data σ).k (X.data τ).k B)
    (mark : ∀ θ : sph 2, θ.val ∈ B → W.rim σ θ = X.rim τ θ)
    (zd : z ∈ disk) (margin : B ∈ 𝓝[disk] z)
    (mz : σ z ∈ U) (mz' : τ z ∈ T) :
    ∃ f, W.ImmHere X ∞ U T f (σ z) ∧ f ∘ σ =ᶠ[𝓝[disk] z] τ := by
  have m := mem_of_mem_nhdsWithin zd margin
  obtain ⟨A, S, a, mz, pane, i, eq⟩ := straighten 0 w mz
    (s.cd.eventually m) (s.spacelike _ m) (s.align zd margin face)
  obtain ⟨Y, C, b, mz', pane', j, eq'⟩ := straighten 0 n mz'
    (t.cd.eventually m) (t.spacelike _ m) (t.align zd margin face')
  have data : A.floorData =ᶠ[𝓝[interior disk] z] Y.floorData := by
    filter_upwards [data_in_chart w.toBasic pane i.toImm mz eq,
      data_in_chart n.toBasic pane' j.toImm mz' eq',
      nhdsWithin_mono _ interior_subset margin] with u e e' m
    rw [e, e', first m, second m]
  have marks : ∀ᶠ u in 𝓝 z, u ⬝ᵥ u = 1 → A.mark (tx 0 u) = Y.mark (tx 0 u) := by
    filter_upwards [eventually_nhdsWithin_iff.mp
      ((mark_in_chart pane i.toImm mz eq).and
        ((mark_in_chart pane' j.toImm mz' eq').and
          (show ∀ᶠ u in 𝓝[disk] z, u ∈ B from margin)))]
      with u h sphere
    let θ : sph 2 := ⟨u, sphere⟩
    obtain ⟨e, e', m⟩ := h (sphere_mem_disk θ)
    rw [e sphere, e' sphere]
    exact mark θ m

  obtain ⟨D, g, m, sub, ro, k, on_cut⟩ := pane.adhere pane' mz mz' data marks
  have basic := pane.toBasic.mono (ro.mono sub pane.tube.subset)
  obtain ⟨o, f, emb, fe⟩ := descend w.toBasic basic (i.restrict sub subset_rfl)
    (j.comp k basic)
  refine ⟨f, ⟨_, o, ⟨_, m, eq.eq_of_nhds⟩, emb.toImm⟩, ?_⟩
  filter_upwards [lower ro m, eq.filter_mono nhdsWithin_le_nhds,
    eq'.filter_mono nhdsWithin_le_nhds] with u m e e'
  rw [Function.comp_apply, ← e, ← e']
  exact (fe m).trans (congr_arg b (on_cut _ m))

lemma section_limit (s : W.Section ∞ B σ) (ms : MapsTo σ B U)
    (zd : z ∈ disk) (margin : B ∈ 𝓝[disk] z) :
    Tendsto σ (𝓝[disk] z) (𝓝[U] (σ z)) :=
  tendsto_nhdsWithin_iff.mpr
    ⟨(s.cdAt_one (mem_of_mem_nhdsWithin zd margin)).continuousAt.continuousWithinAt,
      mem_of_superset margin ms⟩

lemma unique_adhesion [SurfaceAPI] [Lor.GeoAPI] {f' : M → N}
    (s : W.Section ∞ B σ) (ms : MapsTo σ B U)
    (zd : z ∈ disk) (margin : B ∈ 𝓝[disk] z)
    (w : W.Basic ∞ U) (n : X.Basic ∞ T)
    (i : W.ImmHere X ∞ U T f (σ z))
    (j : W.ImmHere X ∞ U T f' (σ z))
    (eq : f ∘ σ =ᶠ[𝓝[disk] z] f' ∘ σ) :
    f =ᶠ[𝓝[U] (σ z)] f' := by
  obtain ⟨P, op, mp, i⟩ := i
  obtain ⟨R, or', mr, j⟩ := j
  have r := op.inter or'
  have c := (w.mono r).component (σ z)
  have m := (c.trans r).mem _ (mem_connectedComponentIn ⟨mp, mr⟩)
  -- Find an interior point of agreement in this component.
  have good : ∀ᶠ u in 𝓝[disk] z, u ∈ B ∧
      σ u ∈ connectedComponentIn (P ∩ R) (σ z) ∧ (f ∘ σ) u = (f' ∘ σ) u :=
    (show ∀ᶠ u in 𝓝[disk] z, u ∈ B from margin).and
      (((section_limit s ms zd margin).eventually m).and eq)
  have cl : z ∈ closure (interior disk) := by rwa [closure_interior_disk]
  obtain ⟨u, mi, hu⟩ := ((mem_closure_iff_frequently.mp cl).and_eventually
    (eventually_nhdsWithin_iff.mp good).eventually_nhds).exists
  have hu' := (hu.and (isOpen_interior.eventually_mem mi)).mono
    (fun _ h => h.1 (interior_subset h.2))
  have ub : u ∈ interior B := mem_interior_iff_mem_nhds.mpr (hu'.mono fun _ h => h.1)
  exact ((i.restrict (c.subset.trans inter_subset_left) subset_rfl).eqOn_of_section
    (j.restrict (c.subset.trans inter_subset_right) subset_rfl) (w.mono (c.trans r)) n
    isPreconnected_connectedComponentIn s ub hu'.self_of_nhds.2.1
    (hu'.mono fun _ h => h.2.2)).eventuallyEq_of_mem m

theorem adhere [PaneAPI] [SurfaceAPI] [Lor.PathCalc] [CurvatureAPI]
    [AdhesionAPI] [Lor.GeoAPI] : Wall.AdhereAPI where
  adherePart {M N W X σ τ B K} s t face face' first second mark disk' compact sub margin := by
    obtain ⟨U, w, ms⟩ := s.around
    obtain ⟨T, n, mt⟩ := t.around
    have ms := mapsTo_iff_image_subset.mpr ms
    have mt := mapsTo_iff_image_subset.mpr mt
    have zd {z} (hz : z ∈ K) := disk' (sub hz)
    have lim {z} (hz : z ∈ K) := section_limit s ms (zd hz) (margin _ hz)
    have loc {z} (hz : z ∈ K) := adhere_here s t w n face face' first second mark
      (zd hz) (margin _ hz) (ms (sub hz)) (mt (sub hz))
    let P x f := W.ImmHere X ∞ U T f x ∧ ∀ z ∈ K, σ z = x → f ∘ σ =ᶠ[𝓝[disk] z] τ
    have ex : ∀ x ∈ σ '' K, ∃ f, ∀ᶠ y in 𝓝[σ '' K] x, P y f := by
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨f, i, e⟩ := loc hz
      refine ⟨f, ?_⟩
      have stay : ∀ᶠ u in 𝓝[B] z, f ∘ σ =ᶠ[𝓝[disk] u] τ := by
        filter_upwards [(eventually_nhdsWithin_iff.mp e).eventually_nhds.filter_mono
          nhdsWithin_le_nhds] with u near using eventually_nhdsWithin_iff.mpr near
      have nearby := s.localize (sub hz) stay
      have inside : σ '' K ⊆ U := (ms.mono_left sub).image_subset
      filter_upwards [nearby.filter_mono nhdsWithin_le_nhds,
        i.eventually.filter_mono (nhdsWithin_mono _ inside)] with y near i
      exact ⟨i, fun _ hu => near _ (sub hu)⟩
    have unique : ∀ x ∈ σ '' K, ∀ f g, P x f → P x g → f =ᶠ[𝓝[U] x] g := by
      rintro _ ⟨z, hz, rfl⟩ f g i j
      exact unique_adhesion s ms (zd hz) (margin _ hz) w.toBasic n.toBasic i.1 j.1
        ((i.2 _ hz rfl).trans (j.2 _ hz rfl).symm)
    have : Nonempty N.carrier := ⟨τ 0⟩
    obtain ⟨f, R, o, sub', i, glued⟩ :=
      Wall.glue_imm w.toBasic n.toBasic P ex (fun _ _ _ h => h.1) unique
    have eq : ∀ z ∈ K, f ∘ σ =ᶠ[𝓝[disk] z] τ := by
      intro z hz
      have m := mem_image_of_mem σ hz
      obtain ⟨g, hg⟩ := ex _ m
      have h := hg.self_of_nhdsWithin m
      exact ((glued _ m _ h).comp_tendsto (lim hz)).trans (h.2 _ hz rfl)
    refine ⟨f, i.copy (w.mono o) n sub' (s.mono compact sub).isCompact_image ?_, eq⟩
    have hit {z} (hz : z ∈ K) : f (σ z) = τ z := (eq _ hz).self_of_nhdsWithin (zd hz)
    rintro _ ⟨z, hz, rfl⟩ _ ⟨y, hy, rfl⟩ e
    rw [hit hz, hit hy] at e
    rw [t.injOn (sub hz) (sub hy) e]

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Vertical.adhere

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Vertical
