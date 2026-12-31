module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Saltbox.ThirdRibbonTubeCruise
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorPull4
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.ThirdLensTurn

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Shutter
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Ixt
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdRibbonTubeBuilder
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorIdentities
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorNaturality
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.TensRing.GeoTensorTactic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Coord.GeoGeodesicCoordNull
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort

/-!
# Axis geometry of a guided tube

In a planning context `c`, at tuners `S`, take the prescribed tube,
near the bend. Physical host metric. The **axis** is the sheet
(tube coordinates `ax u t`, `t` near zero); the **guide** has `t=0`.
Spatial here means non-`u` (screen slots `tx i`, ruling slot 3).

Exact geometry:

* On the axis (`Stage`):
  tube position corresponds to `mark` in the aiming chart;
  with a working inverse, first aiming coordinate (with translation) agrees even
  to first jet with `u`, by momentum identification (`Stage.readout`).
* Spatial coordinate columns into master:
  screen, parallel along the ruling;
  affine null velocity times a lapse.
  Pure quadratic wall around the axis (`Stage.round`).
* On the guide: this and clock correction give
  second-order Fermi condition. ODE gives connection along
  the guide (`Stage.force`). Also formulas for spin
  (mixed connection) and tidal Hessian.

Estimates: under season hypotheses, all this applies on the shutter.

* `Bank` near waist, `Pool` on axis.
* Fermi output for annulus estimates.
* On guide: spin bounded except mapping screen to ruling; also
  a special Hessian bound where shutter density ≤ 1.
  Outputs: poise for tuning; sheet geometry for lens analysis.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Saltbox

set_option autoImplicit false

public section
noncomputable section

open scoped Accelerate FastAdditive SpaceMemo
open StableAttractors.Extensions
open scoped Dominance

open Ribbon DraftPlan Deck Set _root_.Filter _root_.Function Topology

open Coord
open Rig (quadStep)

/-! ## Column calculus -/

section
variable {F : X 4 → X 4} {g : X 4 → Mat 4} {x : X 4}
  {t : ℝ} {p : ℝ → X 4} {v w : X 4} {i j : Fin 4}

structure ChartOK (F : X 4 → X 4) (g : X 4 → Mat 4) (x : X 4) : Prop where
  reg : CAt 3 F x
  det : (jac F x).det ≠ 0
  metric : MetricAt 2 g (F x)

namespace ChartOK

lemma two (h : ChartOK F g x) : CAt 2 F x := h.reg.of_le (by norm_num)

lemma one (h : ChartOK F g x) : MetricAt 1 g (F x) := h.metric.lower (by decide)

lemma diff (h : ChartOK F g x) : DifferentiableAt ℝ F x := h.reg.differentiableAt (by norm_num)

lemma pull (h : ChartOK F g x) : MetricAt 2 (pullMetric F g) x :=
  h.metric.pull h.reg h.det

lemma symm (h : ChartOK F g x) (k) : (christ (pullMetric F g) x k).Symm :=
  christ_symm (h.pull.lower (by decide)) k

/-- Along a curve with velocity the i axis, covariant derivative of
a multiple of the jth column in master coordinate basis. If its
components in the column basis are w, read w in the pullback chart. -/
lemma column_weight {a : ℝ → ℝ} (hp : HasDerivAt p (axis (X 4) i) t)
    (h : ChartOK F g (p t))
    (hv : CovAt g (F (p t)) ((jac F (p t)).tp i)
      (fun s => a s • (jac F (p s)).tp j) ((jac F (p t)).mv w) univ t) :
    deriv a t • axis (X 4) j + a t • (fun k => christ (pullMetric F g) (p t) k i j) = w := by
  have hc : CovAt (pullMetric F g) (p t) (axis _ i) (fun s => a s • axis _ j) w univ t :=
    (covAt_pull h.two h.det h.one hp.hasDerivWithinAt).mpr (by
      simpa only [Mat.mv_smul, mv_axis] using hv)
  simp only [CovAt, hasDerivWithinAt_univ, Mat.mv_smul, hasDerivAt_pi, Pi.sub_apply,
    Pi.smul_apply, conn_mv, Mat.bil_axis_axis] at hc
  rw [← eq_sub_iff_add_eq]
  funext k
  exact (deriv_mul_const_field (axis (X 4) j k)).symm.trans (hc k).deriv

/-- Read `Γ_ij` by covariantly differentiating coordinate column `j`
along a curve with velocity the `i` axis. -/
lemma column_conn (hp : HasDerivAt p (axis (X 4) i) t)
    (h : ChartOK F g (p t))
    (hv : CovAt g (F (p t)) ((jac F (p t)).tp i)
      (fun s => (jac F (p s)).tp j) ((jac F (p t)).mv w) univ t)
    (k : Fin 4) :
    christ (pullMetric F g) (p t) k i j = w k := by
  have hh := h.column_weight (a := fun _ => 1) (w := w) (j := j) hp (by simpa)
  simpa using congrFun hh k

lemma parallel (hp : HasDerivAt p (axis (X 4) i) t)
    (h : ChartOK F g (p t))
    (hv : CovAt g (F (p t)) ((jac F (p t)).tp i)
      (fun s => (jac F (p s)).tp j) 0 univ t)
    (k : Fin 4) :
    christ (pullMetric F g) (p t) k i j = 0 :=
  h.column_conn hp (w := 0) (by simpa only [Mat.mv_zero]) k

end ChartOK

lemma adjust_cov {a b : ℝ → X 4} (ha : CovAt g x v a w univ t)
    (he : b =ᶠ[𝓝 t] a) : CovAt g x v b w univ t :=
  ha.congr (mem_univ _) (by simpa using he.symm)

end

/-! ## Second-order Fermi condition from the quadratic wall -/

section
variable {F : X 4 → X 4} {g : X 4 → Mat 4} {y : X 4} {u t : ℝ} {e : Mat 4 2}

/-- In transverse coordinates, the chart is a quadratic pseudo-exponential
centered at `y`, with linear part `e`. Thus transverse-transverse
Christoffels vanish at center (`flat`). -/
structure Round (F : X 4 → X 4) (g : X 4 → Mat 4) (y : X 4) (u t : ℝ) (e : Mat 4 2)
    : Prop extends ChartOK F g (ax u t) where
  shape (x : X 2) : F (ixt u x t) = quadStep g y (e.mv x)

namespace Round
variable (h : Round F g y u t e)
include h

lemma center : F (ax u t) = y := by simp [ax, h.shape, quadStep]

lemma side (x : X 2) (hd : DifferentiableAt ℝ F (ixt u x t)) (i) :
    (jac F (ixt u x t)).tp (tx i) = e.tp i - (conn g y (e.mv x)).mv (e.tp i) := by
  refine (hd.along_path (hasDerivAt_ixt_tx u x t i 0) (by simp)).unique ?_
  simp only [h.shape, Mat.mv_add, Mat.mv_smul, mv_axis]
  exact quad_deriv g y _ _ (conn_symm (h.center ▸ h.one) ..)

lemma axes (i) : (jac F (ax u t)).tp (tx i) = e.tp i := by
  simpa [conn_zero] using! h.side 0 h.diff i

lemma flat (k i j) :
    christ (pullMetric F g) (ax u t) k (tx i) (tx j) = 0 := by
  let p := fun s : ℝ => ixt u (s • axis (X 2) i) t
  have hp : HasDerivAt p (axis (X 4) (tx i)) 0 := tx_line u t i
  have he : p 0 = ax u t := by simp [p, ax]
  have hs : ChartOK F g (p 0) := he.symm ▸ h.toChartOK
  rw [← he]
  apply hs.parallel hp
  unfold CovAt
  simp only [he, h.axes, h.center, zero_sub, hasDerivWithinAt_univ]
  apply (hasDerivAt_affine (e.tp j) _ 0).congr_of_eventuallyEq
  filter_upwards [hp.continuousAt.eventually (hs.two.ev (by simp))] with s hd
  unfold p
  rw [h.side _ (hd.diff (by decide)), Mat.mv_smul, mv_axis,
    conn_smul, Mat.smul_mv, smul_neg, sub_eq_add_neg]

end Round

end

/-! ## Regime on the axis -/

section
open scoped PD TensRing
variable [Epoch] [Cur]

@[expose] section
variable (c : Context) (S : Context.State) (O : Mat 2)

/-! Two coordinate systems, each mapping into master:

* Tube coordinates via `chart`, allowing any orthogonal change of
  transverse basis `O`;
* Aiming coordinates via `endpoint`.

We follow `ax u t` in tube coordinates, corresponding to `mark` in aiming
(`slot` is mixed clock). Thus for `u` fixed, along a ruling.
`face` is the built-in lifted screen in master, rotated by `O`. -/

def chart : X 4 → X 4 := (c.tube S).mapX O

def slot (u t : ℝ) := (c.seed S).slide c.span u t

def shift (x : X 4) (s : ℝ) : X 4 := ixt (x 0) (xx x) s

def mark (u t : ℝ) := shift (c.posn S u) (slot c S u t)

def lift (u : ℝ) := c.lift (c.posn S u) (c.vector S u)

def face (u t : ℝ) :=
  let x := mark c S u t
  (Rig.screen c.launch (x 3) (c.label x) (lift c S u)).mm O

structure StagePoint (u t : ℝ) : Prop where
  litAt : Lit c (mark c S u t)
  tide : Tide c.launch c.span (c.seed S) u t
  chartOK : ChartOK (c.tube S).emb c.g (ax u t)
  glide : Glides c S u
  spark : Spark c
  floor : ER.Raw.z (c.L.a (c.endpoint (mark c S u t))) = -Pi.single 0 1

/-- In an open regime where both charts work, on a late segment of
the ruling (weight 1, latch frozen, clock covector master time).
Guide solves the ODE. -/
structure Stage (u t : ℝ) : Prop extends StagePoint c S u t where
  surrounds : ∀ᶠ y : ℝ × ℝ in 𝓝 (u, t), StagePoint c S y.1 y.2

end

variable {c : Context} {S : Context.State} {O : Mat 2} {u t : ℝ}

lemma chart_base : chart c S (Mat.one 2) = (c.tube S).emb := by
  funext x; rw [chart, Tube.mapX, turn_one]

omit [Epoch] [Cur] in
lemma turn_ax : turn O (ax u t) = ax u t := by
  rw [turn, ax, xx_ixt, Mat.mv_zero]; rfl

lemma chart_ax :
    chart c S O (ax u t) = (c.tube S).emb (ax u t) := by
  rw [chart, Tube.mapX, turn_ax]

omit [Epoch] [Cur] in
lemma base_orth : orthogonal (Mat.one 2) := by simp [orthogonal]

lemma jac_chart (hd : DifferentiableAt ℝ (c.tube S).emb (ax u t)) :
    jac (chart c S O) (ax u t) = (jac (c.tube S).emb (ax u t)).mm (turnM O) := by
  have h : DifferentiableAt ℝ (c.tube S).emb (turn O (ax u t)) := by rwa [turn_ax]
  simpa only [turn_ax, jac_turn] using! jac_comp h (turn_reg O _ 1).diff1

lemma Stage.det_sq (h : Stage c S u t) (ho : orthogonal O) :
    (jac (chart c S O) (ax u t)).det ^ 2 = (jac (c.tube S).emb (ax u t)).det ^ 2 := by
  have he : (turnM O).det ^ 2 = 1 := by
    simpa [Mat.det_mm, sq] using congrArg Mat.det (turnM_orth O ho)
  rw [jac_chart h.chartOK.diff, Mat.det_mm, mul_pow, he, mul_one]

lemma Stage.turned (h : Stage c S u t) (ho : orthogonal O) :
    ChartOK (chart c S O) c.g (ax u t) where
  reg := (ContDiffAt.comp (f := turn O) _
    (show CAt 3 _ (turn O (ax u t)) from turn_ax.symm ▸ h.chartOK.reg) (turn_reg O _ 3) :)
  det := by
    intro hz
    exact pow_ne_zero 2 h.chartOK.det (by rw [← h.det_sq ho, hz]; norm_num)
  metric := by rw [chart_ax]; exact h.chartOK.metric

lemma mark_label : c.label (mark c S u t) = (c.seed S).label u := by
  simp only [mark, shift, Context.label, dial, ixt_zero, xx_ixt]; rfl

lemma waist_slot :
    slot c S u =ᶠ[𝓝 0] fun t =>
      c.posn S u 3 + c.null (c.posn S u) 0 * t + c.corrected (c.posn S u) * (t ^ 2 / 2) :=
  (Slide.waist c.span shutter_pos).mono fun _ h => h (c.seed S) u

lemma mark_zero : mark c S u 0 = c.posn S u := by
  simp [mark, waist_slot.self_of_nhds, shift, ixt_xx]

lemma Stage.round (h : Stage c S u t) (ho : orthogonal O) :
    Round (chart c S O) c.g (c.endpoint (mark c S u t)) u t (face c S O u t) where
  toChartOK := h.turned ho
  shape x := by
    let m := mark c S u t
    have hw : Rig.weight c.launch (m 3) = 1 :=
      bright (m := c.mast) (by unfold m; linarith only [h.litAt.late])
    change Rig.embedding c.launch c.span (c.seed S) _ = _
    rw [Rig.embedding, turn_zero, turn_last, ixt_zero, ixt_last, xx_turn, xx_ixt]
    rw [← mark_label (t := t)]
    change Rig.sail c.launch (m 3) _ _ _ = _
    rw [Rig.sail, hw, one_smul, sub_self, zero_smul, add_zero]
    simp only [face, Mat.mm_mv]
    rfl

namespace Stage
variable (h : Stage c S u t)
include h

lemma near : ∀ᶠ y : ℝ × ℝ in 𝓝 (u, t), Stage c S y.1 y.2 :=
  h.surrounds.eventually_nhds.mono fun _ hy => ⟨hy.self_of_nhds, hy⟩

lemma nearby : ∀ᶠ v in 𝓝 u, Stage c S v t :=
  (continuousAt_id.prodMk_nhds continuousAt_const).eventually h.near

lemma along : ∀ᶠ r in 𝓝 t, Stage c S u r :=
  (continuousAt_const.prodMk_nhds continuousAt_id).eventually h.near

end Stage

/-! ## Ruling column -/

@[expose] section
variable (c : Context) (S : Context.State)

/-! Affine ruling velocity `wake`. Velocity with respect to tube parameter `t`
thus given by a lapse times this; but first master component
is just the rate of mixed clock `slot`, so `lapse` is given by a quotient.
We then transfer parallel propagation results along the ruling
and read off some Christoffel symbols. -/

def wake (u t : ℝ) := c.null (mark c S u t)

def lapse (u t : ℝ) := deriv (slot c S u) t / wake c S u t 0

def lastColumn (u t : ℝ) := lapse c S u t • wake c S u t

end

lemma same_label (r : ℝ) :
    c.label (mark c S u r) = c.label (mark c S u t) := by rw [mark_label, mark_label]

omit [Epoch] [Cur] in
lemma spindle_mv (L : Launch) (s : ℝ) (w : Wind) (b : X 2) :
    (Rig.spindle L s w).mv b = L.B s w ((Rig.basis L (Rig.latch L s) w).mv b) := by
  let e := Rig.basis L (Rig.latch L s) w
  have he : Rig.spindle L s w = (Mat.ofCLM (L.B s w)).mm e := by
    funext i j
    exact congrFun (Mat.mv_ofCLM (L.B s w) (e.tp j)).symm i
  rw [he, Mat.mm_mv, Mat.mv_ofCLM]

namespace Stage
variable (h : Stage c S u t)
include h

local notation "m" => mark c S u t

lemma lastCol :
    lastColumn c S u t = deriv (slot c S u) t • Deck.tangent c.launch (m 3) (c.label m) := by
  rw [Deck.speed h.litAt.runs, smul_smul]
  have hl : lapse c S u t = deriv (slot c S u) t * fee c m := by
    rw [lapse, wake, div_eq_iff h.litAt.time.ne', mul_assoc, h.litAt.velocity, mul_one]
  rw [lastColumn, hl]; rfl

lemma ride {b : ℝ → X 4}
    (hb : CovAt c.g (c.endpoint m) (Deck.tangent c.launch (m 3) (c.label m)) b 0 univ (slot c S u t)) :
    CovAt c.g (c.endpoint m) (lastColumn c S u t) (b ∘ slot c S u) 0 univ t := by
  rw [h.lastCol]
  simpa using! hb.comp h.tide.diff_t.hasDerivAt.hasDerivWithinAt (mapsTo_univ _ univ)

lemma wake_parallel :
    CovAt c.g (c.endpoint m) (lastColumn c S u t) (wake c S u) 0 univ t := by
  have hw : CovAt c.g (c.endpoint m) (Deck.tangent c.launch (m 3) (c.label m))
      (fun s => Rig.null c.launch s (c.label m)) 0 univ (m 3) := by
    rw [Deck.speed h.litAt.runs]
    have hg : MetricAt 1 c.g (c.endpoint m) :=
      (h.round base_orth).center ▸ (h.turned base_orth).one
    exact h.litAt.runs.nullAt_g.parallel hg
  refine adjust_cov (h.ride hw) (Eventually.of_forall fun r => ?_)
  rw [wake, Context.null, same_label (t := t)]; rfl

lemma face_parallel (i) :
    CovAt c.g (c.endpoint m) (lastColumn c S u t)
      (fun r => (face c S O u r).tp i) 0 univ t := by
  let e := (Rig.basis c.launch c.launch.mid (c.label m)).mv (O.tp i)
  have hh := (h.ride (h.litAt.runs.B_parallel h.litAt.mast e)).add
    (h.wake_parallel.const_smul (O.tp i ⬝ᵥ lift c S u))
  rw [smul_zero, add_zero] at hh
  apply adjust_cov hh
  filter_upwards [h.along] with r hr
  have hl : Rig.latch c.launch (mark c S u r 3) = c.launch.mid := hitch_out hr.litAt.late.le
  dsimp only [face, wake, Context.null]
  rw [← mv_axis, Mat.mm_mv, mv_axis]
  rw [Rig.screen, mv_slide, spindle_mv, hl, same_label (t := t)]
  rfl

lemma normal (i) : (c.G m).bil (wake c S u t) ((face c S O u t).tp i) = 0 :=
  bil_mv_zero (fun j => (h.litAt.dual _).trans (h.litAt.toHigh.normal (lift c S u) j)) (O.tp i)

lemma square_face (ho : orthogonal O) :
    Square (c.G m) (face c S O u t) :=
  turn_square (h.litAt.toHigh.screen (lift c S u)).square ho

variable (ho : orthogonal O)
include ho

lemma on_axis : chart c S O (ax u t) = c.endpoint (mark c S u t) :=
  (h.round ho).center

lemma axis_tx (i) : (jac (chart c S O) (ax u t)).tp (tx i) = (face c S O u t).tp i :=
  (h.round ho).axes i

omit ho in
lemma axis_last : (jac (chart c S O) (ax u t)).tp 3 = lastColumn c S u t := by
  rw [jac_chart h.chartOK.diff, ← mv_axis, Mat.mm_mv, mv_axis]
  rw [show (turnM O).tp 3 = axis (X 4) 3 by ext i; rw [turnM_tp, turnM_last]; simp,
    mv_axis, h.lastCol, mark_label]
  exact h.tide.velocity h.chartOK.diff

lemma time (i) (hi : i ≠ 0) : pullMetric (chart c S O) c.g (ax u t) 3 i = 0 := by
  rw [pullMetric, pull_via_tp, h.on_axis ho]
  cases i using tx_cases
  · exact (hi rfl).elim
  · rw [h.axis_last, h.axis_tx ho, lastColumn, Mat.bil_smul_left]
    erw [h.normal]
    rw [smul_zero]
  · rw [h.axis_last, lastColumn, Mat.bil_smul_left, Mat.bil_smul_right]
    erw [h.litAt.null]
    simp

lemma square (i j) :
    pullMetric (chart c S O) c.g (ax u t) (tx i) (tx j) = if i = j then 1 else 0 := by
  rw [pullMetric, pull_via_tp, h.on_axis ho, h.axis_tx ho, h.axis_tx ho]
  exact h.square_face ho i j

lemma flat_mixed (k i) : christ (pullMetric (chart c S O) c.g) (ax u t) k 3 (tx i) = 0 := by
  apply (h.turned ho).parallel (ax_t u t)
  rw [h.axis_last, h.on_axis ho]
  exact adjust_cov (h.face_parallel (O := O) i)
    (h.along.mono fun _ hr => hr.axis_tx ho i)

end Stage

/-! ## Aiming coordinates read the axis labels -/

omit [Epoch] [Cur] in
lemma lens_ax (u : ℝ) : Lens.ax u = ax u 0 := (axis_eq _).symm

def Readout (c : Context) (S : Context.State) (u t : ℝ) : Prop :=
  let F := (c.tube S).emb
  c.aim (F (ax u t)) 0 = u ∧
  xx (c.aim (F (ax u t))) = xx (c.posn S u) ∧
  jac (c.aim ∘ F) (ax u t) 0 = Pi.single 0 1

/-- At `mark`, with a good inverse aiming chart.
Read the ray momentum in both charts to get `dU = du`. -/
lemma Stage.readout (h : Stage c S u t) :
    let m := mark c S u t
    c.solve (c.endpoint m) = m →
    DifferentiableAt ℝ c.solve (c.endpoint m) →
    (c.J m).mm (jac c.solve (c.endpoint m)) = Mat.one 4 →
    Readout c S u t := by
  intro m he hd hj
  unfold Readout
  intro F
  have hb : F (ax u t) = c.endpoint m := by
    unfold F
    rw [← chart_base, h.on_axis base_orth]
  have ha : DifferentiableAt ℝ c.aim (F (ax u t)) := hb.symm ▸ hd.sub_const _
  rw [hb, Context.aim, he]
  refine ⟨add_sub_cancel_left .., ?_, ?_⟩
  · ext i
    change m (tx i) - _ = _
    simp only [m, mark, shift, ixt_tx, Pi.zero_apply, sub_zero]
  rw [jac_comp ha h.chartOK.diff, hb, jac_aim]
  funext i
  have hh := h.litAt.contact.2
    ((jac c.solve (c.endpoint m)).mv ((jac F (ax u t)).tp i))
  rw [← Mat.mm_mv, hj, Mat.one_mv, h.litAt.dual, mark_label] at hh
  apply neg_inj.mp
  refine (hh.symm.trans (h.tide.contact h.chartOK.diff i)).trans ?_
  simp only [Pi.single_apply]; split <;> simp

lemma guide_chart :
    (c.focus S).guide (c.tube S) u = chart c S c.O (ax u 0) := by
  rw [Lens.Focus.guide, lens_ax]; rfl

lemma rides (h : Readout c S u t) (h0 : Readout c S u 0) :
    let f := c.focus S
    let b := c.tube S
    f.U (b.emb (ax u t)) = u ∧ f.Y (b.emb (ax u t)) = f.Y (f.guide b u) ∧
    jac (f.aim ∘ b.emb) (ax u t) 0 = Pi.single 0 1 := by
  dsimp only
  rw [guide_chart, chart_ax]
  exact ⟨h.1, h.2.1.trans h0.2.1.symm, h.2.2⟩

/-! ## Waist

On the guide: lapse is one with ruling derivative zero.
Indeed the two-jet of `slot` is chosen to match
the reading for an affine parameter: in `lapse`, numerator and
denominator have matching first jet, by parallelism of `wake`.
This gives vanishing ruling-ruling Christoffels; so now all
spatial-spatial Christoffels vanish.
-/

@[expose] section
variable (c : Context) (S : Context.State)

/-- Tube to master Jacobian in the chosen orientation. -/
def faceJac (u : ℝ) := jac (chart c S c.O) (ax u 0)

end

local notation "X₀" => c.posn S u
local notation "κ" => c.vector S u

namespace Stage

lemma wake_eq : wake c S u 0 = c.null X₀ := by rw [wake, mark_zero]

lemma clock_rate : deriv (slot c S u) =ᶠ[𝓝 0] fun t => c.null X₀ 0 + c.corrected X₀ * t := by
  refine (waist_slot (c := c) (S := S) (u := u)).deriv.trans ?_
  refine Eventually.of_forall fun t => ?_
  have ht := hasDerivAt_id' t
  have hd := (((ht.const_mul (c.null X₀ 0)).const_add (X₀ 3)).add
    (((ht.pow 2).div_const 2).const_mul (c.corrected X₀))).deriv
  convert! hd using 1
  ring

lemma clock_zero : deriv (slot c S u) 0 = c.null X₀ 0 := by
  simp only [clock_rate.self_of_nhds, mul_zero, add_zero]

variable (h : Stage c S u 0)
include h

lemma lit : Lit c X₀ := mark_zero ▸ h.litAt

lemma lapse_eq : lapse c S u 0 = 1 := by rw [lapse, clock_zero, wake_eq, div_self h.lit.time.ne']

lemma last_eq : lastColumn c S u 0 = c.null X₀ := by rw [lastColumn, h.lapse_eq, one_smul, wake_eq]

lemma lapse_d : HasDerivAt (lapse c S u) 0 0 := by
  have hw := hasDerivWithinAt_univ.mp h.wake_parallel
  rw [h.last_eq, wake_eq, mark_zero, zero_sub] at hw
  have hb : HasDerivAt (fun t => wake c S u t 0) (c.corrected X₀) 0 := hasDerivAt_pi.mp hw 0
  have hd : HasDerivAt (deriv (slot c S u)) (c.corrected X₀) 0 := by
    rw [clock_rate.hasDerivAt_iff]
    simpa using! (((hasDerivAt_id' 0).const_mul (c.corrected X₀)).const_add (c.null X₀ 0))
  convert! hd.div hb (wake_eq.symm ▸ h.lit.time.ne') using 1
  simp [wake_eq, clock_zero, mul_comm]

variable (ho : orthogonal O)
include ho

lemma tail (k) : christ (pullMetric (chart c S O) c.g) (ax u 0) k 3 3 = 0 := by
  apply (h.turned ho).parallel (ax_t u 0)
  rw [h.on_axis ho, h.axis_last]
  have hh := h.wake_parallel.smul h.lapse_d.hasDerivWithinAt
  rw [zero_smul, smul_zero, add_zero] at hh
  exact adjust_cov hh (h.along.mono fun _ hv => hv.axis_last)

lemma flat (k i j) (hi : i ≠ 0) (hj : j ≠ 0) :
    christ (pullMetric (chart c S O) c.g) (ax u 0) k i j = 0 := by
  cases i using tx_cases <;> cases j using tx_cases <;> try contradiction
  · exact (h.round ho).flat ..
  · exact ((h.turned ho).symm k _ _).trans (h.flat_mixed ho ..)
  · exact h.flat_mixed ho ..
  · exact h.tail ho k

end Stage

lemma Stage.fermi (h : Stage c S u t) : (c.tube S).FermiPoint (ax u t) where
  time i hi := by rw [← chart_base]; exact h.time base_orth i hi
  screen i j := by rw [← chart_base]; exact h.square base_orth i j
  conn k i j ht hi hj := by
    change t = 0 at ht
    subst t
    rw [← chart_base]
    exact h.flat base_orth k i j hi hj
  scale _ := by
    rw [← chart_base, h.on_axis base_orth]
    exact h.floor

/-! ## Guide equation in oriented tube

From here on take the basis change prescribed by the planner.
The axes in master are now exactly the ones used for the force
(`aligned`). We can thus read off pairings
and longitudinal connection.
-/

namespace Stage
variable (h : Stage c S u 0)
include h

lemma guide_chartOK : ChartOK (chart c S c.O) c.g (ax u 0) := h.turned h.spark.orth

lemma metric : MetricAt 2 (c.host S) (ax u 0) := h.guide_chartOK.pull

lemma center : chart c S c.O (ax u 0) = c.endpoint X₀ := by
  simpa only [mark_zero] using! h.on_axis h.spark.orth

lemma col_last : (faceJac c S u).tp 3 = c.null X₀ := h.axis_last.trans h.last_eq

lemma col_tx (i) : (faceJac c S u).tp (tx i) = (c.orient X₀ κ).tp i := by
  simpa only [face, mark_zero] using! h.axis_tx h.spark.orth i

lemma col_first : (faceJac c S u).tp 0 = c.tangent X₀ κ := by
  rw [← h.lit.fw, Context.J, jac_mv]
  exact (h.guide_chartOK.diff.along_path (ax_u u 0) rfl).unique <|
    (h.lit.contact.1.hasFDerivAt.comp_hasDerivAt u h.glide.pos).congr_of_eventuallyEq
      (h.nearby.mono fun _ hv => hv.center)

lemma pair (i j) :
    c.host S (ax u 0) i j = (c.G X₀).bil ((faceJac c S u).tp i) ((faceJac c S u).tp j) := by
  change pullMetric (chart c S c.O) c.g _ _ _ = _
  rw [pullMetric, pull_via_tp, h.center]
  rfl

lemma pair_last : c.host S (ax u 0) 0 3 = -1 := by
  rw [h.pair, h.col_first, h.col_last, h.lit.align h.glide.pitch.ne']

lemma pair_tx (i) : c.host S (ax u 0) 0 (tx i) = 0 := by
  rw [h.pair, h.col_first, h.col_tx]
  exact h.lit.perpO h.glide.pitch.ne' _

lemma screen (i j) : c.host S (ax u 0) i (tx j) = if i = tx j then 1 else 0 := by
  cases i using tx_cases
  · simpa only [ite_eq_right (tx_ne_zero j).symm] using h.pair_tx j
  · simp only [tx_inj]; exact h.square h.spark.orth ..
  · rw [ite_eq_right (tx_ne_last j).symm]; exact h.time h.spark.orth _ (tx_ne_zero j)

lemma aligned : faceJac c S u = c.send X₀ κ :=
  (panel_of h.col_first.symm (fun i => (h.col_tx i).symm) h.col_last.symm).symm

lemma vector_eq : c.freq S u • (faceJac c S u).tp 0 = κ := by
  rw [h.col_first]
  exact scale_tangent h.glide.pitch.ne'

/-- Covariant acceleration in oriented tube reads off the force
prescribed in the guide ODE. -/
lemma force :
    Lens.accel (c.host S) (c.freq S) u = c.freq S u • c.veer u - (S u).1 := by
  rw [Lens.accel, lens_ax]
  apply h.guide_chartOK.column_weight (ax_u u 0)
  rw [h.center, ← faceJac, h.aligned]
  have hv : CovAt c.g (c.endpoint X₀) (c.tangent X₀ κ) (c.vector S)
      ((c.send X₀ κ).mv (c.freq S u • c.veer u - (S u).1)) univ u :=
    h.glide.vel.hasDerivWithinAt
  exact adjust_cov hv (h.nearby.mono fun _ hw => hw.vector_eq)

end Stage

lemma Stage.start_null (h : Stage c S entryU 0) : c.host S (ax entryU 0) 0 0 = 0 := by
  rw [h.pair, h.col_first, (boards c S).1, (boards c S).2,
    Context.tangent, Mat.bil_smul_left, Mat.bil_smul_right, h.spark.light, smul_zero, smul_zero]

/-! ## Spin coefficients

To read a mixed connection coefficient, differentiate the spatial
column along the guide. The term differentiating the velocity is along
the ruling; thus we may omit it for all coefficient slots except last.
-/

@[expose] section
variable (c : Context) (i : Fin 4)

/-- Basis column as function of guide state. -/
def shoe (z : X 4 × X 4) :=
  (c.send z.1 z.2).tp i

/-- Covariant derivative of the column in master, using
velocity derivative `d`. -/
def torque (x k d : X 4) :=
  fderiv ℝ (shoe c i) (x, k) (c.track x k, d) +
    (conn c.g (c.endpoint x) (c.tangent x k)).mv (shoe c i (x, k))

end

namespace Stage
variable (h : Stage c S u 0) {i : Fin 4} (hi : i ≠ 0)
include h

lemma spin_full (hd : DifferentiableAt ℝ (shoe c i) (X₀, κ)) (k) :
    christ (c.host S) (ax u 0) k 0 i =
      (faceJac c S u).inv.mv (torque c i X₀ κ (c.steer S u X₀ κ)) k := by
  let a := c.steer S u X₀ κ
  apply h.guide_chartOK.column_conn (ax_u u 0)
  have hh : (faceJac c S u).det ≠ 0 := h.guide_chartOK.det
  erw [h.center, h.col_first, Mat.mv_inv_mv hh]
  let q := fun v => (c.posn S v, c.vector S v)
  have hq : HasDerivAt q (c.track X₀ κ, a) u := h.glide.pos.prodMk h.glide.vel
  have hc : CovAt c.g (c.endpoint X₀) (c.tangent X₀ κ) (shoe c i ∘ q)
      (torque c i X₀ κ a) univ u := by
    unfold CovAt torque
    simp only [comp_apply, q, add_sub_cancel_right]
    exact (hd.hasFDerivAt.comp_hasDerivAt (f := q) u hq).hasDerivWithinAt
  exact adjust_cov hc (h.nearby.mono fun _ hv => congrArg (fun T : Mat 4 => T.tp i) hv.aligned)

include hi

/-- Varying velocity only changes lift, invisible but for slot 3. -/
lemma pin (k) (hk : k ≠ 3 ∨ i = 3) (v : X 4) :
    (faceJac c S u).inv.mv (shoe c i (X₀, v)) k =
    (faceJac c S u).inv.mv (shoe c i (X₀, κ)) k := by
  cases i using tx_cases
  · contradiction
  · rename_i j
    have hh : (faceJac c S u).det ≠ 0 := h.guide_chartOK.det
    simp only [shoe, Context.send, panel_tx, orient_eq, Mat.mv_add, Mat.mv_smul]
    rw [← h.col_last, ← mv_axis (faceJac c S u), Mat.inv_mv_mv hh]
    simp [hk.resolve_right (tx_ne_last j)]
  · simp only [shoe, Context.send, panel_last]

lemma spin (hd : DifferentiableAt ℝ (shoe c i) (X₀, κ)) (k) (hk : k ≠ 3 ∨ i = 3) :
    christ (c.host S) (ax u 0) k 0 i =
      (faceJac c S u).inv.mv (torque c i X₀ κ 0) k := by
  let d := c.steer S u X₀ κ
  have hz : (faceJac c S u).inv.mv (fderiv ℝ (shoe c i) (X₀, κ) (0, d)) k = 0 := by
    have hf := hd.along_line (0, d)
    have ha := (faceJac c S u).inv.clm.hasFDerivAt.comp_hasDerivAt 0 hf
    apply (hasDerivAt_pi.mp ha k).unique
    refine (hasDerivAt_const _ ((faceJac c S u).inv.mv (shoe c i (X₀, κ)) k)).congr_of_eventuallyEq
      (Eventually.of_forall fun t => ?_)
    simp only [comp_apply, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero]
    exact h.pin hi k hk _
  rw [h.spin_full hd]
  unfold torque
  rw [show (c.track X₀ κ, d) = (c.track X₀ κ, 0) + (0, d) by simp, map_add, add_right_comm,
    Mat.mv_add, Pi.add_apply, hz, add_zero]

end Stage

@[expose] def mixed (g : X 4 → Mat 4) (x : X 4) (i : Fin 4) : X 4 := fun k => christ g x k 0 i

/-- Read first connection slot via g₀₃ constant along guide,
thus via spin; hence a tame formula for frequency derivative. -/
lemma Stage.rate (h : Stage c S u 0) :
    deriv (c.freq S) u = -(S u).1 0 -
      c.freq S u * (c.host S (ax u 0)).mv (mixed (c.host S) (ax u 0) 3) 0 := by
  have hg := h.metric.lower (show (1 : ℕ∞) ≤ 2 by decide)
  have hd : pd 0 (c.host S) (ax u 0) 0 3 = 0 :=
    (hasDerivAt_pi.mp (hasDerivAt_pi.mp (hg.reg.diff1.along_path (ax_u u 0) rfl) 0) 3).unique
      ((hasDerivAt_const u (-1 : ℝ)).congr_of_eventuallyEq (h.nearby.mono fun _ hw => hw.pair_last))
  have ht i : c.host S (ax u 0) i 3 = if i = 0 then -1 else 0 := by
    split
    · subst i; exact h.pair_last
    · rw [hg.isMetric.symm]
      exact h.time h.spark.orth i (by assumption)
  have hx : christ (c.host S) (ax u 0) 0 0 0 =
      (c.host S (ax u 0)).mv (mixed (c.host S) (ax u 0) 3) 0 := by
    simpa [pd_metric hg, ht, Finset.sum_add_distrib, neg_add_eq_zero, Mat.mv, mixed, mul_comm] using hd
  rw [eq_sub_iff_add_eq, ← hx]
  simpa [Lens.accel, lens_ax, Context.veer, Context.flash, ixt_zero] using congrFun h.force 0

/-! ## Tidal Hessian

Second spatial derivatives of `g_uu`, using curvature to trade spatial
differentiation of a mixed connection for `u` differentiation of
a spatial-spatial connection, thus no connection derivative loss:
that connection vanishes along the guide.
-/

omit [Epoch] [Cur] in
lemma tidal {g : X 4 → Mat 4} {x : X 4} (h : MetricAt 2 g x) (i j)
    (hf : ∀ k, christ g x k j i = 0)
    (hd : ∀ k, pd 0 (christ g) x k j i = 0) :
    pd j (pd i g) x 0 0 - 2 * (g x).bil (mixed g x i) (mixed g x j) =
      -2 * riem g x 0 i 0 j := by
  have hg := h.lower (show 1 ≤ (2 : ℕ∞) by decide)
  have he : (fun y => pd i g y 0 0) =ᶠ[𝓝 x]
      fun y => 2 * ∑ k, g y 0 k * christ g y k 0 i :=
    (hg.ev (by simp)).mono fun _ hy => by
      dsimp only
      tens_ring [pd_metric hy, hy.isMetric.symm, christ_symm hy]
  have hr := h.reg
  have hc : CAt 1 (christ g) x := christ_reg hr h.det
  have hm := pd_congr j he
  pdiff at hm
  rw [hm]
  unfold Mat.bil mixed riem curvature
  simp only [hd, hf, mul_zero]
  tens_ring [pd_metric hg, hg.isMetric.symm, christ_symm hg]

lemma Stage.hessian (h : Stage c S u 0) (i j) (hi : i ≠ 0) (hj : j ≠ 0) :
    let g := c.host S
    let x := ax u 0
    pd j (pd i g) x 0 0 - 2 * (g x).bil (mixed g x i) (mixed g x j) =
      -2 * (riem c.g (chart c S c.O x)).pull (faceJac c S u) 0 i 0 j := by
  intro g x
  have hh := h.guide_chartOK
  have he : riem g x = (riem c.g (chart c S c.O x)).pull (faceJac c S u) :=
    riem_pull hh.metric hh.reg hh.det
  rw [← he]
  apply tidal h.metric i j (fun k => h.flat h.spark.orth k j i hj hi)
  have hc : CAt 1 (christ g) (ax u 0) := christ_reg h.metric.reg h.metric.det
  have ha := hc.diff1.hasFDerivAt.comp_hasDerivAt u (ax_u u 0)
  intro k
  exact (hasDerivAt_pi.mp (hasDerivAt_pi.mp (hasDerivAt_pi.mp ha k) j) i).unique
    ((hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq
      (h.nearby.mono fun _ hv => hv.flat h.spark.orth k j i hj hi))

end

variable [Epoch] {n : ℕ} {P : Saltbox n} {S : Plot n}
  {x : ℋ (X 4)} {u t : ℋ ℝ}

/-! ## Tube metric estimates

Switch to estimates. First near the waist: the embedding
and master metric have `Gloss` from tube geometry.
In particular both are bounded through one derivative;
and for the latter even curvature is bounded.
-/

@[expose] def bankScope (P : Saltbox n) (x : ℋ (X 4)) : Scope n (X 4) (Fin 4) :=
  ⟨P.p, x, P.pc, fun _ => P.R, 1, 0, 0⟩

/-- `Glide` through order one on the low and compact tiers, charging
final plot price. Thus like `Fine` but weaker. -/
abbrev Gloss (P : Saltbox n) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (x : ℋ (X 4)) (f : ℋ (X n → X 4 → F)) :=
  (P.bankScope x).step.Glide P.R f 1

lemma Fine.gloss {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℋ (X n → X 4 → F)} (hf : P.Fine x f) : P.Gloss x f :=
  hf.read P.fare_bill (show (1 : ℕ∞) ≤ 140 by decide) le_rfl

lemma Gloss.jac {f : ℋ (X n → X 4 → X 4)} (hf : P.Gloss x f) :
    (P.bankScope x).Solid (fun q => jac (f q)) 1 :=
  .pi fun i => .pi fun j => (hf.pd_step j .refl .refl).apply i

@[expose] section
variable (P : Saltbox n) (S : Plot n)

def master : ℋ (X n → X 4 → Mat 4) := fun q => (P.C q).g

def embPlot : ℋ (X n → X 4 → X 4) := fun q => (P.tube S q).emb

/-- In tube box with `t` power-small. -/
structure Bank (x : ℋ (X 4)) : Prop extends P.Season S where
  box : Box P.A x
  zero : Fleck (x 3) 0

end

variable [Resources]

section
omit [Epoch] [Resources]

variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]

-- Like `Gauge.Dom.prodMk`, with the norm instance on the result
-- inferred through NormedAddCommGroup for defeq performance
-- (when feeding right into itself or another lemma like `snug`).

private lemma paired {x : ℋ E} {y : ℋ F}
    (hx : ordinary.Dom x 1) (hy : ordinary.Dom y 1) :
    @Gauge.Dom (E × F) NormedAddCommGroup.toNorm ordinary (x, y) 1 :=
  hx.prodMk hy

variable [NormedSpace ℝ E]

lemma snug [FiniteDimensional ℝ E] {x : ℋ E}
    (hx : ordinary.Dom x 1) (f : E → F) (hf : Continuous f) :
    ordinary.Dom (f x) 1 := by
  obtain ⟨_, ha⟩ := hx.exists_cv
  exact (ha.post hf.continuousAt).dom

end

namespace Bank
variable (h : P.Bank S x)
include h

lemma late : Late P.D P.A (P.seed S) x := by
  refine ⟨⟨h.etched.toRide, h.ready.berth h.box⟩, ?_⟩
  exact (h.ready.bright_time h.zero).mono fun h => by linarith only [h.2]

lemma embPlot : P.Gloss x (P.embPlot S) := by
  have hp : Gap P.R (Price P.D P.A (x 3) rig) P.pc := by
    rw [P.pc_price]
    exact h.ready.gap (by norm_num [rig]) (h.rate _ _)
  have hf := h.etched.fast h.box
  have hc := h.late.solid.compact
  obtain ⟨hi, hlo⟩ := gap_cut (k := 1) h.unit hp (by decide) .refl hf.high hc.of_ordinary
  refine ⟨⟨hi, hlo, hc⟩, ?_⟩
  exact (hf.glide.mono (show K.g.Dom P.R⁻¹ (1 * P.R⁻¹) by dominance only)).cost
    (fun | .inl i => hp.incl h.unit i | .inr _ => .refl)

lemma emb_det : ordinary.Dom (1 : ℋ ℝ) (jac (P.embPlot S P.p) x).det := h.late.det

lemma base :
    (Deck.face P.D P.A (x 3) (P.embPlot S P.p x)).step.Glide P.R P.master 1 :=
  h.ready.gPhysical h.late.gear h.embPlot.val

lemma master : P.Gloss (P.embPlot S P.p x) P.master := by
  have hp : Weaker (Price P.D P.A (x 3) eye) P.pc := by
    rw [P.pc_price]
    exact weaker (by norm_num [eye]) (h.rate _ _)
  exact h.base.read hp (show (1 : ℕ∞) ≤ 190 + 1 by decide) (show (1 : ℕ∞) ≤ 3 + 1 by decide)

lemma master_det :
    ordinary.Dom (1 : ℋ ℝ) (P.master P.p (P.embPlot S P.p x)).det := by
  have ht : ordinary.Dom (P.embPlot S P.p x 0) 1 := (h.embPlot.apply 0).val
  exact Deck.det_exp (g := (P.tube S P.p).base.metric (P.embPlot S P.p x))
    (t := -2 * P.embPlot S P.p x 0) h.late.gear.compact.1 (by dominance only [ht])

lemma curv : ordinary.Dom (riem (P.master P.p) (P.embPlot S P.p x)) 1 := by
  let Q := Deck.face P.D P.A (x 3) (P.embPlot S P.p x)
  have hd : Q.Solid (fun q y i => pd i (P.master q) y) 1 :=
    .pi fun i => h.base.pd_step i .refl .refl
  have hc : Q.Solid (fun q => christ (P.master q)) 1 :=
    ((h.base.inverse h.master_det).down.pair hd).post Γ smoothΓ
  have he : ordinary.Dom (fun i => pd i (christ (P.master P.p)) (P.embPlot S P.p x)) 1 :=
    .pi fun i => by simpa using! hc.compact.bound [i] (show (1 : ℕ∞) ≤ 3 by decide) (by simp)
  exact snug (paired h.base.val (paired hc.val he))
    (fun z a b i j => ∑ c, z.1 a c * (z.2.2 i c j b - z.2.2 j c i b +
      ∑ d, (z.2.1 c i d * z.2.1 d j b - z.2.1 c j d * z.2.1 d i b))) (by fun_prop)

lemma metric :
    Ev (∀ᶠ z : X n × X 4 in 𝓝 (P.p, P.embPlot S P.p x), MetricAt 2 (P.master z.1) z.2) := by
  evt [local_fiber h.base.high.uc 2, h.late.gear.regular] with hr hg
  filter_upwards [hr, hg.eventually_nhds] with z hz hm
  apply MetricAt.of_ev hz
  have ht : Tendsto (fun y => (z.1, y)) (𝓝 z.2) (𝓝 z) := tendsto_const_nhds.prodMk_nhds tendsto_id
  exact (ht.eventually hm).mono fun _ hy => (hy.1.smul (Real.exp_pos _)).isMetric

lemma chartOK :
    Ev (∀ᶠ z : X n × X 4 in 𝓝 (P.p, x), ChartOK (P.embPlot S z.1) (P.master z.1) z.2) := by
  have hd : Ev ((jac (P.embPlot S P.p) x).det ≠ 0) := by dominance only [h.emb_det]
  evt [local_fiber h.embPlot.high.uc 3, h.embPlot.high.uc.continuous,
    h.embPlot.jac.high.uc.continuous, h.metric, hd]
    with hr ht hj hm hd
  filter_upwards [hr, (continuousAt_fst.prodMk ht).eventually hm,
    hj.eventually (Mat.isOpen_det.eventually_mem hd)] with _ hy hm hd
  exact ⟨hy, hd, hm⟩

end Bank

lemma Season.bank (h : P.Season S) (hx : Ev (P.A.c.s.Cross x)) (ht : Fleck (x 3) 0) :
    P.Bank S x :=
  ⟨h, On_box (h.ready.on_test ⟨hx, h.on_clock ht⟩), ht⟩

@[expose] section

/-! ### On axis

`mark` (plot `tag`) lies in zone: already true on guide,
and clock still near zero. Thus `Stage` applies (even locally in plot).
Also aiming readout applies here. -/

structure Pool (P : Saltbox n) (S : Plot n) (u t : ℋ ℝ) : Prop extends P.Season S where
  label_ok : P.T.Label u
  time : Fleck t 0

def tag (P : Saltbox n) (S : Plot n) : ℋ (X n → ℝ × ℝ → X 4) :=
  fun q => uncurry (mark (P.C q) (S q))

end

attribute [local fun_prop] contDiff_ixt

namespace Pool
variable (h : P.Pool S u t)
include h

lemma bank : P.Bank S (ax u t) := by
  refine h.toSeason.bank ?_ h.time
  evt [h.label_ok, h.ready.width_pos] with hl hp
  exact ⟨hl, by simpa [ax, xx_ixt] using hp.le⟩

omit [Resources] in
lemma wide : Wide u := label_wide h.label_ok

lemma zone : P.Zone (P.tag S P.p (u, t)) := by
  have ha := h.toSeason.zone h.wide
  refine Fleck.pi fun i => ?_
  cases i using tx_cases
  · exact ha.coord 0
  · rename_i j
    simp only [tag, uncurry, mark, shift, ixt_tx]
    exact ha.coord (tx j)
  · exact h.bank.late.reclock.trans h.time

lemma tag_touch : Ev (ContinuousAt (uncurry (P.tag S)) (P.p, u, t)) := by
  evt [(h.posn_reg h.wide).continuous, h.bank.late.wire_reg 0 le_top] with ha hw
  have hc : ContinuousAt (fun z : X n × ℝ × ℝ => P.posn S z.1 z.2.1) (P.p, u, t) :=
    (ha.comp (x := (P.p, u, t)) (f := fun z => (z.1, z.2.1)) (by fun_prop) :)
  have hl : ContinuousAt (fun z : X n × ℝ × ℝ => slot (P.C z.1) (S z.1) z.2.1 z.2.2) (P.p, u, t) :=
    hw.continuousAt.fst
  have hx : ContDiff ℝ 1 (uncurry shift) := by unfold uncurry shift xx; fun_prop
  exact (hx.continuous.continuousAt.comp (hc.prodMk hl) :)

end Pool

lemma Accept.floor (h : P.Accept) (hx : P.Zone x) :
    Ev (∀ᶠ z : X n × X 4 in 𝓝 (P.p, x),
      ER.Raw.z ((P.C z.1).L.a ((P.C z.1).endpoint z.2)) = -Pi.single 0 1) := by
  have hv : Fleck ((P.C P.p).endpoint x) (P.A.nominal.E 0 P.A.key) :=
    (h.on_stage hx).trans (h.sun zone_base).halo
  have hw : Fleck ((P.C P.p).endpoint x + P.A.c.offset) (P.A.line 0) :=
    (hv.add (.refl _)).trans (.of_eq (h.ready.pilot.line 0 h.ready.zero_time))
  evt [h.req.grounded _ hw, (h.endpoint hx).high.uc 0 le_top] with hg hc
  exact ((continuousAt_fst.prodMk (hc.continuousAt.add continuousAt_const)).eventually hg :)

lemma Pool.stage (h : P.Pool S u t) :
    Ev (∀ᶠ z : X n × ℝ × ℝ in 𝓝 (P.p, u, t), Stage (P.C z.1) (S z.1) z.2.1 z.2.2) := by
  evt [h.lit h.zone, h.floor h.zone, h.bank.late.tide, h.gliding h.wide, h.sparkly,
    h.bank.chartOK, h.tag_touch] with hl hf hw hg hs hb ht
  suffices hh : ∀ᶠ z : X n × ℝ × ℝ in 𝓝 (P.p, u, t),
      StagePoint (P.C z.1) (S z.1) z.2.1 z.2.2 from
    hh.eventually_nhds.mono fun _ he =>
      ⟨he.self_of_nhds, (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually he⟩
  have he := continuousAt_fst.prodMk ht
  have hu : ContinuousAt (fun z : X n × ℝ × ℝ => (z.1, z.2.1)) (P.p, u, t) := by fun_prop
  have hx := Deck.board P.p u t
  filter_upwards [he.eventually hl, he.eventually hf, hw,
    hu.eventually hg, continuousAt_fst.eventually hs, hx.eventually hb]
    with z hl hf hw hg hs hb
  exact ⟨hl, hw, hb, hg, hs, hf⟩

lemma Pool.now (h : P.Pool S u t) : Ev (Stage (P.C P.p) (S P.p) u t) :=
  h.stage.mono fun he => he.self_of_nhds

omit [Resources] in
lemma Season.pool (h : P.Season S) (hu : P.T.Label u) : P.Pool S u 0 := ⟨h, hu, .refl _⟩

lemma Pool.readout (h : P.Pool S u t) :
    Ev (Readout (P.C P.p) (S P.p) u t) := by
  have hp := h.pass h.zone
  evt [h.now, hp.left, (slice_uc hp.back).diff (by decide), hp.jac_near] with hs hl hd hj
  exact hs.readout hl.self_of_nhds hd hj.self_of_nhds

/-! ## Oriented tube estimates

On guide. Embedding retains `Gloss` after rotation;
thus pullback metric has `Solid`.
-/

@[expose] def faceMap (P : Saltbox n) (S : Plot n) : ℋ (X n → X 4 → X 4) :=
  fun q => chart (P.C q) (S q) (P.C q).O

namespace Pool
variable (h : P.Pool S u 0)
include h

local notation "Y" => ax u 0

lemma turning : P.Gloss Y (fun q => turn (P.C q).O) := by
  have hu : ordinary.Dom u 1 := by
    have he : Ev (|u| ≤ 8 * shutter) := h.label_ok
    dominance only [he, shutter_bd]
  have hy : ordinary.Dom Y 1 := ((paired hu (Gauge.Dom.zero (E := X 2 × ℝ))).clm (ixtCLM ℝ) :)
  have hid : P.Fine Y (fun _ x => x) := .id h.budget hy
  exact Fine.gloss ((h.O.again.pair hid).post (fun z => turn z.1 z.2)
    (by unfold turn Mat.mv xx; fun_prop))

lemma face_map : P.Gloss Y (P.faceMap S) := by
  refine h.turning.next (g := P.embPlot S) ?_
  change P.Gloss (turn (P.C P.p).O Y) _
  simpa only [turn_ax] using! h.bank.embPlot

lemma master : P.Gloss (P.faceMap S P.p Y) P.master := by
  simpa only [faceMap, chart_ax] using! h.bank.master

lemma metric_solid : (P.bankScope Y).Solid (P.host S) 1 :=
  ((h.face_map.next h.master).down.pair h.face_map.jac).post _ Mat.smooth_pull

local notation "F" => P.faceMap S P.p
local notation "M" => P.host S P.p

lemma matrix : ordinary.Dom (jac F Y) 1 := h.face_map.jac.val

lemma nondeg : ordinary.Dom (1 : ℋ ℝ) (jac F Y).det := by
  have hd : Ev ((jac F Y).det ^ 2 = (jac (P.embPlot S P.p) Y).det ^ 2) :=
    h.now.mono fun hw => hw.det_sq hw.spark.orth
  have hb : ordinary.Dom (1 : ℋ ℝ) (jac (P.embPlot S P.p) Y).det := h.bank.emb_det
  dominance only [hd, hb]

lemma det : ordinary.Dom (1 : ℋ ℝ) (M Y).det := by
  have hd : ordinary.Dom (1 : ℋ ℝ) (P.master P.p (F Y)).det := by
    simpa only [faceMap, chart_ax] using! h.bank.master_det
  have he : Ev ((M Y).det = (P.master P.p (F Y)).det * (jac F Y).det ^ 2) :=
    Ev.all (Mat.det_pull ..)
  dominance only [he, hd, h.nondeg]

/-! ### Spin and Hessian bounds

`shoe` has compact first-order estimates. Thus studying mixed
connections via `torque`, ignoring the acceleration
contribution all entries are bounded. This suffices except
for spin from screen to ruling (`spin`).
When shutter density ≤ 1 even acceleration is bounded,
hence all coefficients (`calm_spin`).
-/

local notation "X₀" => P.posn S P.p u
local notation "κ" => P.vector S P.p u

lemma stance : P.Stance (X₀, κ) := h.guided h.wide

lemma shod (i) : ordinary.Sym 1 (shoe (P.C P.p) i) (X₀, κ) 1 1 :=
  (h.stance.send.post (fun z => z.tp i) (by unfold Mat.tp; fun_prop)).compact

lemma tangent (i) : Ev (DifferentiableAt ℝ (shoe (P.C P.p) i) (X₀, κ)) :=
  ((h.shod i).uc 1 le_rfl).mono fun h => h.diff1

lemma thrust (i) {a : ℋ (X 4)} (ha : ordinary.Dom a 1) :
    ordinary.Dom ((jac F Y).inv.mv (torque (P.C P.p) i X₀ κ a)) 1 := by
  have hc := bd_mv h.stance.conn.here (h.shod i).val
  refine bd_mv (bd_inv h.matrix h.nondeg) (Gauge.Dom.add ?_ hc)
  simpa only [one_mul] using! ((h.shod i).drift.d1_one le_rfl).eval (paired h.stance.track.here ha)

lemma spin (i k) (hi : i ≠ 0) (hk : k ≠ 3 ∨ i = 3) :
    ordinary.Dom (christ M Y k 0 i) 1 := by
  refine ((h.thrust i (a := 0) .zero).clm (ContinuousLinearMap.proj k)).congr ?_
  evt [h.now, h.tangent i] with hw hd
  exact (hw.spin hi hd k hk).symm

lemma pitch : ordinary.Dom (P.freq S P.p u) 1 := h.stance.pitch.here

lemma tuner : ordinary.Dom (S P.p u).1 1 := (h.fine u).compact.fst.val

lemma freq_deriv : ordinary.Dom (deriv (P.freq S P.p) u) 1 := by
  have hm : ordinary.Dom (mixed M Y 3) 1 :=
    .pi fun k => h.spin _ k (by decide) (.inr rfl)
  have hb := bd_mv h.metric_solid.val hm
  have hh := snug (paired h.tuner (paired h.pitch hb))
    (fun z => -z.1 0 - z.2.1 * z.2.2 0) (by fun_prop)
  exact hh.congr (h.now.mono fun hw => hw.rate.symm)

lemma veer (hw : Ev (Shutter.W shutter u ≤ 1)) :
    ordinary.Dom ((P.C P.p).veer u) 1 := by
  have h0 : Ev (0 ≤ Shutter.W shutter u) :=
    Ev.all (Shutter.W_nonneg shutter_pos u)
  have hb : ordinary.Dom (Shutter.W shutter u) 1 := by dominance only [hw, h0]
  exact snug (paired hb h.w.here)
    (fun z => ixt 0 ((z.1 / 2) • z.2) 0)
    ((show ContDiff ℝ 1 _ by fun_prop).continuous)

lemma calm_spin (hw : Ev (Shutter.W shutter u ≤ 1)) (i) :
    ordinary.Dom (mixed M Y i) 1 := by
  have hv := snug (paired h.pitch (h.veer hw)) (fun z => z.1 • z.2) (by fun_prop)
  have ha : ordinary.Dom ((P.C P.p).steer (S P.p) u X₀ κ) 1 :=
    (bd_mv h.stance.send.here (hv.sub h.tuner)).sub h.stance.bend.here
  refine (h.thrust i ha).congr ?_
  evt [h.now, h.tangent i] with hw hd
  exact (funext (hw.spin_full hd)).symm

lemma riemann : ordinary.Dom (riem (P.master P.p) (F Y)) 1 := by
  simpa only [faceMap, chart_ax] using! h.bank.curv

lemma tide (i j) (hi : i ≠ 0) (hj : j ≠ 0) :
    ordinary.Dom
      (pd j (pd i M) Y 0 0 - 2 * (M Y).bil (mixed M Y i) (mixed M Y j)) 1 := by
  have ha := snug (paired h.riemann h.matrix)
    (fun z => -2 * z.1.pull z.2 0 i 0 j)
    (by unfold Arr4.pull Arr4.eval Mat.col Mat.bil; fun_prop)
  refine ha.congr ?_
  evt [h.now] with hw
  exact (hw.hessian i j hi hj).symm

/-- Quiet bound for tuning. Uses `tide`, the same bound without
shutter density assumption but subtracting the quadratic spin
term as per tidal Hessian formula. -/
lemma quiet (hw : Ev (Shutter.W shutter u ≤ 1)) (i j) (hi : i ≠ 0) (hj : j ≠ 0) :
    ordinary.Dom (pd j (pd i M) Y 0 0) 1 := by
  have hb : ordinary.Dom ((M Y).bil (mixed M Y i) (mixed M Y j)) 1 :=
    snug (paired h.metric_solid.val (paired (h.calm_spin hw i) (h.calm_spin hw j)))
      (fun z => z.1.bil z.2.1 z.2.2) (by unfold Mat.bil; fun_prop)
  dominance only [hb, h.tide i j hi hj]

end Pool

/-! ## Conclusions -/

lemma Season.fermi (h : P.Season S) : P.T.Fermi P.p (P.tube S) where
  point _ hu := (h.pool hu).stage.mono fun hs => hs.mono fun _ he => he.fermi
  emb x hx ht := by
    change Ev (|x 3| ≤ P.ℓ) at ht
    have hb := h.bank hx.1 (Fleck.zero_iff.mpr (by dominance only [ht, P.charge]))
    exact ⟨hb.embPlot.high, (hb.embPlot.apply 0).val⟩

lemma Season.poise (h : P.Season S) (hu : P.T.Label u) : P.Poise S u := by
  have hp := h.pool hu
  constructor <;> try simp only [lens_ax]
  · exact hp.metric_solid.high
  · exact hp.det.of_ordinary
  · exact hp.now.mono fun hw => hw.screen
  · exact h.freq_jet hp.wide
  · exact hp.stance.safe
  · exact (h.pitch_near hp.wide).diff
  · exact hp.now.mono fun hw => hw.force
  · exact fun hw i => (hp.quiet hw _ _ (tx_ne_zero i) (tx_ne_zero 0)).of_ordinary

lemma Season.start_null (h : P.Season S) :
    Ev (P.host S P.p (Lens.ax entryU) 0 0 = 0) := by
  simp only [lens_ax]
  exact (h.pool entry_label).now.mono fun hw => hw.start_null

lemma Season.sheet (h : P.Season S) (hu : Lens.Active u) :
    Lens.Sheet (P.focus S P.p) (P.tube S P.p) u := by
  have hp := h.pool (active_label hu)
  constructor
  · intro t ht
    have ht' : P.Pool S u t := ⟨h, hp.label_ok, Fleck.zero_iff.mpr ht⟩
    evt [ht'.readout, hp.readout] with hs hs0
    exact rides hs hs0
  all_goals simp only [lens_ax]
  · evt [hp.now] with hw
    have ho := hw.spark.orth
    exact ⟨hw.pair_last, hw.time ho _ (by decide), hw.screen, hw.flat ho⟩
  · exact fun i k hi hk => Scale.Bd.zero_iff.mpr (hp.spin i k hi hk).of_ordinary
  · exact fun i j hi hj => Scale.Bd.zero_iff.mpr (hp.tide i j hi hj).of_ordinary

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Saltbox
