module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Zoom.Decode
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Chart
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdWedgeCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.CoordsCot -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Change -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Hamilton -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorJacExtra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorPullAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcMoves -- internal
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate

/-!
# Lift to phase; formal properties of zoom labels

This file is kinematic throughout:
no assumptions on the dynamics (estimates, alignment etc.). Chain:

* Given a `Zoom`: how basin, sample and label behave under
  advancing the launch point, changing reference, momentum rescaling;
  also echoing if periodic.
* Given chart regularity (`Charted`): sample is the ray
  flow in comoving coordinates; relate to aligned-only zoom.
* Given `Decodes` (in particular local C¹ convergence):
  the label, like sample, is symplectic on slices.
  The actual estimates and proof of Decode-properties come later.

Convention: `c` reference, `t` launch time, `p` launch phase point,
`u` observation time. Many functions share this natural shape,
with `view`/`aim` for uncurrying w.r.t. the launch variables `(c, t, p)`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge

set_option autoImplicit false

public section

noncomputable section

open Ray Cyl Set Filter Topology
open scoped Accelerate

/-! ## Phase transforms -/

theorem dilPhase_one (b : Rates) (p : Phase 3) : dilPhase b 1 p = p := /-impl-/ by
  simp [dilPhase]

theorem dilPhase_mul (b : Rates) {d e : ℝ} (hd : 0 < d) (he : 0 < e) (p : Phase 3) :
    dilPhase b (d*e) p = dilPhase b d (dilPhase b e p) := /-impl-/ by
  unfold dilPhase
  simp only [dil_dil hd.le he.le, dil_dil (inv_nonneg.mpr hd.le) (inv_nonneg.mpr he.le),
    mul_inv]

theorem cot_com (o : X 3) (b : Rates) (c t : ℝ) :
    cot (com o b c) t = comPhase o b c t := /-impl-/ by
  funext p
  rw [cot_com_at]
  exact Prod.ext rfl (zero_add _).symm

theorem cot_uncom (o : X 3) (b : Rates) (c t : ℝ) :
    cot (uncom o b c) t = uncomPhase o b c t := /-impl-/ by
  funext p
  have h := (chart_uncom (k := ⊤) o b c (event t p)).cot_comp (chart_com o b c _)
  rw [show com o b c ∘ uncom o b c = id from funext (com_uncom _ _ _),
    cot_id, cot_com, comPhase] at h
  conv_rhs =>
    unfold uncomPhase
    rw [h, add_sub_cancel_left, ← dilPhase_mul _ (inv_pos.mpr (depth_pos ..)) (depth_pos ..),
      inv_mul_cancel₀ (depth_ne _ _ _), dilPhase_one]

theorem dilPhase_reg (b : Rates) :
    COn ⊤ (Function.uncurry (dilPhase b)) {p | 0 < p.1} := /-impl-/ by
  rintro ⟨d, p⟩ (hd : 0 < d)
  unfold Function.uncurry dilPhase dil CAt
  fun_prop (disch := positivity)

theorem lift_slice (φ) (t) : sliceLift φ t = cot φ t := /-impl-/ by rfl

namespace Zoom

variable {Z : Zoom} {t u L : ℝ} {p : Phase 3}

/-! ## Change of center -/

theorem read_change (Z : Zoom) (c r t : ℝ) (p : Phase 3) :
    Z.read c t p = dilPhase Z.b (depth Z.b r c) (Z.read r t p) := /-impl-/ by
  unfold read uncomPhase
  rw [← dilPhase_mul _ (depth_pos ..) (inv_pos.mpr (depth_pos ..)),
    depth_inv, depth_inv, mul_comm, depth_mul]

theorem sample_change (Z : Zoom) (c r t : ℝ) (p : Phase 3) (u : ℝ) :
    Z.sample c t p u = dilPhase Z.b (depth Z.b r c) (Z.sample r t p u) := /-impl-/ by
  exact read_change ..

theorem label_eq {q : Phase 3} {c : ℝ}
    (h : Tendsto (Z.sample c t p) atBot (𝓝 q)) : Z.label c t p = q := /-impl-/ by
  unfold label
  exact tendsto_nhds_unique (Classical.epsilon_spec
    (show ∃ x, Tendsto (Z.sample c t p) atBot (𝓝 x) from ⟨q, h⟩)) h

-- begin internal

private theorem change_limit {r q} (h : Tendsto (Z.sample r t p) atBot (𝓝 q)) (c) :
    Tendsto (Z.sample c t p) atBot (𝓝 (dilPhase Z.b (depth Z.b r c) q)) := by
  apply Tendsto.congr' (Eventually.of_forall (fun u => (sample_change Z c r t p u).symm))
  have hc := (dilPhase_reg Z.b (depth Z.b r c, q) (depth_pos ..)).continuousAt
  have hi := hc.tendsto.comp (tendsto_const_nhds.prodMk_nhds h)
  exact hi

private theorem dil_neg (b : Rates) {d} (hd : 0 < d) {q : Phase 3} (hq : q.2 0 < 0) :
    (dilPhase b d q).2 0 < 0 := by
  simpa [dilPhase] using (mul_neg_of_pos_of_neg (inv_pos.mpr hd) hq)

-- end internal

theorem basin_of_limit {q : Phase 3} {c : ℝ}
    (hf : ∀ u ≤ t, Flows Z.g 0 t u p)
    (h : Tendsto (Z.sample c t p) atBot (𝓝 q)) (hq : q.2 0 < 0) :
    Z.Basin t p := /-impl-/ by
  have ht := change_limit h 0
  refine ⟨hf, ?_, ?_⟩ <;> rw [label_eq ht]
  · exact ht
  · exact dil_neg _ (depth_pos ..) hq

theorem Basin.tendsto (h : Z.Basin t p) (c : ℝ) :
    Tendsto (Z.sample c t p) atBot (𝓝 (Z.label c t p)) := /-impl-/ by
  have ht := change_limit h.limit c
  rwa [label_eq ht]

/-- Change of reference time law: just a phase dilation by the relative depth. -/
theorem Basin.label_change (h : Z.Basin t p) (c r : ℝ) :
    Z.label c t p = dilPhase Z.b (depth Z.b r c) (Z.label r t p) := /-impl-/ by
  exact label_eq (change_limit (h.tendsto r) c)

theorem Basin.label_neg (h : Z.Basin t p) (c : ℝ) : (Z.label c t p).2 0 < 0 := /-impl-/ by
  rw [h.label_change c 0]
  exact dil_neg _ (depth_pos ..) h.neg

/-! ## Homogeneity and invariance -/

theorem emit_dil (Z : Zoom) (c t a : ℝ) (p : Phase 3) :
    Z.emit c t (Ray.dil a p) = Ray.dil a (Z.emit c t p) := /-impl-/ by
  simp [emit, lift_slice, ← cot_com, cot_dil]

theorem read_dil (Z : Zoom) (c t a : ℝ) (p : Phase 3) :
    Z.read c t (Ray.dil a p) = Ray.dil a (Z.read c t p) := /-impl-/ by
  simp [read, lift_slice, ← cot_uncom, cot_dil]

theorem sample_dil (hf : Flows Z.g 0 t u p) (c : ℝ) {a : ℝ} (ha : 0 < a) :
    Z.sample c t (Ray.dil a p) u = Ray.dil a (Z.sample c t p u) := /-impl-/ by
  simp [sample, hf.flow_dil ha, read_dil]

-- begin internal

private theorem Basin.limit_dil (h : Z.Basin t p) (c : ℝ) {a : ℝ} (ha : 0 < a) :
    Tendsto (Z.sample c t (Ray.dil a p)) atBot (𝓝 (Ray.dil a (Z.label c t p))) := by
  have hc := (Ray.dil_reg a (Z.label c t p)).continuousAt
  refine (hc.tendsto.comp (tendsto_const_nhds.prodMk_nhds (h.tendsto c))).congr' ?_
  filter_upwards [eventually_le_atBot t] with u hu using (sample_dil (h.flows _ hu) c ha).symm

private theorem Basin.limit_flow (h : Z.Basin t p) (hf : Flows Z.g 0 t u p) (c) :
    Tendsto (Z.sample c u (flow Z.g 0 t u p)) atBot (𝓝 (Z.label c t p)) := by
  refine (h.tendsto c).congr' ?_
  filter_upwards [eventually_le_atBot t] with v hv
  rw [sample, sample, hf.flow_change (h.flows v hv)]

-- end internal

theorem Basin.dil (h : Z.Basin t p) {a : ℝ} (ha : 0 < a) :
    Z.Basin t (Ray.dil a p) := /-impl-/ by
  exact basin_of_limit (fun _ hu => (h.flows _ hu).to_dil ha) (h.limit_dil 0 ha)
    (mul_neg_of_pos_of_neg ha h.neg)

theorem Basin.label_dil (h : Z.Basin t p) (c : ℝ) {a : ℝ} (ha : 0 < a) :
    Z.label c t (Ray.dil a p) = Ray.dil a (Z.label c t p) := /-impl-/ by
  exact label_eq (h.limit_dil c ha)

theorem Basin.freq_pos (h : Z.Basin t p) : 0 < freq p := /-impl-/ by
  exact (h.flows t le_rfl).freq_start

theorem Basin.dir (h : Z.Basin t p) : Z.Basin t (dir p) := /-impl-/ by
  exact h.dil (inv_pos.mpr h.freq_pos)

theorem Basin.flow (h : Z.Basin t p) (hf : Flows Z.g 0 t u p) :
    Z.Basin u (flow Z.g 0 t u p) := /-impl-/ by
  refine basin_of_limit ?_ (h.limit_flow hf 0) h.neg
  intro v hv
  apply hf.change
  rcases le_total v t with ht | ht
  · exact h.flows v ht
  · exact hf.mono (mem_uIcc_of_le ht hv)

theorem Basin.label_flow (h : Z.Basin t p) (hf : Flows Z.g 0 t u p) (c : ℝ) :
    Z.label c u (Ray.flow Z.g 0 t u p) = Z.label c t p := /-impl-/ by
  exact label_eq (h.limit_flow hf c)

/-! ## Echo -/

theorem Echo.zsmul (h : Z.Echo L) (n : ℤ) : Z.Echo ((n:ℝ) * L) := /-impl-/ by
  have aux (f : X 4 → X 4) (hf : ∀ x, f (x + X.cons L 0) = f x + X.cons L 0) (x) :
      f (x + X.cons ((n:ℝ)*L) 0) = f x + X.cons ((n:ℝ)*L) 0 := by
    have hp : Periodic (fun x => f x - x) L := fun x => by simp [hf]
    have he := hp.int_mul n x
    rw [sub_eq_iff_eq_add.mp he]
    abel
  exact ⟨aux _ h.chart, aux _ h.unchart, h.g.int_mul n⟩

theorem echo_lift {f : X 4 → X 4} (hf : ∀ x, f (x + X.cons L 0) = f x + X.cons L 0)
    (t) : sliceLift f (t+L) = sliceLift f t := /-impl-/ by
  have hs : slice f (t+L) = slice f t := by
    funext x
    rw [slice, slice, show X.cons (t+L) x = X.cons t x + X.cons L 0 by
      rw [← X.cons_add, add_zero], hf]
    simp [X.tail_add]
  exact congrArg lift hs

theorem Echo.emit (h : Z.Echo L) (c t : ℝ) :
    Z.emit (c+L) (t+L) = Z.emit c t := /-impl-/ by
  funext p
  simp [Zoom.emit, echo_lift h.chart, comPhase]

theorem Echo.read (h : Z.Echo L) (c t : ℝ) :
    Z.read (c+L) (t+L) = Z.read c t := /-impl-/ by
  funext p
  simp [Zoom.read, echo_lift h.unchart, uncomPhase]

/-- Sampling echoes. Only intended on `Flows` as usual; in fact it holds
without this hypothesis due to the definition of flow on junk inputs. -/
theorem Echo.sample (h : Z.Echo L) (_hf : Flows Z.g 0 t u p) (c : ℝ) :
    Z.sample (c+L) (t+L) p (u+L) = Z.sample c t p u := /-impl-/ by
  rw [Zoom.sample, Zoom.sample, h.read, flow_periodic h.g]

-- begin internal

private theorem Echo.limit (h : Z.Echo L) (hp : Z.Basin t p) (c : ℝ) :
    Tendsto (Z.sample (c+L) (t+L) p) atBot (𝓝 (Z.label c t p)) := by
  have ht := tendsto_atBot_add_const_right atBot (-L) tendsto_id
  refine ((hp.tendsto c).comp ht).congr' ?_
  filter_upwards [ht.eventually (eventually_le_atBot t)] with v hv
  simpa using! (h.sample (hp.flows (v+ -L) hv) c).symm

-- end internal

theorem Echo.basin (h : Z.Echo L) (hp : Z.Basin t p) :
    Z.Basin (t+L) p := /-impl-/ by
  refine basin_of_limit ?_ (h.limit hp 0) hp.neg
  intro v hv
  simpa using (flows_periodic h.g).mpr (hp.flows (v-L) (by linarith))

theorem Echo.label (h : Z.Echo L) (hp : Z.Basin t p) (c : ℝ) :
    Z.label (c+L) (t+L) p = Z.label c t p := /-impl-/ by
  exact label_eq (h.limit hp c)

theorem Echo.align (h : Z.Echo L) : Z.align.Echo L := /-impl-/ by
  refine ⟨fun _ => rfl, fun _ => rfl, fun x => ?_⟩
  change Z.metric (x + X.cons L 0) = Z.metric x
  simp only [metric, pullMetric, jac_of_shift h.chart, h.chart, h.g _]

/-! ## Chart changes -/

-- begin internal

section

variable {f g : X 4 → X 4}

private theorem chart_of_left (x) (hf : CAt 3 f x) (hg : CAt 3 g (f x))
    (he : Function.LeftInverse g f) (ht : ∀ y, f y 0 = y 0) : ChartAt 2 f x :=
  ⟨hf, .of_forall ht,
    jac_left_det (hg.diff (by decide)) (hf.diff (by decide)) (.of_forall he)⟩

private theorem cot_cancel (hf : ∀ x, ChartAt 2 f x) (hg : ∀ x, ChartAt 2 g x)
    (he : Function.LeftInverse g f) (t) (p : Phase 3) :
    cot g t (cot f t p) = p := by
  rw [← (hf _).cot_comp (hg _), show g ∘ f = id from funext he, cot_id]

private theorem pull_cancel (hf : ∀ x, ChartAt 2 f x) (hg : ∀ x, ChartAt 2 g x)
    (he : Function.LeftInverse g f) (G : GField) :
    pullMetric f (pullMetric g G) = G := by
  funext x
  rw [← pullMetric_comp _ ((hg _).reg.diff le_add_self) ((hf _).reg.diff le_add_self),
    show g ∘ f = id from funext he, pullMetric_id]
end

-- end internal

namespace Charted
variable (h : Z.Charted)
include h

theorem chart (x : X 4) : ChartAt 2 Z.chart x := /-impl-/ by
  exact chart_of_left x (h.reg _ trivial) (h.inverse _ trivial) h.left h.time

theorem unchart (x : X 4) : ChartAt 2 Z.unchart x := /-impl-/ by
  exact chart_of_left x (h.inverse _ trivial) (h.reg _ trivial) h.right fun y =>
    by rw [← h.time (Z.unchart y), h.right y]

theorem unchart_chart (t p) : cot Z.unchart t (cot Z.chart t p) = p := /-impl-/ by
  exact cot_cancel h.chart h.unchart h.left t p

theorem chart_unchart (t p) : cot Z.chart t (cot Z.unchart t p) = p := /-impl-/ by
  exact cot_cancel h.unchart h.chart h.right t p

theorem read_emit (c t : ℝ) (p : Phase 3) :
    Z.read c t (Z.emit c t p) = p := /-impl-/ by
  rw [read, emit, lift_slice, lift_slice, h.unchart_chart, ← cot_com, ← cot_uncom]
  exact cot_cancel (fun _ => chart_com ..) (fun _ => chart_uncom ..) (uncom_com _ _ _) _ _

theorem emit_read (c t : ℝ) (p : Phase 3) :
    Z.emit c t (Z.read c t p) = p := /-impl-/ by
  rw [emit, read, lift_slice, lift_slice, ← cot_com, ← cot_uncom,
    cot_cancel (fun _ => chart_uncom ..) (fun _ => chart_com ..) (com_uncom _ _ _),
    h.chart_unchart]

theorem event_read (c t : ℝ) (p : Phase 3) :
    event t (Z.read c t p) = uncom focus Z.b c (Z.unchart (event t p)) := /-impl-/ by
  rw [read, lift_slice, ← cot_uncom, (chart_uncom (k := ⊤) ..).event_cot, (h.unchart _).event_cot]

theorem event_emit (c t : ℝ) (p : Phase 3) :
    event t (Z.emit c t p) = Z.chart (com focus Z.b c (event t p)) := /-impl-/ by
  rw [emit, lift_slice, ← cot_com, (h.chart _).event_cot, (chart_com (k := ⊤) ..).event_cot]

theorem cot_read (c t : ℝ) :
    cot (uncom focus Z.b c ∘ Z.unchart) t = Z.read c t := /-impl-/ by
  funext p
  rw [read, lift_slice, ← cot_uncom]
  exact (h.unchart _).cot_comp (chart_uncom ..)

theorem cot_emit (c t : ℝ) :
    cot (Z.chart ∘ com focus Z.b c) t = Z.emit c t := /-impl-/ by
  funext p
  rw [emit, lift_slice, ← cot_com]
  exact (chart_com ..).cot_comp (h.chart _)

theorem emit_reg : COn 2 (fun a : Launch => Z.emit a.1 a.2.1 a.2.2) univ := /-impl-/ by
  intro x _
  have hd : CAt 2 (fun a : Launch => depth Z.b a.1 a.2.1) x := by
    unfold depth CAt; fun_prop
  have hreg : CAt 2 (Function.uncurry (dilPhase Z.b)) (depth Z.b x.1 x.2.1, x.2.2) :=
    (dilPhase_reg _ _ (depth_pos ..)).lower le_top
  have hdil := hreg.comp x (hd.prodMk contDiffAt_id.snd.snd)
  exact (h.chart _).cot_reg.comp x
    (contDiffAt_id.snd.fst.prodMk (contDiffAt_const.add hdil))

theorem read_reg : COn 2 (fun a : Launch => Z.read a.1 a.2.1 a.2.2) univ := /-impl-/ by
  intro x _
  have hd : CAt 2 (fun a : Launch => (depth Z.b a.1 a.2.1)⁻¹) x := by
    unfold depth CAt; fun_prop (disch := positivity)
  have hc := ((h.unchart (event _ _)).cot_reg.comp x contDiffAt_id.snd).sub
    (contDiffAt_const (c := (focus, 0)))
  exact ((dilPhase_reg Z.b (_, _) (inv_pos.mpr (depth_pos ..))).lower le_top).comp x (hd.prodMk hc)

theorem pull_unchart : pullMetric Z.unchart Z.metric = Z.g := /-impl-/ by
  exact pull_cancel h.unchart h.chart h.right _

-- begin internal

omit h in
private theorem pull_uncom (Z : Zoom) (c) :
    pullMetric (uncom focus Z.b c) (Z.moving c) = Z.metric := by
  exact pull_cancel (fun _ => chart_uncom ..) (fun _ => chart_com ..) (com_uncom _ _ _) _

private theorem into_align (hf : Flows Z.g 0 t u p) :
    Flows Z.metric 0 t u (cot Z.unchart t p) ∧
      flow Z.metric 0 t u (cot Z.unchart t p) = cot Z.unchart u (flow Z.g 0 t u p) := by
  rw [← h.pull_unchart] at hf ⊢
  exact hf.map_cot_null (fun _ _ => h.unchart _)

-- end internal

/-- `sample` is the trajectory in the moving chart. -/
theorem sample_flow (hf : Flows Z.g 0 t u p) (c : ℝ) :
    Flows (Z.moving c) 0 t u (Z.read c t p) ∧
      Z.sample c t p u = flow (Z.moving c) 0 t u (Z.read c t p) := /-impl-/ by
  obtain ⟨hh, he⟩ := h.into_align hf
  rw [← pull_uncom Z c] at hh he
  obtain ⟨hh, hw⟩ := hh.map_cot_null (fun _ _ => chart_uncom ..)
  rw [sample]
  simp only [read, lift_slice, ← cot_uncom]
  exact ⟨hh, by rw [hw, he]⟩

theorem flows_iff (c : ℝ) :
    Flows (Z.moving c) 0 t u (Z.read c t p) ↔ Flows Z.g 0 t u p := /-impl-/ by
  refine ⟨fun hf => ?_, fun hf => (h.sample_flow hf c).1⟩
  unfold moving metric at hf
  have ha := (hf.map_cot_null (fun _ _ => chart_com ..)).1
  have hb := (ha.map_cot_null (fun _ _ => h.chart _)).1
  rw [cot_com] at hb
  change Flows Z.g 0 t u (Z.emit c t (Z.read c t p)) at hb
  rwa [h.emit_read] at hb

theorem sample_deriv (hf : Flows Z.g 0 t u p) (c : ℝ) :
    HasDerivAt (Z.sample c t p) (rhs (Z.moving c) 0 u (Z.sample c t p u)) u := /-impl-/ by
  obtain ⟨hh, e⟩ := h.sample_flow hf c
  rw [e]
  exact hh.hasDerivAt.congr_of_eventuallyEq
    (Eventually.mono ((isOpen_flows.mem_nhds hf) : ∀ᶠ v in 𝓝 u, Flows Z.g 0 t v p)
      (fun v hv => (h.sample_flow hv c).2))

theorem sample_reg (hf : Flows Z.g 0 t u p) (c : ℝ) :
    CAt 1 (fun b : ℝ × Launch => Z.view b.1 b.2) (u, c, t, p) := /-impl-/ by
  let a : ℝ × Launch := (u, c, t, p)
  have hh := hf.reg.comp a (contDiffAt_id.snd.snd.fst.prodMk
    (contDiffAt_id.fst.prodMk contDiffAt_id.snd.snd.snd))
  have hc := ((h.read_reg _ trivial).lower (by decide)).comp a
    (contDiffAt_id.snd.fst.prodMk (contDiffAt_id.fst.prodMk hh))
  exact hc

theorem sample_omega (hf : Flows Z.g 0 t u p) (c : ℝ) (v w : Phase 3) :
    let d := fderiv ℝ (fun q => Z.sample c t q u) p
    omega (d v) (d w) = omega v w := /-impl-/ by
  simp only [sample, ← h.cot_read]
  have hg : ChartAt 2 (uncom focus Z.b c ∘ Z.unchart) (event u (flow Z.g 0 t u p)) :=
    (h.unchart _).comp (chart_uncom ..)
  have hr : DifferentiableAt ℝ (cot (uncom focus Z.b c ∘ Z.unchart) u) (flow Z.g 0 t u p) :=
    hg.cot_reg.right.diff (by decide)
  rw [fderiv_fun_comp p hr hf.differentiableAt]
  exact (lift_omega (hg.slice_reg.right.lower (by decide)) hg.slice_ne _ _).trans
    (hf.symplectic v w)

theorem sample_taut (hf : Flows Z.g 0 t u p) (c : ℝ) (w : Phase 3) :
    taut (Z.sample c t p u) (fderiv ℝ (fun q => Z.sample c t q u) p w) = taut p w := /-impl-/ by
  exact taut_of_symplectic (h.sample_reg hf c).right.right.right.diff1
    (h.sample_omega hf c) (fun _ => sample_dil hf c) w

/-! ## Zoom in aligned -/

theorem flows_align :
    Flows Z.align.g 0 t u p ↔ Flows Z.g 0 t u (cot Z.chart t p) := /-impl-/ by
  constructor
  · intro hf
    change Flows (pullMetric Z.chart Z.g) 0 t u p at hf
    exact (hf.map_cot_null (fun _ _ => h.chart _)).1
  · intro hf
    have ha := (h.into_align hf).1
    rwa [h.unchart_chart] at ha

theorem sample_align (hf : Flows Z.align.g 0 t u p) (c : ℝ) :
    Z.align.sample c t p u = Z.sample c t (cot Z.chart t p) u := /-impl-/ by
  change Flows (pullMetric Z.chart Z.g) 0 t u p at hf
  have he := (hf.map_cot_null (fun _ _ => h.chart _)).2
  simp only [sample, he, read, lift_slice, h.unchart_chart]
  simp [Zoom.align, cot_id, metric]

theorem basin_align :
    Z.align.Basin t p ↔ Z.Basin t (cot Z.chart t p) := /-impl-/ by
  constructor
  · intro hb
    refine basin_of_limit (c := 0) (fun v hv => h.flows_align.mp (hb.flows v hv))
      (hb.limit.congr' ?_) hb.neg
    filter_upwards [eventually_le_atBot t] with v hv using h.sample_align (hb.flows v hv) _
  · intro hb
    refine basin_of_limit (c := 0) (fun v hv => h.flows_align.mpr (hb.flows v hv))
      (hb.limit.congr' ?_) hb.neg
    filter_upwards [eventually_le_atBot t] with v hv using
      (h.sample_align (h.flows_align.mpr (hb.flows v hv)) _).symm

theorem label_align (hp : Z.align.Basin t p) (c : ℝ) :
    Z.align.label c t p = Z.label c t (cot Z.chart t p) := /-impl-/ by
  refine (label_eq ((hp.tendsto c).congr' ?_)).symm
  filter_upwards [eventually_le_atBot t] with v hv using h.sample_align (hp.flows v hv) _

end Charted

/-! ## Symplecticity -/

namespace Decodes

variable (h : Z.Decodes)
include h

theorem label_reg (hp : Z.Basin t p) (c : ℝ) : CAt 1 (Z.label c t) p := /-impl-/ by
  exact (h.aim c hp).right.right

theorem sample_df (hp : Z.Basin t p) (c) (v) :
    Tendsto (fun u => fderiv ℝ (fun q => Z.sample c t q u) p v) atBot
      (𝓝 (fderiv ℝ (Z.label c t) p v)) := /-impl-/ by
  refine tendsto_of_follows (fun u hu => ?_)
  let i (q : Phase 3) := (c, t, q)
  have hi : CAt 1 i p := by unfold CAt i; fun_prop
  have hc := h.cv hp (cv_const (a := i p)) hu
  have hh := CvJet.comp (f := i) hc (CvJet.fixed hi cv_const)
  have hv := (hh.fderiv_cv le_rfl).clm_apply (cv_const (a := v))
  exact hv

/-- Symplecticity passes to the limit. At fixed launch and reference times.
(This is a pointwise identity; `Decodes` also provides injectivity.) -/
theorem label_omega (hp : Z.Basin t p) (c : ℝ) (v w : Phase 3) :
    omega (fderiv ℝ (Z.label c t) p v) (fderiv ℝ (Z.label c t) p w) = omega v w := /-impl-/ by
  have hc : Continuous (Function.uncurry (omega (n := 3))) := by
    unfold Function.uncurry omega taut dotProduct; fun_prop
  have ht := (hc.tendsto _).comp ((h.sample_df hp c v).prodMk_nhds (h.sample_df hp c w))
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr'
    ((eventually_le_atBot t).mono (fun u hu =>
      (h.toCharted.sample_omega (hp.flows u hu) c v w).symm)))

theorem label_bijective (hp : Z.Basin t p) (c : ℝ) :
    Function.Bijective (fderiv ℝ (Z.label c t) p) := /-impl-/ by
  exact bijective_of_symplectic (h.label_omega hp c)

theorem label_taut (hp : Z.Basin t p) (c : ℝ) (w : Phase 3) :
    taut (Z.label c t p) (fderiv ℝ (Z.label c t) p w) = taut p w := /-impl-/ by
  exact taut_of_symplectic (h.label_reg hp c).diff1 (h.label_omega hp c)
    (fun _ => hp.label_dil c) w

/-- Time differential from phase differential, by invariance under flow. -/
theorem label_time (hp : Z.Basin t p) (c d : ℝ) (w : Phase 3) :
    fderiv ℝ (fun q => Z.label c q.1 q.2) (t, p) (d, w) =
      fderiv ℝ (Z.label c t) p (w - d • rhs Z.g 0 t p) := /-impl-/ by
  let f (q : ℝ × ℝ × Phase 3) := flow Z.g 0 q.1 q.2.1 q.2.2
  have hf := hp.flows t le_rfl
  have hu : Moves f (t, t, p) (d, 0, w) p (w - d • rhs Z.g 0 t p) := by
    refine ⟨hf.reg.diff1, flow_self, ?_⟩
    unfold f
    rw [hf.fderiv_all, show flow Z.g 0 t t = id from funext (fun _ => flow_self)]
    simp
  have m := Moves.id (t, p) (d, w)
  have mi := m.fst.pair ((Moves.const _ _ t).pair m.snd)
  have mh := (mi.trans hu).trans (Moves.of_diff (h.label_reg hp c).diff1)
  refine (mh.congr ?_).velocity
  filter_upwards [h.nhds hp, mi.diff.continuousAt.eventually hf.eventually] with q hq hg
  exact (hq.label_flow hg c).symm

end Decodes
end Zoom

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge
