module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Handoff.Reference
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Handoff.Raw
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Handoff.Window
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Wing.QuadDomain
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.PhysicalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SpinRot
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.FocusScale
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Wings
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Seam.RefMap
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Handoff.Unit
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.PhysicalZoom

/-!
# Patches and apertures of the metric gluing

We use the two cylindrical variables

* `χ = p*x` on the past wing,
* `f*x` on the future wing.

They sum to `delay*x ≈ 2` at large radii. With `A` sufficiently large, in
the region to be glued (`zone`) the strip just above `χ = 1` lies in
both wings, with a margin. The agreement of the patches uses an actual
transition map on this strip; on it we read the metric from the
past wing via an interpolating chart.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Handoff

set_option autoImplicit false
noncomputable section
open SmoothBranching

open Set Filter Kerr
open AP hiding Pt
open scoped Topology ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

open Spatial

/-! ## Wing parameters -/

section

/-- Chart parameters when using wing solutions. -/
def Chart.wing : Chart → Wing
  | .P | .B => .past
  | .F => .future

def Chart.shift (s : Chart) (A : ℝ) : ℝ := match s with
  | .P | .B => -(4 * A)
  | .F => 4 * A

/-- Map to AP, at zoom r (r=1 for original scale). -/
def Chart.toAP (s : Chart) (A r : ℝ) (a : V 3) :=
  s.map r⁻¹ (r⁻¹ * s.shift A) a

def f (A : ℝ) (z : V 4) := q A z + (offset - x z)
def χ (A : ℝ) (z : V 4) := p A z * x z

/-- Blend in the strip `1.005 < χ < 1.03`; the transition
itself occurs on `1.01 < χ < 1.02`. -/
def Strip (A : ℝ) (z : V 4) : Prop :=
  z ∈ zone 0.02 ∧ χ A z ∈ Ioo 1.005 1.03

/-- Interior of a wing, in its own Cartesian AP chart. -/
structure Inside (w : Wing) (A : ℝ) (z : V 4) : Prop where
  depth : x z ∈ Ioo 0 2
  time : w.start A < z 0
  top : z 0 * x z < w.high

variable {A r : ℝ} {z : V 4}

lemma scaled_lt {x : ℝ} (hr : 1 ≤ r) (hz : x < 2) : r⁻¹ * x < 2 :=
  (mul_lt_mul_of_pos_left hz (inv_pos.mpr (zero_lt_one.trans_le hr))).trans_le
    (mul_le_of_le_one_left (by norm_num) (inv_le_one_of_one_le₀ hr))

namespace Chart

variable (s : Chart) (A r : ℝ) (a : V 3)

private lemma toAP_one : s.toAP A 1 a = s.map 1 (s.shift A) a := by
  rw [toAP, inv_one, one_mul]

lemma x_toAP (hz : x z < 2) : x (s.toAP A r a z) = x z :=
  x_map _ _ _ _ hz

lemma P_time (z : V 4) : P.toAP A 1 a z 0 = p A z := by
  rw [toAP_one, map_time, time, lag, o, shift, p, advanced, one_mul, one_mul, one_mul, sub_eq_add_neg]

lemma F_time (z : V 4) : F.toAP A 1 a z 0 = f A z := by
  rw [toAP_one, map_time, time, lag, o, shift, f, q, neg_one_mul, one_mul, one_mul]
  abel

lemma B_time (z : V 4) : B.toAP A 1 a z 0 = z 0 - 4 * A := by
  rw [toAP_one, map_time, time, lag, o, shift, one_mul, add_zero, sub_eq_add_neg]

lemma P_trans (z : V 4) : P.toAP A 1 a z = radial a z + tx (-(4 * A)) 0 := by
  rw [toAP_one, map, radial, phase, time, lag, o, shift, one_mul, one_mul, one_mul]
  unfold polar
  rw [← tx_add, add_zero]

lemma radial_eq : radial a = P.map 1 0 a := by
  funext z
  rw [radial, map, time, lag, o, phase, one_mul, one_mul, one_mul, add_zero]

lemma B_trans (z : V 4) : B.toAP A 1 a z = z + tx (-(4 * A)) 0 := by
  rw [toAP_one, map, phase, time, lag, o, shift, one_mul, add_zero, rot_zero]
  conv_rhs => rw [← polar_repr z]
  unfold polar
  rw [← tx_add, add_zero]

lemma cd_toAP_one (hz : x z ∈ Ioo 0 2) (hf : s = .F → x z < 0.1) :
    ContDiffAt ℝ ∞ (s.toAP A 1 a) z := by
  rw [toAP_one]
  exact cd_map _ _ _ _ one_pos hz fun h => (one_mul _).trans_lt ((hf h).trans (by norm_num))

variable {r}

lemma zoom_toAP (hr : 1 ≤ r) (hz : x z < 2) :
    s.toAP A 1 a (zoom r z) = zoom r (s.toAP A r a z) := by
  have ht : s.time 1 (s.shift A) (zoom r z) = r * s.toAP A r a z 0 := by
    have h0 := (zero_lt_one.trans_le hr).ne'
    rw [toAP, map_time]
    cases s <;> simp only [time, lag, o, x_zoom hz (scaled_lt hr hz), zoom_time, one_mul,
      mul_add, mul_zero, neg_one_mul, mul_neg, mul_inv_cancel_left₀ h0]
  rw [toAP_one, map, ht, x_zoom hz (scaled_lt hr hz), ang_zoom hz (scaled_lt hr hz)]
  conv_rhs => rw [zoom]
  rw [one_mul, toAP, x_map _ _ _ _ hz, ang_map _ _ _ _ hz]

end Chart

lemma continuousAt_p (A : ℝ) (hx : 0 < x z) : ContinuousAt (p A) z :=
  (adv_cont hx).sub continuousAt_const

lemma continuousAt_χ (A : ℝ) (hx : 0 < x z) : ContinuousAt (χ A) z :=
  (continuousAt_p A hx).mul continuous_x.continuousAt

lemma P_inside (a : V 3) (hz : z ∈ zone 0.02)
    (hp : A < p A z) (hc : χ A z < 1.03) :
    Inside .past A (Chart.P.toAP A 1 a z) := by
  constructor
  · rw [Chart.x_toAP _ _ _ _ (zone_depth hz).2]
    exact zone_depth hz
  · rw [Chart.P_time]
    exact hp
  · rw [Chart.x_toAP _ _ _ _ (zone_depth hz).2, Chart.P_time]
    exact hc.trans (by norm_num [Wing.high])

namespace GoodSize

variable (h : GoodSize A)
include h

lemma lt_strip_p (hz : z ∈ zone 0.02) (hc : 1.005 < χ A z) :
    3 * A < p A z :=
  (h.split hz.1 (zone_depth hz).1 (le_trans (by norm_num) hc.le)).2.1

lemma small_future (hz : z ∈ zone 0.02) (hc : 1.005 < χ A z) : x z < 0.1 := by
  have hx := (zone_depth hz).1
  have hqx := (h.split hz.1 hx (le_trans (by norm_num) hc.le)).2.2.1
  have hq : 100 < q A z := by linarith only [h.q_lb hz.1, h.large]
  linarith only [hqx, mul_lt_mul_of_pos_right hq hx]

lemma compact_or_late (z : V 4) : advanced z < 5.5 * A ∨ A < p A z := by
  refine or_iff_not_imp_left.mpr fun he => ?_
  unfold p
  linarith only [he, h.pos]

lemma compact_p (hp : advanced z < 5.5 * A) : p A z < 2 * A := by
  unfold p
  linarith only [hp, h.pos]

lemma compact_χ (hz : z ∈ zone 0.02) (hp : advanced z < 5.5 * A) : χ A z < 0.99 := by
  refine lt_of_not_ge fun hc => ?_
  exact ((h.split hz.1 (zone_depth hz).1 hc).2.1.trans (h.compact_p hp)).not_ge
    (mul_le_mul_of_nonneg_right (by norm_num) h.pos.le)

private lemma p_add_f (hz : z ∈ zone 0.02) (hc : 1.005 < χ A z) :
    p A z + f A z = delay (x z) := by
  have hr := delay_sub_vShift (zone_depth hz).1
    ((h.small_future hz hc).trans_le (by norm_num))
  rw [f, ← add_assoc, p_add_q, ← hr, add_sub_cancel]

lemma f_lb (hz : z ∈ zone 0.02) : 0.9 * q A z < f A z := by
  rw [f]
  linarith only [h.q_lb hz.1, h.large, (abs_le.mp h.offset).1, hz.2.1.2]

private lemma sum_near (hz : z ∈ zone 0.02) (hc : 1.005 < χ A z) :
    χ A z + f A z * x z ∈ Ioo 1.999 2.001 := by
  have hv : A ≤ vShift (x z) := by
    rw [← p_add_q A z]
    linarith only [h.q_lb hz.1, h.pos, h.lt_strip_p hz hc]
  rw [χ, ← add_mul, h.p_add_f hz hc]
  exact (h.far (zone_depth hz).1 (.inl hv)).2.2.1

lemma F_inside (a : V 3) (hz : z ∈ zone 0.02) (hc : 1.005 < χ A z) :
    Inside .future A (Chart.F.toAP A 1 a z) := by
  constructor
  · rw [Chart.x_toAP _ _ _ _ (zone_depth hz).2]
    exact zone_depth hz
  · rw [Chart.F_time]
    show 3 * A < _
    linarith only [h.f_lb hz, h.q_lb hz.1, h.pos]
  · rw [Chart.x_toAP _ _ _ _ (zone_depth hz).2, Chart.F_time]
    show _ < 1
    linarith only [hc, (h.sum_near hz hc).2]

private lemma band_lb (hz : Strip A z) : 0.95 ≤ f A z * x z := by
  linarith only [hz.2.2, (h.sum_near hz.1 hz.2.1).1]

end GoodSize

end

open Chart Spatial.Seam

/-! ## Lifting to cylindrical variables

`Over z u` means that `u` (log-time, depth-product, unit spinor)
represents the Cartesian AP point `z`. To compute derivatives of the
interpolation we can use a local section. A zoom by `r` is a translation
by `log r` in these variables. -/

structure Over (z : V 4) (u : Pt) : Prop where
  unit : qsq u.q = 1
  depth : u.ap.w < 2
  proj : project u = z

variable {A r : ℝ} {a : V 3} {z : V 4} {u : Pt}

lemma exists_section (ht : 0 < z 0) (hz : x z < 2) :
    ∃ g, ContDiffAt ℝ ∞ g z ∧ ∀ᶠ y in 𝓝 z, Over y (g y) := by
  obtain ⟨g, hg, he⟩ := unit_section hz
  have hv : ∀ᶠ y in 𝓝 z, 0 < (g y).v := by
    filter_upwards [he, (continuous_apply 0).continuousAt (Ioi_mem_nhds ht)]
      with y he ht
    change 0 < event (g y) 0
    rw [he.2.2]; exact ht
  refine ⟨fromAP ∘ g, (contDiffAt_fromAP hv.self_of_nhds).comp z hg, ?_⟩
  filter_upwards [hv, he] with _ hv he
  rw [Function.comp_apply]
  exact ⟨he.1, by rw [ap_fromAP hv]; exact he.2.1,
    by rw [project, ap_fromAP hv]; exact he.2.2⟩

lemma Over.ne (h : Over z u) : u.q ≠ 0 :=
  ne_zero_of_qsq h.unit

lemma Over.time (h : Over z u) : Real.exp u.t = z 0 := h.proj ▸ rfl

section
variable [PhysicalAPI]

lemma cd_project (hne : u.q ≠ 0) : ContDiffAt ℝ ∞ project u :=
  (cd_event (p := u.ap) hne).comp u (contDiffAt_ap u)

lemma project_tick (hr : 1 ≤ r) (hu : u.q ≠ 0) (hw : u.ap.w < 2) :
    project (tick r u) = zoom r (project u) := by
  rw [project, tick_ap (zero_lt_one.trans_le hr), ← zoom_event (p := u.ap) hu hw]; rfl

private lemma Over.shift (h : Over z u) (hr : 1 ≤ r) :
    Over (zoom r z) (tick r u) := by
  constructor
  · exact h.unit
  · rw [tick_ap (zero_lt_one.trans_le hr)]; exact scaled_lt hr h.depth
  · rw [project_tick hr h.ne h.depth, h.proj]

namespace Over

lemma w (h : Over z u) : u.ap.w = x z :=
  h.proj ▸ (x_event (p := u.ap) h.ne h.depth).symm

private lemma angle (h : Over z u) : n u.q = ang z :=
  h.proj ▸ (ang_event (p := u.ap) h.ne h.depth).symm

lemma second (h : Over z u) : u.x = z 0 * x z := by
  rw [← h.time, ← h.w]
  exact congrArg Pt.x (fromAP_ap _).symm

end Over
end

/-!
## The interpolating chart

On the strip we will read the metric from the past wing. We design
the chart as an interpolation of the *spatial* transition with the
reference transition. At the two sides of the strip this reproduces
exactly the metrics read using the unperturbed charts into the past
and future wings respectively.

The interpolation is done in the cylindrical variables (including
spinor variable). This is compatible both with the fiber action
and with translations along the cylinder, and makes the comparison at
all zooms simple. Smoothness after descent needs nonvanishing in the
spinor slot, later checked from the estimates.
-/

/-- Take the error in the seam map, cut off by aperture. -/
def interpolate (b e : Pt) :=
  b + Real.smoothTransition (100 * (b.x - 1.01)) • e

def bridge (a : V 3) (W : Wings) (u : Pt) :=
  interpolate (reference a u) (W.seam u - reference a u)

/-- Chart into the past wing on the strip. -/
def bridgeMap (A : ℝ) (a : V 3) (W : Wings) :=
  project ∘ bridge a W ∘ fromAP ∘ liftPt ∘ F.toAP A 1 a

lemma interpolate_tick (b e : Pt) (r : ℝ) :
    interpolate (tick r b) e = tick r (interpolate b e) :=
  Prod.ext (Prod.ext (add_assoc ..) rfl) rfl

lemma cd_interpolate : ContDiff ℝ ∞ (Function.uncurry interpolate) :=
  contDiff_fst.add ((Real.smoothTransition.contDiff.comp
    (contDiff_const.mul (contDiff_fst.fst.snd.sub contDiff_const))).smul contDiff_snd)

private lemma interpolate_turn (b v : Pt) (c : ℂ) :
    interpolate (AP.Pt.turn c b) (AP.Pt.turn c v - AP.Pt.turn c b) =
      AP.Pt.turn c (interpolate b (v - b)) := by
  let t := Real.smoothTransition (100 * (b.x - 1.01))
  refine Prod.ext rfl ?_
  change c • b.q + t • (c • v.q - c • b.q) = c • (b.q + t • (v.q - b.q))
  rw [smul_add, ← smul_sub, smul_comm]

private lemma project_turn {c : ℂ} (hc : c ≠ 0) :
    project (AP.Pt.turn c u) = project u :=
  congrArg (polar _ _) (n_smul hc _)

lemma Strip.eventually (hz : Strip A z) : ∀ᶠ y in 𝓝 z, Strip A y :=
  inter_mem (zone_mem_nhds hz.1)
    (continuousAt_χ _ (zone_depth hz.1).1 (Ioo_mem_nhds hz.2.1 hz.2.2))

variable (h : GoodSize A) {W : Wings}
include h

private lemma cd_strip_F (hz : Strip A z) :
    ContDiffAt ℝ ∞ (F.toAP A 1 a) z :=
  cd_toAP_one _ _ _ (zone_depth hz.1) fun _ => h.small_future hz.1 hz.2.1

private lemma pPos (hz : Strip A z) : 0 < p A z :=
  lt_trans (mul_pos (by norm_num) h.pos) (h.lt_strip_p hz.1 hz.2.1)

variable [PhysicalAPI]

omit h in
private lemma ap_w (hz : Strip A z) (hu : Over (F.toAP A 1 a z) u) :
    u.ap.w = x z := hu.w.trans (x_toAP _ _ _ _ (zone_depth hz.1).2)

private lemma delay_diff (hz : Strip A z) (hu : Over (F.toAP A 1 a z) u) :
    delay u.ap.w - u.ap.v = p A z := by
  rw [ap_w hz hu, ← h.p_add_f hz.1 hz.2.1,
    show u.ap.v = f A z from hu.time.trans (F_time ..), add_sub_cancel_right]

lemma strip_band (hz : Strip A z) (hu : Over (F.toAP A 1 a z) u) :
    Wing.future.band A u := by
  have hi := h.F_inside a hz.1 hz.2.1
  refine ⟨⟨?_, ?_, hu.ne⟩, ?_⟩
  · exact hi.time.le.trans hu.time.ge
  · rw [hu.second]
    exact ⟨mul_pos ((Wing.start_pos h.pos _).trans hi.time) hi.depth.1, hi.top.le⟩
  · change 0.95 ≤ u.x
    rw [hu.second, F_time, x_toAP _ _ _ _ (zone_depth hz.1).2]
    exact h.band_lb hz

lemma cd_reference_strip (hz : Strip A z) (hu : Over (F.toAP A 1 a z) u) :
    ContDiffAt ℝ ∞ (reference a) u := by
  apply contDiffAt_reference
  · rw [ap_w hz hu]; exact (zone_depth hz.1).1.ne'
  · rw [ap_w hz hu]; exact gap_ne ((h.small_future hz.1 hz.2.1).trans (by norm_num))
  · rw [delay_diff h hz hu]; exact (pPos h hz).ne'

omit [PhysicalAPI] in
lemma strip_lift (hz : Strip A z) :
    ∃ l : V 4 → Pt, ContDiffAt ℝ ∞ l z ∧ ∀ᶠ y in 𝓝 z, Over (F.toAP A 1 a y) (l y) := by
  have hi := h.F_inside a hz.1 hz.2.1
  obtain ⟨g, hg, he⟩ := exists_section ((Wing.start_pos h.pos _).trans hi.time) hi.depth.2
  have hc := cd_strip_F (a := a) h hz
  exact ⟨g ∘ F.toAP A 1 a, hg.comp z hc, hc.continuousAt.eventually he⟩

/-- Descent through any lift above the chart. -/
lemma bridgeMap_eq (hw : W.Ok A) (hz : Strip A z) (hu : Over (F.toAP A 1 a z) u) :
    bridgeMap A a W z = project (bridge a W u) := by
  obtain ⟨c, hc, he⟩ := liftPt_event (p := u.ap) hu.ne hu.depth
  have he' : fromAP (liftPt (F.toAP A 1 a z)) = AP.Pt.turn c u := by
    rw [← hu.proj, project, he]
    exact fromAP_ap (AP.Pt.turn c u)
  have he := (hw.seam u (strip_band h hz hu)).equiv
  change project (bridge a W (fromAP (liftPt (F.toAP A 1 a z)))) = _
  rw [he', bridge, he c hc, reference_turn, interpolate_turn, project_turn hc]
  rfl

/-! ## Formulas at any zoom -/

omit h in
lemma future_tick (hr : 1 ≤ r) (hz : x z < 2)
    (ho : Over (F.toAP A r a z) u) :
    Over (F.toAP A 1 a (zoom r z)) (tick r u) := by
  rw [zoom_toAP _ _ _ hr hz]
  exact ho.shift hr

/-- Reference lift on the past side; `u` is the lift on the future side. -/
def base (m : ℝ) (a : V 3) (y : V 4) (u : Pt) :=
  fromAP ((y 0, x y), rotLift a (turn (m * x y)) u.q)

lemma base_law (hr : 1 ≤ r) (hz : x z < 2) (hs : Strip A (zoom r z))
    (hu : Over (F.toAP A r a z) u) :
    let y := P.toAP A r a z
    Over y (base r⁻¹ a y u) ∧
    reference a (tick r u) = tick r (base r⁻¹ a y u) := by
  intro y
  have hr' := zero_lt_one.trans_le hr
  have hx : x y = x z := x_toAP _ _ _ _ hz
  have hp : p A (zoom r z) = r * y 0 := by
    rw [← P_time _ a, zoom_toAP _ _ _ hr hz, zoom_time]
  have ht : 0 < y 0 := pos_of_mul_pos_right ((pPos h hs).trans_eq hp) hr'.le
  let v := rotLift a (turn (r⁻¹ * x y)) u.q
  have he : (base r⁻¹ a y u).ap = ((y 0, x y), v) := ap_fromAP ht
  have ha : n v = ang y := by
    unfold v y
    rw [n_rotLift, hx, hu.angle, toAP, toAP, ang_map _ _ _ _ hz, ang_map _ _ _ _ hz,
      ← rot_add, phase, phase, add_sub_cancel]
  constructor
  · constructor
    · exact (qsq_rotLift ..).trans hu.unit
    · rw [he]; exact hx.trans_lt hz
    · rw [project, he]
      exact (congrArg (polar _ _) ha).trans (polar_repr y)
  · have ho := future_tick hr hz hu
    unfold reference
    dsimp only
    rw [delay_diff h hs ho, hp, ap_w hs ho, x_zoom hz (scaled_lt hr hz), ← hx,
      Real.log_mul hr'.ne' ht.ne', mul_mul_mul_comm r,
      mul_inv_cancel₀ hr'.ne', one_mul]
    rfl

private lemma reference_over (hz : Strip A z) (hu : Over (F.toAP A 1 a z) u) :
    Over (P.toAP A 1 a z) (reference a u) := by
  have hs : Strip A (zoom 1 z) := by rwa [zoom_one]
  obtain ⟨ho, he⟩ := base_law h le_rfl (zone_depth hz.1).2 hs hu
  rw [tick_one, tick_one] at he
  rw [he]; exact ho

private lemma aperture_eq (hz : Strip A z) (hu : Over (F.toAP A 1 a z) u) :
    (reference a u).x = χ A z := by
  rw [(reference_over h hz hu).second, P_time, x_toAP _ _ _ _ (zone_depth hz.1).2]
  rfl

lemma bridge_low (hw : W.Ok A) (hz : Strip A z) (hc : χ A z < 1.01) :
    bridgeMap A a W z = P.toAP A 1 a z := by
  obtain ⟨_, _, he⟩ := strip_lift (a := a) h hz
  have hu := he.self_of_nhds
  rw [bridgeMap_eq h hw hz hu, bridge,
    interpolate, aperture_eq h hz hu, Real.smoothTransition.zero_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr hc.le)),
    zero_smul, add_zero]
  exact (reference_over h hz hu).proj

lemma bridge_high (hw : W.Ok A) (hz : Strip A z) (hu : Over (F.toAP A 1 a z) u)
    (hc : 1.02 < χ A z) :
    bridgeMap A a W z = project (W.seam u) := by
  rw [bridgeMap_eq h hw hz hu, bridge, interpolate, aperture_eq h hz hu,
    Real.smoothTransition.one_of_one_le (by linarith only [hc]),
    one_smul, add_sub_cancel]

/-! ## Safety margin -/

/-- Coarse closeness in the seam, for a strict safety margin
even at a limit of solutions. -/
def Steady (A : ℝ) (a : V 3) (W : Wings) :=
  ∀ u : Pt, Wing.future.band A u → u.Regular → dist (bridge a W u) (reference a u) ≤ 0.01

omit h [PhysicalAPI] in
lemma Over.regular (ho : Over z u) : u.Regular :=
  Ioo_subset_Icc_self (norm_qsq_one ho.unit)

lemma strip_margin (hz : Strip A z) (hu : Over (F.toAP A 1 a z) u)
    {b : Pt} (hd : dist b (reference a u) ≤ 0.01) :
    b.q ≠ 0 ∧ Inside .past A (project b) := by
  rw [Prod.dist_eq, Prod.dist_eq, max_le_iff, max_le_iff] at hd
  have ht : A < Real.exp b.t := by
    have hm : 3 * A < Real.exp (reference a u).t := by
      rw [(reference_over h hz hu).time, P_time]
      exact h.lt_strip_p hz.1 hz.2.1
    let d := b.t - (reference a u).t
    have hlo : -0.01 ≤ d := (abs_le.mp hd.1.1).1
    have h₁ : 1 / 3 < Real.exp d := lt_of_lt_of_le (by linarith only [hlo]) (Real.add_one_le_exp d)
    have h₂ := mul_lt_mul'' h₁ hm (by norm_num) (mul_nonneg (by norm_num) h.pos.le)
    rw [← Real.exp_add, show d + _ = b.t from sub_add_cancel ..] at h₂
    linarith only [h₂]
  have hx : b.x ∈ Ioo (0 : ℝ) (7 / 5) := by
    have hs : |b.x - (reference a u).x| ≤ 0.01 := hd.1.2
    rw [aperture_eq h hz hu, abs_le] at hs
    constructor <;> linarith only [hz.2.1, hz.2.2, hs.1, hs.2]
  have hn : b.q ≠ 0 := by
    intro he'
    have hs : dist b.q (reference a u).q ≤ 0.01 := hd.2
    rw [he', dist_zero_left] at hs
    exact (by norm_num : ¬ (1 / 2 : ℝ) ≤ 0.01) ((reference_over h hz hu).regular.1.trans hs)
  have hw : b.ap.w ∈ Ioo 0 2 := by
    refine ⟨mul_pos hx.1 (Real.exp_pos _), ?_⟩
    change b.x * Real.exp (-b.t) < 2
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]
    linarith only [hx.2, ht, h.large]
  have he : x (project b) = b.ap.w := x_event hn hw.2
  have he' : project b 0 * b.ap.w = b.x := congrArg Pt.x (fromAP_ap _)
  exact ⟨hn, ⟨by rwa [he], ht, by rw [he, he']; exact hx.2⟩⟩

lemma bridge_safe (hw : W.Ok A) (hs : Steady A a W) (hz : Strip A z) :
    ContDiffAt ℝ ∞ (bridgeMap A a W) z ∧ Inside .past A (bridgeMap A a W z) := by
  obtain ⟨l, cl, ho⟩ := strip_lift (a := a) h hz
  have hu := ho.self_of_nhds
  have hb := strip_band h hz hu
  obtain ⟨hn, hi⟩ := strip_margin h hz hu (hs _ hb hu.regular)
  have hr := cd_reference_strip h hz hu
  have cb : ContDiffAt ℝ ∞ (bridge a W) (l z) :=
    cd_interpolate.contDiffAt.comp _ (hr.prodMk ((hw.seam _ hb).smooth.sub hr))
  refine ⟨(((cd_project hn).comp _ cb).comp z cl).congr_of_eventuallyEq ?_, ?_⟩
  · filter_upwards [hz.eventually, ho] with _ hz hu using bridgeMap_eq h hw hz hu
  · rw [bridgeMap_eq h hw hz hu]
    exact hi

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Handoff
