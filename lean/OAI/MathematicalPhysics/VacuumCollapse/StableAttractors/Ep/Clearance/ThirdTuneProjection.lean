module
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Clearance.ThirdTuneStrip
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTunePrint
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneRequest
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstCLM
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.ZoomAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBd
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology

/-!
# Changing frames along the test probe

The emitter `Zoom.emit` sends a comoving phase to Eulerian coordinates. At
bounded depth-factor `d`, view it in *scaled momenta* (`Ray.dil d`) for
uniform Lipschitz control. We compare actual and reference maps in this
scaling and also compare the readers `Zoom.read` at unit dilation.

We also turn the comoving flow estimates into bounds on fixed-time
Jacobians in the centered aligned coordinates used in `Print`.

End of file: the detector version. From a comoving phase `z`, we use:

* `pack d a` to go to print phase (momentum multiplier `a`).
* `active.emit` to go to Eulerian phase (no such multiplier).

We center at time `launch`; `Displays launch` says we get the same
print metric with this centering. And the `fromPrint` map to
Eulerian coordinates gives the same point as via the emitter
(up to period shift). Similarly for the covector — accounting
for `a`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Clearance

set_option autoImplicit false

noncomputable section

open scoped Accelerate
open Gauge Set Filter Topology Ray Cyl Wedge

local infix:50 " ≲ " => ordinary.Dom

section
open scoped Dominance VDom

/-! ## Comparing lifts of coordinate changes

`coupled_cot`: Matching changes of coordinates also match on phase
space (cotangent lifts on slices). Assume also matching retracts;
this way we need no separate determinant estimate.

`active` and `model`: frames for the two films. The `Booth` fields
connect to `refFilm` (the model in moving coordinates).
We match the two frames, for comparison at the tolerance
`sep` or coarser. We can also self-match the model at
any tolerance (Lipschitz).
-/

lemma recover {φ : X 4 → X 4} {z : Phase 3} {t : ℝ} (h : ChartAt 2 φ (event t z)) :
    (jac φ (event t z)).slice.tp.mv (cot φ t z).2 = z.2 := by
  change Mat.mv _ ((jac _ _).inv.tp.mv _) = _
  have hx : DifferentiableAt ℝ φ (X.cons t z.1) := h.reg.differentiableAt (by norm_num)
  rw [jac_slice hx, Mat.tp_inv]
  apply Mat.mv_inv_mv
  rw [Mat.det_tp, h.slice_det]
  exact h.det

variable {r : ℋ ℝ} {φ ψ f g : ℋ AtlasMap} {z Z : ℋ (Phase 3)}

lemma slice_pair {A B : ℋ (Mat 4)} (h : ordinary.Mates r A B) :
    ordinary.Mates r A.slice B.slice :=
  Mates.tuple fun _ => Mates.tuple fun _ => (h.coord _).coord _

lemma cot_fst (φ : AtlasMap) (t : ℝ) (z : Phase 3) :
    X.tail (φ (event t z) - event t z) + z.1 = (cot φ t z).1 := by
  simp only [X.tail_sub, event, X.tail_cons, sub_add_cancel]
  rfl

def Retract (φ f : AtlasMap) :=
  (∀ x, ChartAt 2 f x) ∧ ∀ t, Function.LeftInverse (cot f t) (cot φ t)

lemma Retract.snd {φ f : AtlasMap} (h : Retract φ f) (t : ℝ) (z : Phase 3) :
    (jac f (event t (cot φ t z))).slice.tp.mv z.2 = (cot φ t z).2 := by
  simpa only [h.2 t z] using recover (h.1 (event t (cot φ t z)))

lemma coupled_cot (p : Coupled ordinary r φ ψ) (q : Coupled ordinary r f g)
    (a : Ev (Retract φ f)) (b : Ev (Retract ψ g))
    (t : ℋ ℝ) (h : ordinary.Mates r z Z) :
    ordinary.Mates r (cot φ t z) (cot ψ t Z) := by
  have m := (p _ _ (Lens.event_gap h.diff t)).1.tail.add h.fst
  simp only [cot_fst] at m
  have e : event t (cot φ t z) - event t (cot ψ t Z) ≲ r :=
    Lens.event_gap (m.prod (Mates.std (0 : X 3))).diff t
  have n := (slice_pair (q _ _ e).2).tp.mv h.snd
  exact m.prod (n.congr (a.mono fun k => k.snd _ _) (b.mono fun k => k.snd _ _))

variable [Epoch] [Ladder]

abbrev active : ℋ Zoom := PhotoRay.zoom
abbrev model : ℋ Zoom := station.wideZoom

lemma Desk.active_charted (d : Desk) : Ev active.Charted := by
  have f : Ev (∀ x, CAt 3 chart x) :=
    Ev.forall_iff.mpr fun x => (d.forward.machine x Light.top).uc 3 (by simp)
  have g : Ev (∀ x, CAt 3 chartInv x) :=
    Ev.forall_iff.mpr fun x => (d.reverse.machine x Light.top).uc 3 (by simp)
  evt [f, g, d.host.raw.maps.left, d.host.raw.maps.right] with F G a b
  exact ⟨fun x _ => F x, fun x _ => G x, fun _ => rfl, a, b⟩

omit [Ladder] in
lemma Booth.model_charted (p : Booth) : Ev model.Charted := by
  evt [p.winds] with w
  rcases w.charted with ⟨a, b, c, d, e⟩
  exact ⟨a, b, c, d, e⟩

omit [Ladder] in
lemma Booth.moving (p : Booth) (u : ℋ ℝ) :
    Ev (model.moving u = refFilm u) := by
  evt [p.rates_eq] with e
  unfold Zoom.moving
  rw [show model.b = _ from e]
  rfl

omit [Ladder] in
lemma moving_active [Cur] (u : ℝ) :
    active.moving u = realFilm u := by
  unfold realFilm
  rw [aligned_pull]
  rfl

/-- Matching frames (for changing coordinates; no condition
on the metrics). -/
structure PairZoom (r : ℋ ℝ) (A B : ℋ Zoom) : Prop where
  first : Ev A.Charted
  second : Ev B.Charted
  speeds : Ev (A.b = rates ∧ B.b = rates)
  change : Coupled ordinary r A.chart B.chart
  back : Coupled ordinary r A.unchart B.unchart

lemma Booth.self_pair (p : Booth) : PairZoom r model model :=
  ⟨p.model_charted, p.model_charted, p.rates_eq.and p.rates_eq,
    p.forward.stationary, p.reverse.stationary⟩

lemma Booth.both (p : Booth) (h : sep ≲ r) : PairZoom r active model :=
  ⟨p.active_charted, p.model_charted, p.rates_eq.mono fun e => ⟨rfl, e⟩,
    p.forward.couple h, p.reverse.couple h⟩

/-! ## Phase dilations as operators -/

section
omit [Ladder]

namespace Desk

variable {P : Gauge} {d a M : ℋ ℝ}
variable (p : Desk) (dp : Ev (0 < d)) (dd : P.Dom d 1)
include p dp dd

lemma dilate {y : ℋ (X 3)} (hy : P.Dom y M) :
    P.Dom (Wedge.dil rates d y) M := by
  refine .pi fun i => ?_
  simp only [dil_apply]
  dominance only [dp, dd, (p.good.weights.wt_mem i).1, hy.coord i]

lemma magnify {y : ℋ (X 3)} (hy : P.Dom y M) :
    P.Dom (Wedge.dil rates d⁻¹ y) (d⁻¹ * M) := by
  refine .pi fun i => ?_
  simp only [dil_apply]
  dominance only [dp, dd, (p.good.weights.wt_mem i).2, hy.coord i]

variable (ad : P.Dom a d)
include ad

lemma pack_bound : P.Dom (pack d a) 1 := by
  refine .of_clm fun z hz => .prodMk (p.dilate dp dd hz.fst) ?_
  apply ((Dom.refl (a := a)).smul (p.magnify dp dd hz.snd)).trans
  dominance only [dp, ad]

lemma unpack_bound (ha : Ev (0 < a)) : P.Dom (pack d⁻¹ a⁻¹) a⁻¹ := by
  refine .of_clm fun z hz => .prodMk ?_ ?_
  · exact (p.magnify dp dd hz.fst).trans (by dominance only [dp, ad, ha])
  · change P.Dom (a⁻¹ • Wedge.dil rates d⁻¹⁻¹ z.2) _
    simp only [inv_inv]
    simpa using (Dom.refl (a := a⁻¹)).smul (p.dilate dp dd hz.snd)

end Desk
end

/-! ## Emission and reading -/

section
omit [Ladder]

omit [Epoch] in
lemma read_own (A : Zoom) (u : ℝ) (z : Phase 3) :
    A.read u u z = cot A.unchart u z - (focus, 0) := by
  rw [Zoom.read, lift_slice, uncomPhase]
  simp [dilPhase_one]

lemma emit_scaled (A : Zoom) (e : A.b = rates) (u t : ℝ) (z : Phase 3) :
    Ray.dil (D u t) (A.emit u t z) =
      cot A.chart t ((focus, 0) + pack (D u t) (D u t) z) := by
  rw [Zoom.emit, lift_slice, ← cot_dil, comPhase, e]
  congr 1
  simp [pack_apply, Ray.dil, D]

namespace PairZoom

variable {A B : ℋ Zoom} (p : PairZoom r A B)
include p

lemma read (u : ℋ ℝ) (h : ordinary.Mates r z Z) :
    ordinary.Mates r (A.read u u z) (B.read u u Z) := by
  simp only [read_own]
  exact (coupled_cot p.back p.change
    (p.first.mono fun c => ⟨c.chart, c.chart_unchart⟩)
    (p.second.mono fun c => ⟨c.chart, c.chart_unchart⟩) u h).sub (.std _)

lemma emit (d : Desk) {u t : ℋ ℝ} (near : D u t ≲ 1) (h : ordinary.Mates r z Z) :
    ordinary.Mates r (Ray.dil (D u t) (A.emit u t z)) (Ray.dil (D u t) (B.emit u t Z)) := by
  have fast : pack (D u t) (D u t) ≲ 1 := d.pack_bound (D_pos _ _) near Dom.refl
  have q := coupled_cot p.change p.back
    (p.first.mono fun c => ⟨c.unchart, c.unchart_chart⟩)
    (p.second.mono fun c => ⟨c.unchart, c.unchart_chart⟩)
    t ((Mates.std (focus, (0 : X 3))).add ((Mates.refl fast).apply h))
  exact q.congr (p.speeds.mono fun e => (emit_scaled _ e.1 _ _ _).symm)
    (p.speeds.mono fun e => (emit_scaled _ e.2 _ _ _).symm)

lemma emit_own (d : Desk) (u : ℋ ℝ) (h : ordinary.Mates r z Z) :
    ordinary.Mates r (A.emit u u z) (B.emit u u Z) := by
  have n : D u u ≲ 1 := by simp only [D, depth_self]; exact Dom.refl
  simpa only [D, depth_self, Ray.dil, one_smul, Prod.mk.eta] using p.emit d n h

end PairZoom
end

/-! ## In particular: comparison modulo power-small errors -/

section
omit [Ladder]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x y : ℋ E}

lemma allowance (h : Same x y) :
    ∃ a : ℋ ℝ, sep ≲ a ∧ (¬ K.Lo 0 a) ∧ x - y ≲ a :=
  ⟨|sep| + ‖x - y‖, by vdom, by vdom [h, sep_small], by vdom⟩

lemma budget (h : Same x y) (b : y ≲ 1) :
    ∃ a : ℋ ℝ, sep ≲ a ∧ (¬ K.Lo 0 a) ∧ ordinary.Mates a x y := by
  obtain ⟨a, u, s, v⟩ := allowance h
  exact ⟨a, u, s, .of_right b v (by dominance only [s])⟩
end

lemma Booth.read_same (p : Booth) (u : ℋ ℝ) (h : Same z Z) (b : Z ≲ 1) :
    Same (active.read u u z) (model.read u u Z) := by
  obtain ⟨_, q, s, m⟩ := budget h b
  dominance only [s, ((p.both q).read u m).diff]

/-- How the bounded patch looks in Eulerian coordinates,
desingularizing momenta by `d`. -/
abbrev view (A : Zoom) (u t : ℝ) (z : Phase 3) :=
  Ray.dil (D u t) (A.emit u t z)

variable {u t : ℋ ℝ}

lemma Booth.view_same (p : Booth) (w : Windowed ordinary u t Z) (h : Same z Z) :
    Same (view active u t z) (view model u t Z) := by
  obtain ⟨_, q, s, m⟩ := budget h w.top
  dominance! only [s, ((p.both q).emit p.toDesk w.depth m).diff]

/-- On `model`: Eulerian momentum of size `1/d`.
For the lower bound, recover the comoving radial momentum:
apply a bounded matrix to the desingularized momentum and
take the first component. -/
lemma Booth.view_bounds (p : Booth) (w : Windowed ordinary u t Z) :
    view model u t Z ≲ 1 ∧ (1 : ℋ ℝ) ≲ ‖(view model u t Z).2‖ := by
  refine ⟨((p.self_pair (r := 1)).emit p.toDesk w.depth (.refl w.top)).left, ?_⟩
  let x : ℋ (Phase 3) := (focus, 0) + pack (D u t) (D u t) Z
  let M : ℋ (Mat 3) := (jac model.chart (event t x)).slice.tp
  let v : ℋ (X 3) := (view model u t Z).2
  have e : Ev ((M.mv v) 0 = Z.2 0) := by
    evt [p.model_charted, p.rates_eq] with c r
    unfold v view
    rw [emit_scaled _ r]
    change ((jac model.chart (event t x)).slice.tp.mv (cot model.chart t x).2) 0 = _
    rw [recover (c.chart _)]
    simp [x, pack_freq, (depth_pos rates u t).ne', D]
  have m : M ≲ 1 :=
    (slice_pair ((p.self_pair (r := 1)).change (event t x) (event t x) (by vdom)).2).tp.left
  change (1 : ℋ ℝ) ≲ ‖v‖
  vdom [m.mv (show v ≲ ‖v‖ by vdom), w.lo, e]

/-! ## Transporting Jacobians

`Displays.transport`: differentiate the intertwining via
`pack` (already have exact flow transfer by `develop`).

Given a `Transfer`, this bounds the flow Jacobian in print
variables. We also get the lower bound on determinant
of the spatial block, for flows starting at depth factor one.
This uses the model lower bound as input (see also
`model_spatial` for expressing this bound).
-/

section
omit [Epoch] [Ladder]

abbrev response (F : GField) (s t : ℝ) (x : Phase 3) :=
  fderiv ℝ (flow F 0 s t) x

lemma has_response {F : GField} {s t : ℝ} {x : Phase 3}
    (h : Flows F 0 s t x) : HasFDerivAt (flow F 0 s t) (response F s t x) x :=
  ((h.reg.differentiableAt (by simp)).comp (f := fun y => (s, t, y)) x
    (by fun_prop)).hasFDerivAt

def block (L : Phase 3 →L[ℝ] Phase 3) : Mat 3 :=
  Mat.ofCLM (((ContinuousLinearMap.fst ..).comp L).comp (ContinuousLinearMap.inl ..))

lemma block_mv (L : Phase 3 →L[ℝ] Phase 3) (v : X 3) :
    (block L).mv v = (L (v, 0)).1 :=
  Mat.mv_ofCLM _ _

lemma block_continuous : Continuous block := by
  unfold block
  simp_rw [← Mat.clmEquiv_symm_apply]
  fun_prop

/-- Lower bound for the determinant of the horizontal block, robust
under small perturbations. -/
lemma block_det_lo {R R' : ℋ (Phase 3 →L[ℝ] Phase 3)} (bd : R ≲ 1)
    {C : ℝ} (clear : Ev (∀ v : X 3, ‖v‖ ≤ C * ‖(R (v, 0)).1‖)) (d : Same R' R) :
    (1 : ℋ ℝ) ≲ (block R').det := by
  obtain ⟨L, hl⟩ := bd.exists_cv
  obtain ⟨b, hb, diff⟩ := Scale.not_lo_iff.mp d
  have cv := ((hl.perturb_bd diff hb).post block_continuous.continuousAt).post
    Mat.continuous_det.continuousAt
  refine cv.lower_dom (Mat.det_ne_of_ker fun x hx => ?_)
  have f := hl.post (f := fun R => C * ‖(R (x, 0)).1‖) (by fun_prop)
  have lower := ge_of_tendsto f (clear.mono fun h => h x)
  rw [← block_mv, hx, norm_zero, mul_zero] at lower
  exact norm_le_zero_iff.mp lower

def spatial (F : GField) (s t : ℝ) (x : Phase 3) :=
  jac (fun y => (flow F 0 s t (y, x.2)).1) x.1

lemma spatial_eq {F : GField} {s t : ℝ} {x : Phase 3} (h : Flows F 0 s t x) :
    spatial F s t x = block (response F s t x) := by
  have hx : HasFDerivAt (fun v => (v, x.2)) (ContinuousLinearMap.inl ℝ _ _) x.1 :=
    (hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)
  unfold spatial
  rw [jac_eq]
  exact congrArg Mat.ofCLM ((has_response h).comp _ hx).fst.fderiv

lemma model_spatial (A : Zoom) (h : A.Charted) {u t : ℝ} {x : Phase 3}
    (hx : Flows (A.moving u) 0 u t x) (v : X 3) :
    fderiv ℝ (fun y => (A.sample u u (A.emit u u (y, x.2)) t).1) x.1 v =
      (response (A.moving u) u t x (v, 0)).1 := by
  rw [← block_mv, ← spatial_eq hx, spatial, jac_mv]
  have e : (fun y => (A.sample u u (A.emit u u (y, x.2)) t).1)
      =ᶠ[𝓝 x.1] (fun y => (flow (A.moving u) 0 u t (y, x.2)).1) := by
    have c : ContinuousAt (fun y => (u, t, (y, x.2))) x.1 := by fun_prop
    filter_upwards [c.eventually hx.eventually] with y hy
    have hf : Flows A.g 0 u t (A.emit u u (y, x.2)) :=
      (h.flows_iff u).mp (by rw [h.read_emit]; exact hy)
    rw [(h.sample_flow hf u).2, h.read_emit]
  rw [e.fderiv_eq]
end

section
omit [Ladder]
variable [Cur] {b a s t u : ℝ} {w : Phase 3}

abbrev Displays (b : ℝ) :=
  ∀ x, aligned0 (x + X.cons b focus) = print0 false x

variable (h : Displays b) (ha : 0 < a)
include h ha

section
variable (hf : Flows (realFilm u) 0 s t w)
include hf

lemma Displays.flow :
    Flows (print0 false) 0 (s - b) (t - b) (pack (D u s) a w) ∧
    flow (print0 false) 0 (s - b) (t - b) (pack (D u s) a w) =
      pack (D u t) a (flow (realFilm u) 0 s t w) := by
  have f := develop (u := u) (s := s - b) (t := t - b) (z := w) h ha
  rw [sub_add_cancel, sub_add_cancel] at f
  exact f hf

lemma Displays.transport :
    (response (print0 false) (s - b) (t - b) (pack (D u s) a w)).comp (pack (D u s) a) =
      (pack (D u t) a).comp (response (realFilm u) s t w) := by
  refine ((has_response (h.flow ha hf).1).comp _ (pack _ _).hasFDerivAt).unique ?_
  refine ((pack _ _).hasFDerivAt.comp _ (has_response hf)).congr_of_eventuallyEq ?_
  have c : ContinuousAt (fun z' => (s, t, z')) w := by fun_prop
  filter_upwards [c.eventually hf.eventually] with z hz
  exact (h.flow ha hz).2

lemma Displays.response_eq :
    response (print0 false) (s - b) (t - b) (pack (D u s) a w) =
      ((pack (D u t) a).comp (response (realFilm u) s t w)).comp
        (pack (D u s)⁻¹ a⁻¹) := by
  rw [← h.transport ha hf]
  apply ContinuousLinearMap.ext
  intro v
  simp only [ContinuousLinearMap.comp_apply]
  congr 1
  exact (pack_pair (depth_pos _ _ _) ha _).symm

end

lemma Displays.det (hf : Flows (realFilm u) 0 u t w) :
    (spatial (print0 false) (u - b) (t - b) (pack (D u u) a w)).det =
      (∏ i, D u t ^ wt rates i) * (block (response (realFilm u) u t w)).det := by
  rw [spatial_eq (h.flow ha hf).1, h.response_eq ha hf]
  unfold Mat.det
  rw [← Matrix.det_mul_column]
  apply congrArg
  ext i j
  unfold block Mat.ofCLM
  -- entry i,j
  let v := axis (X 3) j
  change D u t ^ wt rates i *
    (response (realFilm u) u t w (pack (D u u)⁻¹ a⁻¹ (v, 0))).1 i =
    D u t ^ wt rates i * (response (realFilm u) u t w (v, 0)).1 i
  simp [pack_apply, D, dilPhase_one, Ray.dil]
end

namespace Transfer
variable {s b a : ℋ ℝ} (p : Booth)
include p

lemma full_bound (h : Transfer u s t Z z)
    (display : Ev (Displays b)) (ha : Ev (0 < a)) (mag : K.Mag (-j) a)
    (ds : K.Lo (-j) (D u s)) (dt : K.Lo (-j) (D u t)) :
    K.Bd (4 * j) (response (print0 false) (s - b) (t - b) (pack (D u s) a z)) := by
  have tonic : response (realFilm u) s t z ≲ 1 := by
    vdom! [h.strip.deriv_bd p, h.jac]
  have us := (h.strip.phase s (.all fun {_} => left_mem_uIcc)).depth
  have ut := (h.strip.phase t (.all fun {_} => right_mem_uIcc)).depth
  have c : K.g.Dom (pack (D u t) a) 1 :=
    p.pack_bound (D_pos _ _) ut.of_ordinary (by dominance only [dt, mag])
  have k : K.g.Dom (pack (D u s)⁻¹ a⁻¹) a⁻¹ :=
    p.unpack_bound (D_pos _ _) us.of_ordinary (by dominance only [ds, mag]) ha
  have h' := ((c.clm_comp tonic.of_ordinary).clm_comp k).congr
    (((display.and ha).and h.path).mono fun q => (q.1.1.response_eq q.1.2 q.2).symm)
  dominance only [h', mag]

lemma horizontal (h : Transfer u u t Z z)
    (display : Ev (Displays b)) (ha : Ev (0 < a))
    (dt : K.Lo (-j) (D u t)) {C : ℝ}
    (clear : Ev (∀ v : X 3, ‖v‖ ≤ C * ‖(response (refFilm u) u t Z (v, 0)).1‖)) :
    K.Lo (-4 * j) (spatial (print0 false) (u - b) (t - b) (pack (D u u) a z)).det := by
  have bd : (1 : ℋ ℝ) ≲ (block (response (realFilm u) u t z)).det :=
    block_det_lo (h.strip.deriv_bd p) clear h.jac
  have row (i) : K.Lo (-j) (D u t ^ wt rates i) := by
    obtain ⟨wp, wu⟩ := p.good.weights.wt_mem i
    dominance only [wp, wu, dt, D_pos u t]
  have e : Ev ((spatial (print0 false) (u - b) (t - b) (pack (D u u) a z)).det =
      (∏ i, D u t ^ wt rates i) * (block (response (realFilm u) u t z)).det) :=
    ((display.and ha).and h.path).mono fun q => q.1.1.det q.1.2 q.2
  simp only [Fin.prod_univ_three] at e
  dominance only [bd, row 0, row 1, row 2, e]

end Transfer

end

variable [Epoch] [Ladder]

/-! ## Exact emitter identities for the early print epoch -/

namespace Probe
open Target PhotoRay

section
omit [Ladder]
variable [Cur]

structure Charts : Prop extends PrintExact where
  active_ok : active.Charted

variable (g : Charts)
include g

namespace Charts

omit g in
lemma gate : gateTime - launch = probeEnd := by
  unfold probeEnd launch
  ring

omit g in
lemma center : vertexAt false (-probeLag) = X.cons launch focus := by
  simp [vertexAt, launch, mark, sub_eq_add_neg]

lemma displays : Displays launch := by
  intro x
  rw [← g.pull false (-probeLag), aligned_pull, pullMetric, pullMetric]
  unfold fromPrint
  rw [center, jac_eq, jac_eq, fderiv_comp_add_right]

lemma screen_image (x : X 4) (i : ℤ) :
    fromPrint false i x = chart (x + X.cons launch focus) + step (i + probeLag) := by
  have h := g.from_shift false (-probeLag) (i + probeLag) x
  rw [show -probeLag + (i + probeLag) = i by abel] at h
  rw [h, fromPrint, center]
  rfl

omit g in
lemma placed (t : ℝ) (z : Phase 3) (a : ℝ) :
    event (t - launch) (pack (D gateTime t) a z) + X.cons launch focus =
      event t (comPhase focus rates gateTime t z) := by
  rw [event, ← X.cons_add, sub_add_cancel, add_comm _ focus]
  rfl

variable {t a : ℝ} {z : Phase 3}

lemma pixel (i : ℤ) :
    fromPrint false i (event (t - launch) (pack (D gateTime t) a z)) =
      event t (active.emit gateTime t z) + step (i + probeLag) := by
  rw [g.screen_image, placed, Zoom.emit, lift_slice, (g.active_ok.chart _).event_cot]
  rfl

lemma covector (ha : 0 < a)
    (ht : Temporal (g0I (event t (active.emit gateTime t z)))) :
    printEu false (event (t - launch) (pack (D gateTime t) a z))
        (pack (D gateTime t) a z).2 =
      a • Ray.momentum g0I 0 t (active.emit gateTime t z) := by
  let w := comPhase focus rates gateTime t z
  let x := event t w
  have e : active.emit gateTime t z = cot chart t w := by rw [Zoom.emit, lift_slice]; rfl
  have c : ChartAt 2 chart x := g.active_ok.chart _
  rw [e, c.event_cot] at ht
  have pull := c.momentum_pull ht 0
  unfold printEu
  rw [← g.jac_from false (-probeLag)]
  unfold fromPrint
  rw [center, jac_eq, fderiv_comp_add_right, ← jac_eq]
  rw [← g.displays, placed]
  rw [aligned_pull, e]
  rw [show (pack (D gateTime t) a z).2 = a • w.2 by simp [w, pack_apply, Ray.dil, comPhase, D]]
  change (jac chart x).inv.tp.mv (cov (pullMetric chart g0I x) 0 (a • w.2)) = _
  have d := cov_dil (g := (pullMetric chart g0I) x) (μ := 0) ha.le w.2
  rw [mul_zero] at d
  rw [d, Mat.mv_smul]
  change cov _ 0 _ = _ at pull
  rw [pull, Mat.tp_inv, Mat.inv_mv_mv]
  rw [Mat.det_tp]
  exact c.det

end Charts
omit g

variable (P : Fifth.Probe)

/-- Corresponding Eulerian phase along the detector probe. -/
abbrev emitted (t : ℝ) := active.emit gateTime t (ride P t)

/-- Total momentum rescaling in the packed probe. -/
abbrev pitchFull := K.val ^ q * pitch P

lemma ride_eq (t : ℝ) :
    ride P t = flow (realFilm gateTime) 0 gateTime t (endState P) := by
  rw [← moving_active]
  rfl

lemma ride_gate : ride P gateTime = endState P := by rw [ride_eq, flow_self]

lemma ray_eq (t : ℝ) :
    probeRay P (t - launch) = pack (D gateTime t) (pitchFull P) (ride P t) := by
  unfold probeRay atTime
  dsimp only
  rw [sub_add_cancel]
  rfl

lemma dim_eq (t : ℝ) :
    probeDim P (t - launch) = pack (D gateTime t) (pitch P) (ride P t) := by
  rw [probeDim, ray_eq]
  simp only [pack_apply, pitchFull]
  rw [← dil_mul, Real.rpow_neg K.pos.le, inv_mul_cancel_left₀]
  exact (Real.rpow_pos_of_pos K.pos q).ne'

namespace Charts
include g

lemma detector_emit : emitted P gateTime = detector P := by
  rw [emitted, ride_gate]
  exact g.active_ok.emit_read ..

lemma from_ray (t : ℝ) (i : ℤ) :
    fromPrint false i (event (t - launch) (probeRay P (t - launch))) =
      event t (emitted P t) + step (i + probeLag) := by
  rw [ray_eq]
  exact g.pixel _

section
variable {P} {t : ℝ}
variable (h : Flows (realFilm gateTime) 0 gateTime t (endState P))
include h

lemma em_flow :
    Flows g0I 0 gateTime t (detector P) ∧
      emitted P t = flow g0I 0 gateTime t (detector P) := by
  have hf : Flows active.g 0 gateTime t (detector P) :=
    (g.active_ok.flows_iff gateTime).mp (by rw [moving_active]; exact h)
  refine ⟨hf, ?_⟩
  change active.emit gateTime t
    (flow (active.moving gateTime) 0 gateTime t (active.read gateTime gateTime (detector P))) = _
  rw [← (g.active_ok.sample_flow hf gateTime).2, Zoom.sample, g.active_ok.emit_read]
  rfl

lemma em_good : Ray.Good g0I 0 t (emitted P t) := (g.em_flow h).2.symm ▸ (g.em_flow h).1.good

lemma em_covar (ha : 0 < pitchFull P) :
    printEu false (event (t - launch) (probeRay P (t - launch))) (probeRay P (t - launch)).2 =
      pitchFull P • Ray.momentum g0I 0 t (emitted P t) := by
  rw [ray_eq]
  exact g.covector ha (g.em_good h).metric.temporal

lemma em_deriv : HasDerivAt (emitted P) (rhs g0I 0 t (emitted P t)) t := by
  rw [(g.em_flow h).2]
  apply (g.em_flow h).1.hasDerivAt.congr_of_eventuallyEq
  have c : ContinuousAt (fun y => (gateTime, y, endState P)) t := by fun_prop
  filter_upwards [c.eventually h.eventually] with y hy
  exact (g.em_flow hy).2

lemma from_deriv (i : ℤ) :
    HasDerivAt (fun s => fromPrint false i (event s (probeRay P s)))
      (event 1 (rhs g0I 0 t (emitted P t))) (t - launch) := by
  let F (y : ℝ) := event y (emitted P y) + step (i + probeLag)
  have e (s) : fromPrint false i (event s (probeRay P s)) = F (s + launch) := by
    simpa only [add_sub_cancel_right] using g.from_ray P (s + launch) i
  rw [funext e]
  apply HasDerivAt.comp_add_const
  rw [sub_add_cancel]
  exact ((X.consEquiv 3).toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt _
    ((hasDerivAt_id t).prodMk (g.em_deriv h).fst)).add_const _

end

/-- Packed probe paths are solutions. -/
lemma solution (I : Set ℝ)
    (h : ∀ s ∈ I, Flows (realFilm gateTime) 0 gateTime (s + launch) (endState P))
    {a : ℝ} (ha : 0 < a) {f : ℝ → Phase 3}
    (e : ∀ t, f (t - launch) = pack (D gateTime t) a (ride P t)) :
    Sol (print0 false) 0 f I := by
  let x := pack (D gateTime gateTime) a (endState P)
  have y (s) (hs : s ∈ I) : Flows (print0 false) 0 probeEnd s x ∧
      flow (print0 false) 0 probeEnd s x = f s := by
    simpa only [← ride_eq, ← e, gate, add_sub_cancel_right]
      using g.displays.flow ha (h s hs)
  exact (sol_flow.mono (fun s hs => (y s hs).1)).congr (fun s hs => (y s hs).2)

end Charts
end
end Probe

lemma Desk.charts (d : Desk) : Ev Probe.Charts :=
  (d.identities.and d.active_charted).mono fun h => ⟨h.1, h.2⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Clearance
