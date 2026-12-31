module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTunePrint
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdLensInstalled
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneShort
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondStationOrbit

-- begin internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Clearance.ThirdTuneSideBySide
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sill.ThirdTuneNormalAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneGatePatch
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdTuneFrontLimit
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdLensDuctAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdKitSeatFrame
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Duct.ThirdLensDuctUse
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdLensTrack

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPull
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBd
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoRayTransport
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeLevels

-- end internal

/-!
# Landing estimates

Actual beam contacts at the print vertex (Kit.4, EFill.3, Send.4).
Includes comparison to the anticipated matrix of label gradients.

Choose as anchor the outgoing front ray from the actual sill center,
using the actual gradient of the chirped label. Compute the arrival
Jacobian by varying the launch point infinitesimally and using local
propagation of the duct labels. Compare to the nominal one using
comparison of front Hessian at launch and of flow derivative along
the flight. Finally spread the comparison to a whole print aperture.

Output: `Landing`, `Landings`, theorem `landings` (end of file).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

open scoped Tactic.Generic

set_option autoImplicit false

section

noncomputable section

open Filter Topology
variable [Epoch]

@[expose] public section

/-- Printing leg of type `p` in period `i`. The (Eulerian) print
vertex is `fromPrint late i 0`. The ray tube (`duct`) covers a
whole aperture around it and is centered on it to good accuracy.
The conclusions with `¬ K.Lo 0` are errors small as a power.
`centered` is `derivative` recast in centered aligned coordinates. -/
structure Landing (p : ℋ Port) (late : ℋ Bool) (i : ℋ ℤ) : Prop where
  visits :
    Duct.Here (duct p i) (X.cons (printTime late + mark i) 0)
  center :
    K.Bd (-0.9)
      ((duct p i).emb (X.cons (printTime late + mark i) 0) - fromPrint late i 0)
  labels :
    K.Bd (-0.9) ((duct p i).labels (fromPrint late i 0))
  aperture {x : ℋ (X 4)} :
    H.Bd (-0.8) (x - fromPrint late i 0) →
    Duct.Inside (duct p i) x ∧ Ev ((duct p i).time =ᶠ[𝓝 x] fun y => y 0)
  derivative {x : ℋ (X 4)} :
    H.Bd (-0.8) (x - fromPrint late i 0) →
    ¬ K.Lo 0 (jac (duct p i).labels x - seatJac p late)
  cov {x : ℋ (X 4)} :
    H.Bd (-0.8) (x - fromPrint late i 0) →
    ¬ K.Lo 0 ((duct p i).cov x - seatJac p late 2)
  centered {x : ℋ (X 4)} :
    H.Bd (-0.8) x →
    ¬ K.Lo 0
      (jac (fun x => (duct p i).labels (fromPrint late i x)) x -
        (seatJac p late).mm (jac station.orbit.phi (vertex late)))

class Landings : Prop where
  good {p : ℋ Port} {late : ℋ Bool} (i : ℋ ℤ) :
    Ev (board.Prints p late) → Landing p late i
  metric (late : ℋ Bool) (i : ℋ ℤ) (x : ℋ (X 4)) :
    H.Bd (-0.8) (x - fromPrint late i 0) →
    ¬ K.Lo 0 (ER.tensor g0 x - stationI (station.orbit.phi (vertex late)))
  centered_metric (late : ℋ Bool) (x : ℋ (X 4)) :
    H.Bd (-0.8) x →
    ¬ K.Lo 0 (print0 late x - pullMetric station.orbit.phi stationI (vertex late))

end

end
end

-- begin internal

section
namespace Clearance

noncomputable section

open Filter Topology Ray Tune Lens Gauge
open scoped Accelerate

/-! ## Exact propagation of the Jacobian -/

namespace Delivery

def graph (l : X 3 → X 3) (x : X 3) : Pose := (x, jac l x 2)

def shear (v : X 3) : Mat 3 4 :=
  fun i => X.cons (-v i) (Mat.one 3 i)

theorem split (v : X 3) (y : X 4) :
    y 0 • X.cons 1 v + X.cons 0 ((shear v).mv y) = y := by
  have project : (shear v).mv y = -(y 0 • v) + X.tail y := by
    calc
      _ = -(y 0 • v) + (Mat.one 3).mv (X.tail y) := by
        funext j
        change shear v j ⬝ᵥ y = -(y 0 * v j) + Mat.one 3 j ⬝ᵥ X.tail y
        rw [X.dot_tail]
        simp [shear, mul_comm]
      _ = _ := by rw [Mat.one_mv]
  rw [project]
  funext j
  refine Fin.cases ?_ (fun k => ?_) j <;> simp [X.tail]

theorem finish (A : Mat 3 4) (J F : Mat 3) (v : X 3) (det : F.det ≠ 0)
    (ray : A.mv (X.cons 1 v) = 0)
    (slice : ∀ a, A.mv (X.cons 0 (F.mv a)) = J.mv a) :
    A = J.mm (F.inv.mm (shear v)) := by
  refine Mat.ext_mv fun y => ?_
  rw [Mat.mm_mv, Mat.mm_mv, ← slice, Mat.mv_inv_mv det]
  conv_lhs => rw [← split v y]
  rw [Mat.mv_add, Mat.mv_smul, ray, smul_zero, zero_add]

def slope (g : StableAttractors.Lens.Field) (s t : ℝ) (w : Pose) : X 3 :=
  (rhs g 0 t (flow g 0 s t w)).1

def hess (l : X 3 → X 3) (x : X 3) : Mat 3 :=
  jac (fun u => jac l u 2) x

/-- Transport `jac l` on the launch slice to `jac b` in spacetime,
given label preservation along rays. Pull variations at arrival
back to launch using `shear` (project out ray tangent) then
`frontD` inverse (invert the spatial endpoint map).
Proof in the same decomposition: both sides kill the ray tangent
(by `time`); both sides agree on spatial variations (by `patch`). -/
theorem transport {g : StableAttractors.Lens.Field} {s t : ℝ} {l : X 3 → X 3} {v : X 3}
    {b : X 4 → X 3} (dl : CAt 2 l v)
    (ray : Flows g 0 s t (graph l v))
    (db : DifferentiableAt ℝ b (Shot.pt g s (t, graph l v)))
    (time : (fun u => b (Shot.pt g s (u, graph l v))) =ᶠ[𝓝 t] fun _ => l v)
    (patch : (fun y => b (Shot.pt g s (t, graph l y))) =ᶠ[𝓝 v] l)
    (det : (frontD g s (graph l v) t (hess l v)).det ≠ 0) :
    jac b (Shot.pt g s (t, graph l v)) = (jac l v).mm (
      (frontD g s (graph l v) t (hess l v)).inv.mm (shear (slope g s t (graph l v)))) := by
  refine finish _ _ _ _ det ?_ ?_
  · rw [jac_mv]
    exact (db.hasFDerivAt.comp_hasDerivAt t ray.event_deriv).unique
      ((hasDerivAt_const _ _).congr_of_eventuallyEq time)
  have dj : DifferentiableAt ℝ (fun y => jac l y 2) v := by
    have := (jac_reg (k := 1) dl).differentiableAt (by simp)
    exact (differentiableAt_apply 2 (jac l v)).comp v this
  let dive := fun y => (flow g 0 s t (graph l y)).1
  have deriv :=
    (ray.differentiableAt.hasFDerivAt.comp v ((hasFDerivAt_id v).prodMk dj.hasFDerivAt)).fst
  change HasFDerivAt dive _ v at deriv
  have eq : jac dive v = frontD g s (graph l v) t (hess l v) := by
    unfold jac
    rw [deriv.fderiv]
    rfl
  have devent := (X.consEquiv 3).toContinuousLinearEquiv.hasFDerivAt.comp v
    ((hasFDerivAt_const t v).prodMk deriv)
  have label := (db.hasFDerivAt.comp v devent).congr_of_eventuallyEq patch.symm
  intro a
  rw [jac_mv, ← eq, jac_mv, jac_mv, label.fderiv, deriv.fderiv]
  rfl

end Delivery

/-! ## Duct geometry on the aperture -/

section
open scoped Dominance EvRW VDom
variable [Epoch]

structure Delivery (p : ℋ Port) (late : ℋ Bool) (i : ℋ ℤ) : Prop where
  chief : Captain
  sends : Ev (board.Prints p late)
  good : DuctGood p i
  track : DuctTrack p i
  ready : Sill.Ready (sillAt p.gate i) g0I (optic.label p) (optic.chirp p)

namespace Delivery
open scoped Est

variable {p : ℋ Port} {late : ℋ Bool} {i : ℋ ℤ}
variable (h : Delivery p late i)
include h

local notation "t₀" => (Kit.Cast.u (Kit.Cast.stem p i))
local notation "t₁" => (printT late i)
local notation "duct₀" => (duct p i)
local notation "sill₀" => (sillAt p.gate i)
local notation "send₀" => (sent p i)
local notation "grid₀" => (Sill.labels sill₀ (optic.label p) (optic.chirp p))
local notation "pose₀" => (Sill.pose sill₀ (optic.label p) (optic.chirp p))
local notation "point₀" => (X.tail (Sill.x sill₀))
local notation "landing₀" => (fromPrint late i 0)
local notation "center₀" => (Duct.emb duct₀ (X.cons t₁ 0))
local notation "radius₀" => (H.val ^ (-0.75 : ℝ))
local notation "dust" => (H.val ^ (-0.14 : ℝ))

theorem port : Ev (board.HasPort p) := h.sends.mono fun e => Or.inr e.1

theorem free : Ev (¬ board.IsWire p) :=
  h.sends.mono fun e w => PortDest.noConfusion (e.2.symm.trans w.2)

theorem birth : Ev ((duct₀).birth = t₀) := by
  evt [h.good.birth, h.chief.time (i := i) h.port] with a b
  exact a.trans b

theorem range :
    Ev (t₁ ∈ Set.Icc (duct₀).birth (duct₀).stop) := by
  obtain ⟨C, Cpos, arr⟩ := h.chief.arrival h.sends i
  evt [arr, h.birth, h.track.stop_free h.free, h.chief.wedge.deltaPos] with arr b s pos
  rw [b, s]
  exact ⟨sub_nonneg.mp ((inv_pos.mpr Cpos).le.trans arr.short.1),
    (le_add_of_nonneg_right (div_pos pos Cpos).le).trans (arr.buffer (levN 50))⟩

theorem travel : K.Lo 0 (t₁ - (duct₀).birth) := by
  obtain ⟨C, Cpos, arr⟩ := h.chief.arrival h.sends i
  have bound : Ev (C⁻¹ ≤ t₁ - (duct₀).birth) := by
    evt [arr, h.birth] with arr b
    rw [b]
    exact arr.short.1
  vdom [bound, inv_pos.mpr Cpos]

theorem radius : Ev ((duct₀).radius = radius₀) := by
  evt [h.good.radius, h.free] with r f
  rw [r, ductRadius, ite_eq_right f]

theorem visits : Duct.Here duct₀ (X.cons t₁ 0) :=
  h.good.clear.here h.range (by dominance)

/-- Local reflection identity on a print shelf, in duct coordinates. -/
theorem reflection {q : ℋ (X 3)} (hq : Duct.Here duct₀ (X.cons t₁ q)) :
    Ev (∀ᶠ z in 𝓝 (t₁, q),
      Shot.pt g0I t₀ (z.1, pose₀ z.2) = (duct₀).emb (X.cons z.1 z.2) ∧
      (duct₀).labels (Shot.pt g0I t₀ (z.1, pose₀ z.2)) = z.2) := by
  evt [h.good.clear.works hq, (h.good.clear.sound hq).emb 1 le_top,
    h.good.flat h.free hq h.travel, h.birth, h.good.launch] with w de flat b launch
  refine (X.continuous_cons.continuousAt.eventually
    (w.and (de.continuousAt.eventually flat))).mono ?_
  rintro z ⟨wr, tm⟩
  let r := X.cons z.1 z.2
  have key := wr.flow_event
  have tick : (duct₀).cyl r = z.1 := by
    change (duct₀).back ((duct₀).emb r) 0 = _ at tm
    rw [wr.back_eq] at tm
    exact tm.symm
  rw [tick, b, launch, X.tail_cons] at key
  change Shot.pt g0I t₀ (z.1, pose₀ z.2) = (duct₀).emb (X.cons z.1 z.2) at key
  rw [key, Duct.labels, wr.back_eq, X.tail_cons]
  exact ⟨rfl, rfl⟩

variable [Ladder]

theorem center : K.Bd (-0.9) (center₀ - landing₀) := by
  have path : Ev (Shot.pt g0I t₀ (t₁, pose₀ 0) = center₀) :=
    (h.reflection h.visits).mono fun e => e.self_of_nhds.1
  evrw [← path]
  apply h.chief.accuracy h.sends
  unfold sent
  dominance only [h.ready.pose_center]

variable {x : ℋ (X 4)}

theorem halo (hx : H.Bd (-0.8) (x - landing₀)) :
    Duct.Inside duct₀ x ∧ K.g.Dom ((duct₀).back x - X.cons t₁ 0) ‖x - center₀‖ :=
  h.good.clear.halo h.visits (by vdom [h.radius, hx, h.center])

theorem late_back (hx : H.Bd (-0.8) (x - landing₀)) :
    K.Lo 0 ((duct₀).back x 0 - (duct₀).birth) := by
  have e : Ev ((X.cons t₁ (0 : X 3)) 0 = t₁) := .all (by intro; rfl)
  vdom! [hx, h.center, (h.halo hx).2, e, h.travel]

theorem aperture (hx : H.Bd (-0.8) (x - landing₀)) :
    Duct.Inside duct₀ x ∧ Ev ((duct₀).time =ᶠ[𝓝 x] fun y => y 0) := by
  have inside := (h.halo hx).1
  refine ⟨inside, ?_⟩
  evrw [← inside.eq]
  exact h.good.flat h.free inside.here (h.late_back hx)

theorem labels : K.Bd (-0.9) ((duct₀).labels landing₀) := by
  have hh := (h.halo (x := landing₀) (by vdom)).2
  unfold Duct.labels
  vdom! [hh, h.center, dist_cons ((duct₀).back landing₀) t₁ 0]

theorem back_aperture (hx : H.Bd (-0.8) (x - landing₀)) :
    Ev (DifferentiableAt ℝ (duct₀).back x) ∧
    K.g.Dom (jac (duct₀).back x) 1 ∧
    Ev (DifferentiableAt ℝ (jac (duct₀).back) x) ∧
    K.g.Dom (fderiv ℝ (jac (duct₀).back) x) 1 := by
  have inside := (h.halo hx).1
  evrw [← inside.eq]
  have sd := h.good.clear.sound inside.here
  exact ⟨sd.back.diff le_top, sd.jac_back.val, sd.jac_back.uc.diff le_top, by
    dominance only [h.good.flat_second h.free inside.here (h.late_back hx)]⟩

theorem jac_back {y : ℋ (X 4)}
    (hx : H.Bd (-0.8) (x - landing₀)) (hy : H.Bd (-0.8) (y - landing₀)) :
    K.g.Mates dust (jac (duct₀).back x) (jac (duct₀).back y) := by
  refine ⟨(h.back_aperture hx).2.1, (h.back_aperture hy).2.1, dom_segment' ?_⟩
  intro u hu
  have d : K.g.Dom (x-y) (H.val ^ (-0.8 : ℝ)) := by vdom [hx, hy]
  have uh := (h.back_aperture (x := u) (by vdom [hy, seg_dom d hu])).2.2
  exact ⟨uh.1, (uh.2.eval d).trans (by dominance)⟩

theorem rows (hx : H.Bd (-0.8) (x - landing₀)) :
    Ev (DifferentiableAt ℝ (duct₀).labels x ∧
        jac (duct₀).labels x = fun j => jac (duct₀).back x j.succ) :=
  (h.back_aperture hx).1.mono fun d => Duct.jac_labels d

theorem jac_labels {y : ℋ (X 4)}
    (hx : H.Bd (-0.8) (x - landing₀)) (hy : H.Bd (-0.8) (y - landing₀)) :
    K.g.Mates dust (jac (duct₀).labels x) (jac (duct₀).labels y) := by
  evrw [Ev.and_iff.mp (h.rows hx) |>.2, Ev.and_iff.mp (h.rows hy) |>.2]
  exact .tuple fun j => (h.jac_back hx hy).coord j.succ

/-! ## The anchor -/

local notation "anchor" => (Shot.pt g0I t₀ (t₁, graph grid₀ point₀))
local notation "site₀" => (X.cons t₁ (grid₀ point₀))

omit [Ladder] in
theorem site_small : K.Bd (-0.9) (grid₀ point₀) := by dominance only [h.ready.label_center]

theorem site : Duct.Here duct₀ site₀ :=
  h.good.clear.here h.range (by vdom [h.radius, h.site_small])

omit [Ladder] in
theorem grid_reg : ordinary.Drift ⊤ grid₀ point₀ 1 1 :=
  h.ready.labels.drift (by simp)

omit [Ladder] in
theorem lift : Ev (∀ᶠ y in 𝓝 point₀, pose₀ (grid₀ y) = graph grid₀ y) := by
  evt [h.ready.labels.left_germ (y := point₀) (by simp)] with e
  filter_upwards [e] with y hy
  change (sill₀).position (optic.label p) (optic.chirp p) (grid₀ y) = y at hy
  unfold Sill.pose
  rw [hy]
  rfl

/-- Labels propagated by the rays from an open launch patch. -/
theorem propagation :
    Ev (∀ᶠ z in 𝓝 (t₁, point₀),
      Shot.pt g0I t₀ (z.1, graph grid₀ z.2) = (duct₀).emb (X.cons z.1 (grid₀ z.2)) ∧
      (duct₀).labels (Shot.pt g0I t₀ (z.1, graph grid₀ z.2)) = grid₀ z.2) := by
  evt [h.lift, h.reflection h.site, h.grid_reg.uc.diff le_top] with e f gd
  have tz : Tendsto (fun z => (z.1, grid₀ z.2)) (𝓝 (t₁, point₀)) _ :=
    continuousAt_fst.tendsto.prodMk_nhds (gd.continuousAt.tendsto.comp continuousAt_snd)
  filter_upwards [continuousAt_snd.eventually e, tz.eventually f] with z he hf
  rw [← he]
  exact hf

theorem anchor_near : H.Bd (-0.8) (anchor - landing₀) := by
  have id : Ev (anchor = (duct₀).emb site₀) := h.propagation.mono fun f => f.self_of_nhds.1
  have dd : K.Bd (-0.9) (site₀ - X.cons t₁ 0) := by
    have e : Ev (‖site₀ - X.cons t₁ 0‖ = ‖grid₀ point₀‖) := .all (by
      intro
      simp [← X.cons_sub, X.norm_cons])
    vdom [h.site_small, e]
  vdom [h.good.clear.lip h.visits h.site, dd, id, h.center]

/-! ## Data comparison -/

def screen (L : Label) (C : Mat 4) : Mat 3 :=
  fun j => X.tail ((L.proj.mm C) j)

local notation "screen₀" => (screen (optic.label p) (Kit.Seat.A (seat p.gate)))
local notation "launch" => (graph grid₀ point₀)

theorem initial :
    K.g.Mates dust (jac grid₀ point₀) screen₀ := by
  have hg := port_gate h.port
  have close := (h.chief.actual.ready_base h.port).toSolid.close_coframe
    (h.chief.pre.ready_base h.port).toSolid (h.chief.actual.close hg)
  have co : Ev ((sill₀).coframe = (sillOn tuned p.gate).coframe) := .all (Sill.coframe_shift ..)
  have cf : K.g.Mates dust (sill₀).coframe (seat p.gate).A :=
    .of_left (.of_ordinary h.ready.coframe)
      (by vdom [close, co, (h.chief.pre.seat_eq hg).mono And.right]) (by dominance)
  have scr : K.g.Mates dust (screen (optic.label p) (sill₀).coframe) screen₀ :=
    .tuple fun j => (((Mates.refl (.of_ordinary h.ready.proj)).mm cf).coord j).tail
  have eq : Ev
      (screen (optic.label p) (sill₀).coframe = jbase ((sill₀).frame (optic.label p))) := by
    evt [h.ready.normal, h.ready.ok] with n o
    let a : Kit.Seat := ⟨(sill₀).x, (sill₀).coframe⟩
    funext j
    exact congrArg X.tail (a.proj_eq n.frame o j)
  refine Mates.trans (.of_right scr.left ?_ (by dominance)) scr
  evrw [eq]
  dominance only [h.ready.jac_label]

omit [Ladder] in
theorem rate : RateOK p i t₁ (-0.14) := (h.chief.hit_last h.sends).1.tight

theorem w : K.g.Dom (launch - target p) dust := by
  have position : K.g.Dom (point₀ - (target p).1) dust :=
    (h.chief.offset h.rate).fst
  have cov : Ev (screen₀ 2 = (target p).2) :=
    .all (congrArg X.tail ((seat p.gate).proj_last (optic.label p)))
  have tangent : K.g.Dom (jac grid₀ point₀ 2 - (target p).2) dust := by
    evrw [← cov]
    exact (h.initial.coord 2).diff
  exact position.prodMk tangent

local notation "seed" => (frontSeed stationI t₀ (target p))
local notation "front" => (frontD stationI t₀ (target p) t₁ seed)
local notation "front₀" => (frontD g0I t₀ launch t₁ (hess grid₀ point₀))

theorem seed_mates : K.g.Mates dust (hess grid₀ point₀) seed := by
  have matchSeed := ((h.chief.corridor h.rate).lane.launch (h.chief.offset h.rate)).seed
  refine Mates.trans (.of_right matchSeed.left ?_ (by dominance)) matchSeed
  evrw [← h.chief.time (i := i) h.port]
  have d : ordinary.Dom (hess grid₀ point₀ - frontSeed g0I (sill₀).time send₀)
      (K.val ^ (-0.999 : ℝ)) := h.ready.hess_label
  dominance only [d]

theorem front_mates : K.g.Mates dust front₀ front := by
  unfold frontD
  est [(h.chief.corridor h.rate).deriv h.w, h.seed_mates]

theorem front_lo : K.Lo 0 (front₀).det := by
  have m := h.front_mates
  dominance only [m.left.det_sub m.right m.diff, h.chief.noncaustic h.rate.toLast]

theorem inverse_mates : K.g.Mates dust (front₀).inv (front).inv := by
  have inv {A : ℋ (Mat 3)} (bd : K.g.Dom A 1) (lo : K.Lo 0 A.det) : K.g.Dom A.inv 1 := by
    exact Scale.Bd.zero_iff.mp ((Scale.Bd.zero_iff.mpr bd).mat_inv₀ lo)
  have lo := h.chief.noncaustic h.rate.toLast
  exact h.front_mates.mat_inv (h.front_lo.ne_zero.and lo.ne_zero)
    (inv h.front_mates.left h.front_lo) (inv h.front_mates.right lo)

local notation "shift₀" => (shear (slope g0I t₀ t₁ launch))
local notation "shift₁" => (shear (slope stationI t₀ t₁ (target p)))

theorem realized :
    Ev (jac (duct₀).labels anchor = (jac grid₀ point₀).mm ((front₀).inv.mm shift₀)) := by
  evt [h.grid_reg.uc 2 le_top, (h.chief.safe h.rate h.w).flows, h.rows h.anchor_near,
    h.propagation, h.front_lo.ne_zero] with dl ray db germs det
  have eq := germs.mono fun _ a => a.2
  exact transport dl ray db.1
    ((tendsto_id.prodMk_nhds tendsto_const_nhds).eventually eq)
    ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually eq) det

omit [Ladder] in
theorem anticipated :
    Ev (seatJac p late = (screen₀).mm ((front).inv.mm shift₁)) := by
  evt [h.chief.backdrop.periodic] with per
  rw [start_time]
  exact (printJac_periodic (per i) gateTime (target p) (printTime late)
    ((seat p.gate).proj (optic.label p))).symm

theorem correctness (hx : H.Bd (-0.8) (x - landing₀)) :
    K.g.Mates dust (jac (duct₀).labels x) (seatJac p late) := by
  refine (h.jac_labels hx h.anchor_near).trans ?_
  evrw [h.realized, h.anticipated]
  refine h.initial.mm (h.inverse_mates.mm ?_)
  have m := ((h.chief.corridor h.rate).lane.finish h.w).slope.fst
  exact .tuple fun j => (m.coord j).neg.cons (.std _)

theorem derivative (hx : H.Bd (-0.8) (x - landing₀)) :
    ¬ K.Lo 0 (jac (duct₀).labels x - seatJac p late) := by
  dominance only [(h.correctness hx).diff]

theorem cov (hx : H.Bd (-0.8) (x - landing₀)) :
    ¬ K.Lo 0 ((duct₀).cov x - seatJac p late 2) := by
  have e : Ev ((duct₀).cov x = jac (duct₀).labels x 2) :=
    (h.rows hx).mono fun r => (congrFun r.2 2).symm
  vdom [e, h.derivative hx]

end Delivery

/-! ## Chart and metric comparisons -/

namespace Captain
variable {late : ℋ Bool} {i : ℋ ℤ} {x : ℋ (X 4)}
variable [Ladder] (c : Captain)
include c

local notation "landing" => (fromPrint late i)
local notation "dust" => (H.val ^ (-0.14 : ℝ))
local notation "aimpt" => (Ep.station.orbit.phi (vertex late))

omit [Ladder] in
theorem near (hx : H.Bd (-0.8) x) : H.Bd (-0.8) (landing x - landing 0) := by
  unfold fromPrint
  vdom [hx, c.lip (x + vertexAt late i) (0 + vertexAt late i)]

theorem vertex_jac (hx : H.Bd (-0.8) x) :
    K.g.Mates dust (jac chart (x + vertex late)) (jac Ep.station.orbit.phi (vertex late)) := by
  have d : K.g.Dom ((x + vertex late) - vertex late) dust := by vdom [hx]
  exact (c.forward.couple (by unfold sep; dominance only) _ _ d).2

theorem expanded (x : ℋ (X 4)) :
    Ev (DifferentiableAt ℝ landing x ∧ jac landing x = jac chart (x + vertex late)) := by
  evt [c.print_tick late i, c.forward.diff (x + vertex late)] with tick diff
  rw [funext tick]
  constructor
  · exact (diff.comp x (differentiableAt_id.add_const _)).add_const _
  · unfold jac
    rw [fderiv_add_const, fderiv_comp_add_right]

theorem geometry (hx : H.Bd (-0.8) (x - landing 0)) :
    K.g.Mates dust (g0I x) (stationI aimpt) := by
  have atAxis : H.Bd (-0.01) (landing 0 - Ep.station.orbit.ray (landing 0 0)) := by
    unfold fromPrint
    apply axis_aligned c.toDesk
    simp only [rel, vertexAt, zero_add, X.tail_cons, sub_self]
    exact .zero
  obtain ⟨_, reg⟩ := axis_regular (x := x) c.toDesk (by
    vdom [hx, atAxis, c.wedge.lip_ray (x 0) (landing 0 0)])
  have gap := reg.station.val
  have per : Ev (stationI (aimpt + step i) = stationI aimpt) :=
    c.backdrop.periodic.mono fun p => p i aimpt
  have off : K.g.Dom (x - (aimpt + step i)) dust := by
    have tick : Ev (landing 0 = chart (vertex late) + step i) := by
      evt [c.print_tick late i] with e
      rw [e, zero_add]
    vdom [tick, hx, c.chart_gap (vertex late)]
  evrw [← per]
  refine Mates.trans (y := stationI x) (.of_right (.of_ordinary (c.station.mild x).low.val)
    (by dominance! only [gap]) (by dominance)) ?_
  exact mates_one off fun y _ => .of_ordinary (c.station.mild y).low

theorem metric (hx : H.Bd (-0.8) (x - landing 0)) :
    ¬ K.Lo 0 (g0I x - stationI aimpt) := by
  dominance only [(c.geometry hx).diff]

theorem centered_metric (late : ℋ Bool) (hx : H.Bd (-0.8) x) :
    ¬ K.Lo 0 (print0 late x - pullMetric Ep.station.orbit.phi stationI (vertex late)) := by
  have near := c.near (late := late) (i := 0) hx
  have g := c.geometry near
  simp only [fromPrint, vertexAt, mark_zero, add_zero] at g
  have result : K.g.Mates dust (print0 late x)
      (pullMetric Ep.station.orbit.phi stationI (vertex late)) := by
    unfold print0 aligned0 pullMetric
    simp only [ER.tensor_pullTen]
    have m := c.vertex_jac (late := late) hx
    exact m.tp.mm (g.mm m)
  dominance only [result.diff]

end Captain

theorem Delivery.centered [Ladder] {p : ℋ Port} {late : ℋ Bool} {i : ℋ ℤ} {x : ℋ (X 4)}
    (h : Delivery p late i) (hx : H.Bd (-0.8) x) :
    ¬ K.Lo 0
      (jac ((duct p i).labels ∘ fromPrint late i) x -
        (seatJac p late).mm (jac station.orbit.phi (vertex late))) := by
  have near := h.chief.near (late := late) (i := i) hx
  have eq : Ev (jac ((duct p i).labels ∘ fromPrint late i) x =
      (jac (duct p i).labels (fromPrint late i x)).mm (jac chart (x + vertex late))) := by
    evt [h.rows near, h.chief.expanded (late := late) (i := i) x] with a b
    rw [jac_comp a.1 b.1, b.2]
  evrw [eq]
  dominance only [((h.correctness near).mm (h.chief.vertex_jac (late := late) hx)).diff]

end
end
end Clearance
end

-- end internal

public theorem landings : StableAttractors.Usually StableAttractors.Ep.Landings := /-impl-/
  open StableAttractors StableAttractors.Ep StableAttractors.Ep.Clearance in by
    generic[5] e =>
      have : Ladder := demand% ladder
      have c := demand% captain
      have g := demand% goodDucts
      have r := demand% ductTracks
      have v := demand% gatePatches
      refine ⟨?_, fun _ _ _ => c.metric, fun l _ => c.centered_metric l⟩
      intro p late i hp
      have hout : Ev (board.HasOut p) := hp.mono fun e => e.1
      have hport : Ev (board.HasPort p) := hout.mono fun e => Or.inr e
      have h : Delivery p late i := ⟨c, hp, g.good i hout, r.track i hout, v.ready i hport⟩
      exact ⟨h.visits, h.center, h.labels, h.aperture, h.derivative, h.cov, h.centered⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
