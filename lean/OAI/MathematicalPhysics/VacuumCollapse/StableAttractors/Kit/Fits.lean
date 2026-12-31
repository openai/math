module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.Shop.Lottery
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdKitBackdrop
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdKitSeatSpec
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundryRoomy
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdStationBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdKitSeatAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTransmitDraftAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundrySpecs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthLayoutValid
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Leg
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdTransmitPathAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Direction
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Bounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Fitting the polygon

Uniform working estimates on ideal legs and their joins. Exact
backward construction of the perturbed wire polygon.
We'll obtain
`Cable.choice` for *all* placements (with fair dice), in
particular the choice on our lucky roll (`Cable.final_choice`).
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit

noncomputable section
open scoped Dominance EvRW VDom
open scoped Accelerate FastAdditive
set_option autoImplicit false

section
open Ray Set Filter Topology

variable {r t : ℋ ℝ} {G : ℋ (X 4 → Mat 4)}
  {x y : ℋ (X 4)} {p : ℋ (X 3)}

/-! ## Local fitting of an edge

We move a launch event along a curve (here a translated ray) to hit
a prescribed endpoint: vary the launch parameter and outgoing
momentum. Provided motion along the curve is transverse,
sky inversion makes this locally solvable (`Reg.fit`).

For existence we need no convergence of derivatives. We prove a
lower Lipschitz bound using contact. Here is our inversion lemma:
minimize residual norm in ball; at interior minimum with nonzero
value, derivative has nontrivial kernel (IFT), giving secants with arbitrarily
small ratio, which breaks lower bound.
-/

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem min_step {B : Set E} {z : E} {f : E → E}
    (hb : B ∈ 𝓝 z) (df : ContDiffAt ℝ 1 f z)
    (mn : IsMinOn (fun x => ‖f x‖) B z) (hn : f z ≠ 0) {c : ℝ} (hc : 0 < c) :
    ∃ w ∈ B, w ≠ z ∧ ‖f w - f z‖ ≤ c * ‖w - z‖ := by
  have d := df.hasStrictFDerivAt one_ne_zero
  have nk : (fderiv ℝ f z).toLinearMap.ker ≠ ⊥ := by
    intro kn
    rw [LinearMap.ker_eq_bot, LinearMap.injective_iff_surjective, ← LinearMap.range_eq_top] at kn
    have nb : f '' B ∈ 𝓝 (f z) := (d.map_nhds_eq_of_surj kn) ▸ image_mem_map hb
    have cl : f z ∈ closure (Metric.ball 0 ‖f z‖) := by
      rw [closure_ball _ (norm_ne_zero_iff.mpr hn)]; simp
    obtain ⟨_, ⟨w, wb, rfl⟩, lt⟩ := mem_closure_iff_nhds.mp cl _ nb
    exact (mn wb).not_gt (by simpa using lt)
  obtain ⟨v, hv, ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nk
  change fderiv ℝ f z v = 0 at hv
  have tr : Tendsto (fun t : ℝ => z + t • v) (𝓝[≠] 0) (𝓝 z) := by
    simpa only [zero_smul, add_zero, id_eq] using
      ((tendsto_id (x := 𝓝 (0 : ℝ))).smul_const v).const_add z |>.mono_left nhdsWithin_le_nhds
  obtain ⟨t, ht, wb, h⟩ := (eventually_mem_nhdsWithin.and ((tr.eventually hb).and
    (tr.eventually (d.hasFDerivAt.isLittleO.bound hc)))).exists
  refine ⟨_, wb, by simpa only [ne_eq, add_eq_left] using smul_ne_zero ht ne, ?_⟩
  simpa only [add_sub_cancel_left, map_smul, hv, smul_zero, sub_zero] using h

theorem local_fit {x : ℋ E} (f : ℋ (E → E))
    (pos : Ev (0 < r)) (tiny : r ≺ₒ 1)
    (resid : f x ≺ₒ r)
    (df : ∀ z : ℋ E, z - x ≺ₒ 1 → Ev (ContDiffAt ℝ 1 f z))
    (lower : ∀ z w : ℋ E, z - x ≺ₒ 1 → w - x ≺ₒ 1 → w - z ≲ₒ ‖f w - f z‖) :
    ∃ z : ℋ E, z - x ≺ₒ r ∧ Ev (f z = 0) := by
  have sub (z : ℋ E) (hz : Ev (z ∈ Metric.closedBall x r)) : z - x ≺ₒ 1 := by
    vdom [hz, tiny]
  have smooth : Ev (∀ z ∈ Metric.closedBall x r, ContDiffAt ℝ 1 f z) :=
    Ev.forall_iff.mpr fun z => Ev.imp_iff.mpr fun h => df z (sub z h)
  have e : Ev (∃ z ∈ Metric.closedBall x r,
      IsMinOn (fun y => ‖f y‖) (Metric.closedBall x r) z) := by
    evt [smooth, pos]
    exact (isCompact_closedBall ..).exists_isMinOn ⟨_, Metric.mem_closedBall_self pos.le⟩
      (fun y hy => (smooth y hy).continuousAt.norm.continuousWithinAt)
  obtain ⟨z, mn⟩ := Ev.exists_iff.mp e
  have dz := sub z (mn.mono fun h => h.1)
  have hz : z - x ≺ₒ r := by
    have h : Ev (‖f z‖ ≤ ‖f x‖) := by
      evt [mn, pos]
      exact mn.2 (Metric.mem_closedBall_self pos.le)
    have hz := resid.mono h
    exact (hz.sub resid).norm.smaller (lower x z .refl₁ dz)
  refine ⟨z, hz, ?_⟩
  by_contra hn
  have hi : Ev (dist z x < r) := by vdom [hz, pos]
  have step : Ev (∃ w ∈ Metric.closedBall x r, w ≠ z ∧ ‖f w - f z‖ ≤ r * ‖w - z‖) := by
    evt [mn, hi, Ev.not_iff.mpr hn, pos, df z dz] with mn hi hn pos df
    exact min_step (Metric.closedBall_mem_nhds_of_mem hi) df mn.2 hn pos
  obtain ⟨w, hw⟩ := Ev.exists_iff.mp step
  vdom [hw, tiny, lower z w dz (sub w (hw.mono fun h => h.1))]

end

theorem Reg.near (hg : Reg G) (hp : Aim p) (dt : t - x 0 ≺ₒ r) :
    land G x p t - x ≺ₒ r ∧ bearing G x p t - p ≺ₒ r := by
  have dx := hg.land_along x hp.shell (x 0) t
  have dp := hg.bearing_along x hp.shell (x 0) t
  simp only [land_self] at dx
  evrw [hp.initial G x] at dp
  exact ⟨dt.smaller dx, dt.smaller dp⟩

theorem Strict.quadratic {E : Type*} [NormedAddCommGroup E]
    {P : Gauge} {v : ℋ E} (h : Strict P r 1) (ne : Ev (r ≠ 0))
    (g : P.Dom v (r * r)) : Strict P v r := by
  dominance only [h, ne, g]

theorem Reg.drift {P : Gauge} (hg : Reg G) (hp : Aim p) {q : ℋ (X 3)} (hq : Aim q)
    (dx : Strict P (x - y) 1) (dp : Strict P (p - q) 1)
    (small : Strict P r 1) (ne' : Ev (r ≠ 0)) (dt : P.Dom (t - x 0) r) :
    Strict P (land G x p t - x - (t - x 0) • tangent G y q) r := by
  have b := hg.advance x hp.shell (x 0) t
  simp only [land_self] at b
  evrw [hp.initial G x] at b
  have dv := hg.tangent_strict hq.shell hp.shell dx dp
  have c : Strict P ((t - x 0) • (tangent G x p - tangent G y q)) r := by
    dominance only [ne', dt, dv]
  simp only [smul_sub] at c
  exact (small.quadratic ne' (b.of_ordinary.trans (dt.mul dt))).join c

theorem Reg.straight (hg : Reg G) (hp : Aim p) {s d : ℋ ℝ}
    (ds : s - x 0 ≺ₒ 1) (small : d ≺ₒ 1) (ne' : Ev (d ≠ 0)) (b : t - s ≲ₒ d) :
    land G x p t - land G x p s - (t - s) • tangent G x p ≺ₒ d := by
  obtain ⟨sx, sp⟩ := hg.near hp ds
  have h := hg.drift (hg.aim x hp.shell s) hp sx sp small ne' (t := t) b
  evrw [hg.continue_land x hp.shell s t] at h
  exact h

/-- Error map for varying launch parameter and momentum. -/
private def miss (G : X 4 → Mat 4) (f : ℝ → X 4) (y : X 4) (z : ℝ × X 3) :
    ℝ × X 3 :=
  (len z.2 - 1, X.tail (land G (f z.1) z.2 (y 0) - y))

private theorem land_diff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : X 4 → Mat 4}
    {x : E → X 4} {p : E → X 3} {t : E → ℝ} {z : E}
    (h : Flows G 0 (x z 0) (t z) (X.tail (x z), p z))
    (dx : ContDiffAt ℝ 1 x z) (dp : ContDiffAt ℝ 1 p z)
    (dt : ContDiffAt ℝ 1 t z) :
    ContDiffAt ℝ 1 (fun z => land G (x z) (p z) (t z)) z := by
  have i : ContDiffAt ℝ 1 (fun z => (x z 0, t z, X.tail (x z), p z)) z := by fun_prop
  have d := (h.dreg.of_le (by simp)).comp z i
  exact X.contDiff_cons.contDiffAt.comp z (dt.prodMk d.fst)

private theorem miss_diff {G : X 4 → Mat 4} {f : ℝ → X 4}
    {z : ℝ × X 3} {y : X 4}
    (h : Flows G 0 (f z.1 0) (y 0) (X.tail (f z.1), z.2))
    (df : ContDiffAt ℝ 1 f z.1) :
    ContDiffAt ℝ 1 (miss G f y) z := by
  unfold miss
  have d : ContDiffAt ℝ 1 (fun z : ℝ × X 3 => land G (f z.1) z.2 (y 0)) z :=
    land_diff h (by fun_prop) (by fun_prop) (by fun_prop)
  have ne : z.2 ≠ 0 := h.start.snd_ne
  fun_prop

/-! Setup: base launch at event `x` in direction `p` toward `y`.
Constrain launch point to the ray through `x` in (incoming) direction
`a`, translated by small `b`. Need strict turn (transverse
pairing), plus local sky inversion. -/

section
variable {a : ℋ (X 3)} {b : ℋ (X 4)}
  (hg : Reg G) (ha : Aim a) (hp : Aim p)
  (trans : (1 : ℋ ℝ) ≲ₒ (coat G x p ⬝ᵥ tangent G x a))
  (sky : ∀ i : ℋ (X 4), i - x ≺ₒ 1 → Sharp G ordinary i (y 0))
include hg ha hp trans sky

private theorem miss_lower (db : b ≺ₒ 1)
    (z w : ℋ (ℝ × X 3)) (tz : z - (x 0, p) ≺ₒ 1) (tw : w - (x 0, p) ≺ₒ 1) :
    let f : ℋ (ℝ → X 4) := fun t => land G x a t + b
    w - z ≲ₒ ‖miss G f y w - miss G f y z‖ := by
  intro f
  by_contra bad
  have err : miss G f y w - miss G f y z ≺ₒ ‖w - z‖ := fun g => bad g.of_norm
  have dlen : len w.2 - len z.2 ≺ₒ ‖w - z‖ := by
    simpa only [miss, Prod.fst_sub, sub_sub_sub_cancel_right] using err.fst
  have dy : land G (f w.1) w.2 (y 0) - land G (f z.1) z.2 (y 0) ≺ₒ ‖w - z‖ := by
    refine ((Strict.zero err.ne).cons err.snd).congr ?_
    evt []
    apply X.ext_tail
    · simp
    · simp [miss]
  -- Pair the difference. The endpoint pairing and hence the
  -- launch pairing vanish at this scale. This excludes displacement
  -- along our transverse curve.
  have small := (tw.join tz.flip).norm
  have bz : f z.1 - x ≺ₒ 1 := by
    simpa only [f, sub_add_eq_add_sub] using ((hg.near ha tz.fst).1.add db)
  have bound := hg.tangent_bound x ha.shell
  have sh := sky _ bz
  have hz := hp.shell.near tz.snd
  have hw := hp.shell.near tw.snd
  have lo := dot_stable (hg.coat_strict hp.shell hz bz tz.snd) bound trans
  have d : w - z ≲ₒ ‖w - z‖ := Gauge.Dom.self_norm
  have along : f w.1 - f z.1 - (w.1 - z.1) • tangent G x a ≺ₒ ‖w - z‖ := by
    simpa only [f, add_sub_add_right_eq_sub] using
      hg.straight ha tz.fst small err.ne (fst_dom d)
  have dx : f w.1 - f z.1 ≲ₒ (w.1 - z.1) := by
    simpa only [f, add_sub_add_right_eq_sub] using hg.land_along x ha.shell z.1 w.1
  have e := hg.contact hz sh.span small (dx.trans (fst_dom d)) (snd_dom d)
    (t' := y 0) (by simpa only [sub_self] using Gauge.Dom.zero)
  have zero := (dot_strict (hg.burden_bound hz sh.span) dy).sub (small.quadratic err.ne e)
  simp only [sub_sub_cancel] at zero
  have dt := kill_coeff (hg.coat_bound _ hz) zero along lo
  -- Once the parameter difference is small we can recover direction.
  have bp := sh.strict_len hz hw (dt.smaller dx) dy dlen
  have : w - z ≺ₒ ‖w - z‖ := dt.prod bp
  exact this Gauge.Dom.refl

/-- Local solution given translation and targeting error little-o of `r`. -/
theorem Reg.fit (pos : Ev (0 < r)) (tiny : r ≺ₒ 1) (db : b ≺ₒ r)
    (resid : land G x p (y 0) - y ≺ₒ r) :
    ∃ (s : ℋ ℝ) (q : ℋ (X 3)), s - x 0 ≺ₒ r ∧ q - p ≺ₒ r ∧ Aim q ∧
      Ev (land G (land G x a s + b) q (y 0) = y) := by
  let f : ℋ (ℝ → X 4) := fun t => land G x a t + b
  have sh := sky x .refl₁
  have h0 : miss G f y (x 0, p) ≺ₒ r := by
    have dx : f (x 0) - x ≺ₒ r := by simpa only [f, land_self, add_sub_cancel_left] using db
    have dl := hg.land_strict hp.shell hp.shell sh.span dx
      (.of_eq (Ev.all rfl) db.ne) (.of_eq (Ev.all rfl) db.ne)
    exact (Strict.of_eq hp db.ne).prod (dl.join resid).tail
  have diff : ∀ z : ℋ (ℝ × X 3), z - (x 0, p) ≺ₒ 1 →
      Ev (ContDiffAt ℝ 1 (miss G f y) z) := by
    intro z dz
    have hz := hp.shell.near dz.snd
    evt [hg.flows (f z.1) hz (y 0), hg.flows x ha.shell z.1] with h g
    have i : ContDiffAt ℝ 1 (land G x a) z.1 :=
      land_diff g contDiffAt_const contDiffAt_const contDiffAt_id
    exact miss_diff h (i.add contDiffAt_const)
  obtain ⟨z, dz, hz⟩ :=
    local_fit _ pos tiny h0 diff (miss_lower hg ha hp trans sky (db.trans tiny.bound))
  simp only [miss, Prod.mk_eq_zero, X.tail_sub, sub_eq_zero] at hz
  exact ⟨z.1, z.2, dz.fst, dz.snd, hz.mono (fun h => h.1),
    hz.mono (fun h => X.ext_tail (by simp) h.2)⟩

end

end

namespace Shop
open scoped Tactic.Generic
open Ep Ray Transmit Filter Topology

/-! ## Background -/

class Material [Epoch] : Prop where
  backdrop : Backdrop
  prep : TxPrep
  seated : Seated
  board : Designed
  bounds : StationBounds
  flat : flatStation.Roomy design
  period : flatStation.L = Δ
  room : Ev (station.Roomy design)

theorem Material.usually : Usually Material := by
  generic[8] ep =>
    exact ⟨demand% Ep.backdrop, demand% txPrep, demand% Ep.seated, demand% designed,
      demand% station_bounds, demand% flatStation_roomy, demand% flatStation_period,
      demand% station_roomy⟩

attribute [scoped instance] Material.backdrop Material.prep Material.seated
  Material.board Material.bounds

variable [Epoch] [Material]

theorem reg : Reg stationI := StationBounds.wide_regular .inner

theorem tube : Ev (Passage.Tube cfg.count station.wide station.H station.wideZoom design) :=
  Material.room.mono fun h => h.wide

theorem tau_pos : 0 < design.τ := Material.flat.wide.time

theorem short_sky {x : ℋ (X 4)} {t : ℋ ℝ} {P : Gauge}
    (rad : Ev (Cyl.rad x ≤ 0.4))
    (time : Ev (|t - x 0| ≤ design.τ))
    (lo : P.Dom (1 : ℋ ℝ) (t - x 0)) :
    Sharp stationI P x t where
  reg := reg
  span := Span.short (by dominance only [time])
  sky {p q} hp hq := by
    let z : ℋ (X 4) := land stationI x q t - land stationI x p t
    have h : Ev (|t - x 0| * ‖q - p‖ ≤ design.B * ‖X.tail z‖) := by
      evt [tube, rad, time, hp, hq] with T hr ht hp hq
      dsimp only [z]
      rw [X.tail_sub, land_tail, land_tail, ← dist_eq_norm, ← dist_eq_norm]
      exact T.short.sky _ _ ht _ _ _ hr hq hp
    change P.Dom _ ‖z‖
    refine (.trans ?_ (tail_dom .self_norm).norm)
    dominance only [lo, h]

/-! ## Trace identities -/

/-- Internal working geometry. -/
structure Desk [Cur] : Prop where
  regular : ∃ C, Regular stationI C
  period (j) : Function.Periodic stationI (X.cons (mark j) 0)

theorem desk : Ev Desk := by
  evt [Backdrop.metric.regular, Backdrop.periodic] with h p
  exact ⟨h, p⟩

section
omit [Material]
variable [Cur]

/-- Two legs compatible at the cut. -/
structure Follows (l k : Leg) : Prop where
  time : l.stop = k.start
  z : l.out stationI = k.z

@[simp] theorem eye_time (l : Leg) : eye l 0 = l.t := X.cons_zero _ (l.before stationI).1
theorem eye_tail (l : Leg) :
    X.tail (eye l) = (l.before stationI).1 := X.tail_cons ..

namespace Desk
variable (D : Desk) {l k : Leg}
include D

theorem flow {z : Phase 3} (hz : z.2 ≠ 0) (s t : ℝ) :
    Flows stationI 0 s t z :=
  D.regular.choose_spec.flows _ _ hz

theorem pre (h : l.Ok stationI) (t : ℝ) :
    run stationI (eye l) (come l) t = dflow stationI l.start t l.z := by
  rw [run, eye_time, eye_tail]
  exact h.incoming.dflow_change (D.flow h.live.z_ne _ _)

theorem post (h : l.Ok stationI) (t : ℝ) :
    run stationI (eye l) (go l) t = dflow stationI l.stop t (l.out stationI) := by
  rw [run, eye_time, eye_tail, ← (D.flow h.out_ne _ _).dflow_dir]
  let f := D.flow (h.live.sweep_ne 1) l.t t
  exact f.dflow_dir.trans (h.outgoing.dflow_change f).symm

theorem across (h : l.Ok stationI) (n : Follows l k) :
    land stationI (eye l) (go l) (eye k 0) = eye k ∧
    bearing stationI (eye l) (go l) (eye k 0) = come k := by
  rw [land, bearing, eye_time, D.post h, n.time, n.z]
  exact ⟨rfl, rfl⟩

theorem copy (h : l.Live stationI) (j : ℤ) :
    eye (l.shift (mark j)) = eye l + X.cons (mark j) 0 ∧
    (l.shift (mark j)).before stationI = l.before stationI ∧
    (l.shift (mark j)).sweep stationI = l.sweep stationI ∧
    (l.shift (mark j)).ruling stationI = l.ruling stationI := by
  obtain ⟨_, r⟩ := D.regular
  have p := D.period j
  exact ⟨h.shift_event r p, h.shift_before r p, h.shift_sweep r p, h.shift_ruling r p⟩

end Desk

/-- A wire joining right through, gate to gate. -/
structure Tied (p : Port) (w : Wire) : Prop where
  ok : w.Ok stationI
  many : 5 ≤ w.n
  follows (i) : i + 1 < w.n → Follows (w.leg i) (w.leg (i + 1))
  inlet : w.first.start = gateTime
  outlet : w.last.stop = gateTime + mark (board.shift p)
  first : w.first.z = seatPose p
  last : w.last.out stationI = seatPose (board.dst p)

variable {p : Port} {w w' : Wire}

theorem Tied.first_ok (h : Tied p w) :
    w.first.Ok stationI :=
  h.ok.ok 0 h.ok.pos

theorem Tied.last_ok (h : Tied p w) :
    w.last.Ok stationI :=
  h.ok.ok _ (by have := h.ok.pos; omega)

theorem Tied.pre (h : Tied p w) (D : Desk) (t : ℝ) :
    run stationI (eye w.first) (come w.first) t = dflow stationI gateTime t (seatPose p) := by
  rw [D.pre h.first_ok, h.inlet, h.first]

theorem Tied.post (h : Tied p w) (D : Desk) (t : ℝ) :
    run stationI (eye w.last) (go w.last) t =
      dflow stationI (gateTime + mark (board.shift p)) t (seatPose (board.dst p)) := by
  rw [D.post h.last_ok, h.outlet, h.last]

theorem Tied.same_pre (h : Tied p w) (D : Desk) (g : Tied p w') :
    eye w'.first = land stationI (eye w.first) (come w.first) (eye w'.first 0) := by
  rw [land, h.pre D, ← g.pre D, ← land, land_self]

theorem Tied.same_post (h : Tied p w) (D : Desk) (g : Tied p w') :
    eye w'.last = land stationI (eye w.last) (go w.last) (eye w'.last 0) := by
  rw [land, h.post D, ← g.post D, ← land, land_self]

end

variable {p : ℋ Port} {w : ℋ Wire}

omit [Material] in
theorem tied (h : TxDraft p w) : Ev (Tied p w) := by
  evt [h.ok, h.many 5, h.start, h.stop, h.first, h.last, h.joined]
    with ok many a b c d join
  rw [ok.cut_zero] at a
  rw [Wire.cut_n] at b
  refine ⟨ok, many, fun i hi => ⟨?_, join _ hi⟩, a, b, c, d⟩
  rw [ok.stop i (by omega), Wire.start hi]

/-! ## Ordinary margins at bends, via echo-normalized limits -/

/-- A short-leg limit after specified recentering. -/
structure Image (l : ℋ Leg) (j : ℋ ℤ) (L : Leg) : Prop where
  ok : Ev (l.Ok stationI)
  cv : Leg.Converges (l.shift (mark j)) L
  short : L.Short flatI district maxSpan

/-- A short leg admitting such a limit. -/
structure Bend (l : ℋ Leg) : Prop where
  short : Ev (l.Short stationI district maxSpan)
  compact : ∃ (j : ℋ ℤ) (L : Leg), Image l j L

omit [Material] in
theorem bend (h : TxDraft p w) {i : ℋ ℕ} (hi : Ev (i < w.n)) : Bend (w.leg i) where
  short := h.short hi
  compact := by
    obtain ⟨j, L, c, s⟩ := h.compact hi
    exact ⟨j, L, (h.short hi).mono (fun h => h.toOk), c, s⟩

variable {l k : ℋ Leg} {j : ℋ ℤ} {L : Leg}

omit [Material] [Epoch] in
theorem face_cv {n : ℕ} {p : ℋ (X n)} {q : X n} (h : Cv p q) (ne : q ≠ 0) :
    Cv (face p) (face q) :=
  ((h.post continuous_len.continuousAt).inv₀ (by simpa using ne)).smul h

namespace Image
variable (h : Image l j L)
include h

theorem event : Cv (eye l + X.cons (mark j) 0) (L.event flatI) :=
  (h.cv.event Backdrop.metric h.short.toOk.live).congr_ev (by
    evt [desk, h.ok] with D ok; exact (D.copy ok.live j).1)

theorem pos : Cv (X.tail (eye l)) (X.tail (L.event flatI)) := by
  refine (h.event.post X.continuous_tail.continuousAt).congr_ev ?_
  evt []
  simp

theorem before : Cv (l.before stationI) (L.before flatI) :=
  (h.cv.before Backdrop.metric h.short.toOk.live).congr_ev (by
    evt [desk, h.ok] with D ok; exact (D.copy ok.live j).2.1)

theorem ruling : Cv (l.ruling stationI) (L.ruling flatI) :=
  (h.cv.ruling Backdrop.metric h.short.toOk.live).congr_ev (by
    evt [desk, h.ok] with D ok; exact (D.copy ok.live j).2.2.2)

theorem sweep {u : ℋ ℝ} {θ : ℝ} (hu : Cv u θ) :
    Cv (l.sweep stationI u) (L.sweep flatI θ) :=
  (h.cv.sweep Backdrop.metric h.short.toOk.live hu).congr_ev (by
    evt [desk, h.ok] with D ok
    exact congrFun (D.copy ok.live j).2.2.1 u)

theorem incoming : Cv (come l) (face (L.before flatI).2) :=
  face_cv h.before.snd_nhds h.short.toOk.live.before_ne

theorem outgoing : Cv (go l) (face (L.sweep flatI 1).2) :=
  face_cv (h.sweep tendsto_const_nhds).snd_nhds (h.short.toOk.live.sweep_ne _)

omit [Material] in
theorem left : Cv (l.t - l.start) (L.t - L.start) :=
  Cv.congr_ev (h.cv.t.sub h.cv.start) (Ev.all (add_sub_add_right_eq_sub ..))

omit [Material] in
theorem right : Cv (l.stop - l.t) (L.stop - L.t) :=
  Cv.congr_ev (h.cv.stop.sub h.cv.t) (Ev.all (add_sub_add_right_eq_sub ..))

end Image

omit [Material] [Epoch] in
theorem bend_region {G : X 4 → Mat 4} {D : District} {a : ℝ}
    (h : L.Short G D a) : L.event G ∈ D.region := by
  have g := h.region (h.toOk.bend_stage (θ := 0) ⟨le_rfl, zero_le_one⟩)
  rw [h.toOk.live.pose_bend] at g
  exact g

namespace Bend
variable (h : Bend l)
include h

section
omit [Material]

theorem ok : Ev (l.Ok stationI) := h.short.mono fun g => g.toOk

theorem region : Ev (eye l ∈ district.region) := h.short.mono fun g => bend_region g

theorem incoming : Aim (come l) := h.ok.mono fun g => len_face g.live.before_ne

theorem outgoing : Aim (go l) := h.ok.mono fun g => len_face (g.live.sweep_ne 1)

theorem left : (1 : ℋ ℝ) ≲ₒ (l.t - l.start) := by
  obtain ⟨_, _, g⟩ := h.compact
  exact (cv_lo g.left (sub_pos.mpr g.short.lt₁).ne').trans Gauge.Dom.refl.norm

theorem right : (1 : ℋ ℝ) ≲ₒ (l.stop - l.t) := by
  obtain ⟨_, _, g⟩ := h.compact
  exact (cv_lo g.right (sub_pos.mpr g.short.lt₂).ne').trans Gauge.Dom.refl.norm

end

theorem turn : (1 : ℋ ℝ) ≲ₒ ‖go l - come l‖ := by
  obtain ⟨_, _, g⟩ := h.compact
  refine split_limits g.incoming g.outgoing ?_
  rw [← g.short.toOk.live.sweep_zero]
  exact g.short.toOk.dir_injective.ne zero_ne_one

theorem vin_bound : vin l ≲ₒ 1 := reg.tangent_bound _ h.incoming.shell

theorem vout_bound : vout l ≲ₒ 1 := reg.tangent_bound _ h.outgoing.shell

theorem trans_in :
    (1 : ℋ ℝ) ≲ₒ (coat stationI (eye l) (go l) ⬝ᵥ vin l) :=
  reg.transverse _ h.outgoing h.incoming h.turn

theorem trans_out :
    (1 : ℋ ℝ) ≲ₒ (coat stationI (eye l) (come l) ⬝ᵥ vout l) :=
  reg.transverse _ h.incoming h.outgoing (h.turn.congr_right (Ev.all (norm_sub_rev ..)))

theorem rad {x : ℋ (X 4)} (dx : x - eye l ≺ₒ 1) : Ev (Cyl.rad x ≤ 0.4) := by
  obtain ⟨_, L, g⟩ := h.compact
  have rad := (Material.flat.wide.region _ (subset_closure (bend_region g.short))).1
  have cv : Cv (X.tail x) (X.tail (L.event flatI)) := cv_offset g.pos dx.tail
  exact (cv.post continuous_len.continuousAt).eventually (ge_mem_nhds rad)

end Bend

structure Edge (l k : ℋ Leg) : Prop where
  a : Bend l
  b : Bend k
  follows : Ev (Follows l k)

omit [Material] in
theorem edge (h : TxDraft p w) {i : ℋ ℕ} (hi : Ev (i + 1 < w.n)) :
    Edge (w.leg i) (w.leg (i + 1)) where
  a := bend h (hi.mono fun g => by omega)
  b := bend h hi
  follows := by evt [tied h, hi] with g hi; exact g.follows i hi

namespace Edge
variable (h : Edge l k)
include h

theorem reaches : Ev (land stationI (eye l) (go l) (eye k 0) = eye k) := by
  evt [desk, h.a.ok, h.follows] with D ok f
  exact (D.across ok f).1

theorem arrives : Ev (bearing stationI (eye l) (go l) (eye k 0) = come k) := by
  evt [desk, h.a.ok, h.follows] with D ok f
  exact (D.across ok f).2

theorem step : Ev (eye k 0 - eye l 0 ∈ Set.Ioc 0 (design.τ / 50)) := by
  evt [h.a.short, h.b.short, h.follows] with l k f
  rw [eye_time, eye_time]
  refine ⟨sub_pos.mpr (l.lt₂.trans (f.time.trans_lt k.lt₁)), ?_⟩
  linarith only [l.lt₁, k.lt₂, f.time, l.length_lt, k.length_lt, Seated.span]

omit [Material] in
theorem lo : (1 : ℋ ℝ) ≲ₒ (eye k 0 - eye l 0) := by
  have s : Ev (0 ≤ l.stop - l.t ∧ l.stop - l.t ≤ eye k 0 - eye l 0) := by
    evt [h.a.ok, h.b.ok, h.follows] with a b f
    rw [eye_time, eye_time]
    exact ⟨sub_nonneg.mpr a.lt₂.le, sub_le_sub (f.time.trans_le b.lt₁.le) le_rfl⟩
  vdom [s, h.a.right]

theorem sky {x : ℋ (X 4)} {t : ℋ ℝ}
    (dx : x - eye l ≺ₒ 1) (dt : t - eye k 0 ≺ₒ 1) :
    Sharp stationI ordinary x t := by
  have d : x 0 - eye l 0 ≺ₒ 1 := dx.proj _
  apply short_sky (h.a.rad dx)
  · vdom [d, dt, h.step, tau_pos]
  · vdom [d, dt, h.lo]

theorem sharp : Sharp stationI ordinary (eye l) (eye k 0) :=
  h.sky .refl₁ .refl₁

theorem burden_null :
    Ev (burden stationI (eye l) (go l) (eye k 0) ⬝ᵥ vin k = 0) := by
  unfold vin
  have g := reg.burden_null (eye l) h.a.outgoing.shell (eye k 0)
  evrw [h.reaches, h.arrives] at g
  exact g

theorem burden_bound :
    burden stationI (eye l) (go l) (eye k 0) ≲ₒ 1 :=
  reg.burden_bound h.a.outgoing.shell h.sharp.span

theorem burden_lo :
    (1 : ℋ ℝ) ≲ₒ (burden stationI (eye l) (go l) (eye k 0) ⬝ᵥ vout k) := by
  refine reg.burden_lo h.a.outgoing.shell h.sharp.span ?_
  evrw [h.reaches, h.arrives]
  exact h.b.trans_out

end Edge

/-! ## Installing a polygon backward

For `Cable` (a wired port), every bend index (`Peg`) gets the
uniform geometry above. Apply local fitting one bend at a time,
backwards. `cluster` is the working radius. The key to staying
within it for arbitrarily many steps:

* If the next bend fits, the preliminary incoming ray still
  hits it up to little-o of that radius (`drift`).
* Thus here at the previous bend, launching along this edge,
  we can solve with similarly small error (`make_prev`).

This gives existence of a fitted polygon. Thus our chosen polygon
at any fair dice fits (`Cable.fit`), meeting the requirements
from Transmit (`choice`).
-/

variable {d : ℋ Dice}

abbrev Cable (p : ℋ Port) := Ev (board.IsWire p)

structure Peg (p : ℋ Port) (i : ℋ ℕ) : Prop where
  cable : Cable p
  valid : Ev (i < N p)

theorem Cable.base_draft (h : Cable p) : TxDraft p (tempWire p) := TxPrep.temp h

theorem Cable.many (h : Cable p) : Ev (5 ≤ N p) := h.base_draft.many 5

theorem Cable.first (h : Cable p) : Peg p 0 := ⟨h, h.many.mono fun g => by omega⟩

theorem Cable.last (h : Cable p) : Peg p (N p - 1) := ⟨h, h.many.mono fun g => by omega⟩

variable {i : ℋ ℕ}

section
omit [Material]

theorem Peg.slot_mem (h : Peg p i) : Ev ((p, i) ∈ slots) := by
  evt [h.cable, h.valid] with c v
  exact Shop.slot_mem c v.le

theorem Peg.prev (h : Peg p (i + 1)) : Peg p i :=
  ⟨h.cable, h.valid.mono fun g => by omega⟩

theorem Peg.step (h : Peg p i) :
    Peg p (i + 1) ∨ Ev (i + 1 = N p) := by
  have g : Ev (i + 1 < N p ∨ i + 1 = N p) := h.valid.mono fun g => by omega
  exact (Ev.or_iff.mp g).imp_left fun g => ⟨h.cable, g⟩

end

theorem Peg.base_bend (h : Peg p i) : Bend (base p i) :=
  bend h.cable.base_draft h.valid

theorem Peg.base_edge (h : Peg p (i + 1)) : Edge (base p i) (base p (i + 1)) :=
  edge h.cable.base_draft h.valid

section
omit [Material]

private theorem nudge_tiny (hd : Fair d) (p : ℋ Port) (i : ℋ ℕ) :
    nudge i (wobble d p i) ≺ₒ cluster := by
  refine (wobble_tiny hd p i).mono ?_
  evt []
  unfold nudge
  split
  · simp
  exact le_rfl

private theorem fitting {x : ℋ (X 4)} {q : ℋ (X 3)} (h : Ev (At p i (wobble d p i) x q)) :
    x - eye (base p i) ≺ₒ 1 ∧ q - go (base p i) ≺ₒ 1 :=
  ⟨cluster_tiny.mono (h.mono fun g => g.dx.trans (le_abs_self _)),
    cluster_tiny.mono (h.mono fun g => g.dq.trans (le_abs_self _))⟩

private theorem within {n : ℕ} {v : ℋ (X n)} (h : v ≺ₒ cluster) : Ev (‖v‖ ≤ cluster) :=
  h.le.mono fun g => by rwa [abs_of_pos cluster_pos] at g

end

private theorem make_last (hi : Peg p i) (hl : Ev (i + 1 = N p)) (hd : Fair d) :
    Ev (∃ x q, At p i (wobble d p i) x q) := by
  let x : ℋ (X 4) := eye (base p i)
  let q : ℋ (X 3) := go (base p i)
  have aim : Aim q := hi.base_bend.outgoing
  let t : ℋ ℝ := x 0 + wobble d p i 0
  have dt : t - x 0 ≺ₒ cluster := by
    simpa only [t, add_sub_cancel_left] using (wobble_tiny hd p i).proj 0
  obtain ⟨dx, dq⟩ := reg.near aim dt
  evt [within dx, within dq, reg.aim x aim.shell t, hl] with dx dq unit hl
  refine ⟨_, _, unit, dx, dq, by omega, fun _ => ?_⟩
  rw [land_time]
  exact ⟨rfl, rfl, rfl⟩

private theorem drift (hi : Peg p i) (hd : Fair d)
    {x : ℋ (X 4)} {q : ℋ (X 3)} (h : Ev (At p i (wobble d p i) x q)) :
    land stationI (eye (base p i)) (come (base p i)) (x 0) - x ≺ₒ cluster := by
  have l := hi.base_bend
  rcases hi.step with g | hl
  · let b : ℋ (X 4) := nudge i (wobble d p i)
    have e : Ev (x - b = land stationI (eye (base p i)) (come (base p i)) ((x - b) 0)) := by
      evt [h, g.valid] with h g; exact h.point g
    have db : b ≺ₒ cluster := nudge_tiny hd p i
    have dt : x 0 - (x - b) 0 ≺ₒ cluster := by simpa using db.proj 0
    vdom [dt.smaller (reg.land_along (eye (base p i)) l.incoming.shell _ _), db, e]
  · have dt : x 0 - eye (base p i) 0 ≺ₒ cluster := by
      apply ((wobble_tiny hd p i).proj 0).congr
      evt [h, hl]
      rw [(h.last hl).1, add_sub_cancel_left]
    refine (reg.near l.incoming dt).1.join ((reg.near l.outgoing dt).1.flip.congr ?_)
    evt [h, hl]
    rw [← (h.last hl).2.1]

private theorem make_prev (hi : Peg p (i + 1)) (hd : Fair d)
    {y : ℋ (X 4)} {r : ℋ (X 3)}
    (h : Ev (At p (i + 1) (wobble d p (i + 1)) y r)) :
    Ev (∃ x q, At p i (wobble d p i) x q ∧ land stationI x q (y 0) = y) := by
  have e := hi.base_edge
  have a := e.a.outgoing
  have resid : land stationI (eye (base p i)) (go (base p i)) (y 0) - y ≺ₒ cluster := by
    evrw [← reg.continue_land (eye (base p i)) a.shell (eye (base p (i + 1)) 0) (y 0)]
    evrw [e.arrives, e.reaches]
    exact drift hi hd h
  have db := nudge_tiny hd p i
  obtain ⟨s, q, ds, dq, aim, hit⟩ :=
    reg.fit e.a.incoming a e.a.trans_in
      (fun _ dx => e.sky dx ((fitting h).1.proj 0))
      (Ev.all cluster_pos) cluster_tiny db resid
  have dx : land stationI (eye (base p i)) (come (base p i)) s +
      nudge i (wobble d p i) - eye (base p i) ≺ₒ cluster := by
    simpa only [sub_add_eq_add_sub] using (reg.near e.a.incoming ds).1.add db
  evt [hi.valid, within dx, within dq, aim, hit] with hi dx dq aim hit
  refine ⟨_, _, ⟨aim, dx, dq, fun _ => ?_, by omega⟩, hit⟩
  rw [add_sub_cancel_right, land_time]

omit [Material] [Epoch] in
private theorem chain {α : Type} (A : ℕ → α → Prop) (R : α → α → Prop)
    (n : ℕ) (step : ∀ i, i + 1 < n → ∀ y, A (i + 1) y → ∃ x, A i x ∧ R x y)
    (z : α) (hz : A (n - 1) z) :
    ∃ f : ℕ → α, (∀ i < n, A i (f i)) ∧ ∀ i, i + 1 < n → R (f i) (f (i + 1)) := by
  choose g a r using step
  let f := (measure (n - ·)).wf.fix (C := fun i => {x // i < n → A i x}) fun i later =>
    if h : i + 1 < n then
      let y := later (i + 1) (show n - (i + 1) < n - i by omega)
      ⟨g i h y (y.2 h), fun _ => a i h y (y.2 h)⟩
    else ⟨z, fun hi => by rwa [show i = n - 1 by omega]⟩
  refine ⟨fun i => f i, fun i => (f i).2, fun i hi => ?_⟩
  simp only [f]
  rw [WellFounded.fix_eq, dite_eq_left hi]
  exact r i hi _ ((f (i + 1)).2 hi)

theorem Cable.fit (h : Cable p) (hd : Fair d) :
    Ev (Fit p (wobble d p) (jig d p)) := by
  have last := make_last h.last (h.many.mono fun g => by omega) hd
  have step : Ev (∀ i, i + 1 < N p → ∀ y r, At p (i + 1) (wobble d p (i + 1)) y r →
      ∃ x q, At p i (wobble d p i) x q ∧ land stationI x q (y 0) = y) := by
    simp only [Ev.forall_iff, Ev.imp_iff]
    exact fun _ hi _ _ g => make_prev ⟨h, hi⟩ hd g
  evt [last, step]
  obtain ⟨x, q, hx⟩ := last
  apply Classical.epsilon_spec
  obtain ⟨f, a, b⟩ := chain (α := X 4 × X 3)
    (fun i z => At p i (wobble d p i) z.1 z.2)
    (fun x y => land stationI x.1 x.2 (y.1 0) = y.1)
    (N p) (by simpa only [Prod.forall, Prod.exists] using step) (x, q) hx
  exact ⟨⟨fun i => (f i).1, fun i => (f i).2⟩, a, b⟩

omit [Material] in
theorem Fit.pins [Cur] {p : Port} {w : ℕ → X 4} {P : Polygon}
    (f : Fit p w P) (D : Desk) (h : Tied p (tempWire p)) :
    TxPins p (N p) P := by
  have n : 5 ≤ N p := h.many
  refine ⟨fun i hi => (f.loc i hi).unit, ?_, ?_, ?_⟩
  · have e := (f.loc 0 (by omega)).point (by omega)
    simp only [nudge, ↓reduceIte, sub_zero] at e
    calc P.pos 0
      _ = (run stationI (eye (base p 0)) (come (base p 0)) (P.t 0)).1 :=
          (congrArg X.tail e).trans (land_tail ..)
      _ = _ := congrArg Prod.fst (h.pre D (P.t 0))
  · obtain ⟨_, a, b⟩ := (f.loc (N p - 1) (by omega)).last (by omega)
    rw [← h.post D]
    exact Prod.ext ((congrArg X.tail a).trans (land_tail ..)) b
  · exact fun i hi => (congrArg X.tail (f.edge i hi).symm).trans (land_tail ..)

theorem Peg.fit (h : Peg p i) (hd : Fair d) :
    Ev (At p i (wobble d p i) ((jig d p).x i) ((jig d p).p i)) := by
  evt [h.cable.fit hd, h.valid] with f hi
  exact f.loc i hi

namespace Cable
variable (h : Cable p)
include h

theorem choice (hd : Fair d) : TxChoiceOK p (jig d p) (swivel d p) where
  pins := by
    evt [h.fit hd, desk, tied h.base_draft] with f D g
    exact f.pins D g
  near :=
    ⟨fun {_} hi => (fitting (Peg.fit ⟨h, hi⟩ hd)).1.cv,
      fun {_} hi => (fitting (Peg.fit ⟨h, hi⟩ hd)).2.cv⟩
  tiny i _ := swivel_cv hd p i

theorem final_choice : TxChoiceOK p (poly p) (seed p) := by
  simp only [← roll_poly, ← roll_seed]
  exact h.choice lucky.ball

theorem restored (hd : Fair d) : TxRestored p (jig d p) (swivel d p) :=
  TxPrep.restored h (h.choice hd)

theorem draft (hd : Fair d) : TxDraft p (model d p) := (h.restored hd).draft

theorem number (hd : Fair d) : Ev ((model d p).n = N p) := (h.restored hd).n

theorem final_draft : TxDraft p (wire p) := (TxPrep.restored h h.final_choice).draft

theorem final_number : Ev ((wire p).n = N p) := (TxPrep.restored h h.final_choice).n

end Cable

/-! ## Shifting legs -/

theorem district_period (k : ℤ) : district.Periodic (mark k) := by
  have h := Material.flat.periodic
  rw [Material.period] at h
  have e : X.cons (mark k) (0 : X 3) = k • X.cons Δ 0 := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [mark]
  exact ⟨by simpa [mark] using h.line.zsmul k,
    e ▸ h.region.zsmul k, e ▸ h.corridor.zsmul k, e ▸ h.rulings.zsmul k⟩

theorem short_shift (h : Ev (l.Short stationI district maxSpan)) (j : ℋ ℤ) :
    Ev ((l.shift (mark j)).Short stationI district maxSpan) := by
  evt [desk, h] with D h
  exact h.shift D.regular.choose_spec (D.period j) (district_period j)

theorem Bend.shift (h : Bend l) (j : ℋ ℤ) : Bend (l.shift (mark j)) where
  short := short_shift h.short j
  compact := by
    obtain ⟨i, L, g⟩ := h.compact
    refine ⟨i - j, L, (short_shift h.short j).mono (fun h => h.toOk), ?_, g.short⟩
    simpa only [Leg.shift_shift, mark_sub, add_sub_cancel] using g.cv

theorem Edge.shift (h : Edge l k) (j : ℋ ℤ) :
    Edge (l.shift (mark j)) (k.shift (mark j)) where
  a := h.a.shift j
  b := h.b.shift j
  follows := by
    evt [desk, h.a.ok, h.follows] with D ok g
    exact ⟨congrArg (· + mark j) g.time,
      (ok.live.shift_out D.regular.choose_spec (D.period j)).trans g.z⟩

/-! ## Placed bends

`job` in sending epoch zero. Its copies are given by `atLens`;
`Lit` says the lens index is valid.
-/

def job [Cur] (d : Dice) (p : Port) (i : ℕ) : Leg := (model d p).leg i

variable {r : ℋ Lens}

theorem Lit.peg (h : Lit r) : Peg r.track r.index := by
  have c := h.mono fun h => h.1
  refine ⟨c, ?_⟩
  evt [h, Cable.final_number c] with g n
  rw [← n]; exact g.2

namespace Peg
variable (h : Peg p i)
include h

theorem assigned : Ev (i < (wire p).n) := by
  evrw [h.cable.final_number]
  exact h.valid

theorem slot (hd : Fair d) : Ev (i < (model d p).n) := by
  evrw [h.cable.number hd]
  exact h.valid

theorem placed (hd : Fair d) : Bend (job d p i) :=
  bend (h.cable.draft hd) (h.slot hd)

theorem at_eye (hd : Fair d) :
    Ev (At p i (wobble d p i) (eye (job d p i)) (go (job d p i))) := by
  evt [h.fit hd, (h.cable.restored hd).draws, h.slot hd] with f g v
  have x : eye (job d p i) = _ := g.event i v
  have y : go (job d p i) = _ := g.out_dir i v
  rw [x, y]; exact f

theorem image (hd : Fair d) (g : Image (base p i) j L) :
    Image (job d p i) j L where
  ok := (h.placed hd).ok
  cv := (h.cable.restored hd).near j L h.valid g.cv
  short := g.short

theorem near (hd : Fair d) : eye (job d p i) - eye (base p i) ≺ₒ 1 :=
  (fitting (h.at_eye hd)).1

theorem near_come (hd : Fair d) : come (job d p i) - come (base p i) ≺ₒ 1 := by
  obtain ⟨_, _, g⟩ := h.base_bend.compact
  exact (cv_tiny (h.image hd g).incoming).join (cv_tiny g.incoming).flip

theorem near_vin (hd : Fair d) : vin (job d p i) - vin (base p i) ≺ₒ 1 :=
  reg.tangent_strict h.base_bend.incoming.shell (h.placed hd).incoming.shell
    (h.near hd) (h.near_come hd)

end Peg

theorem Peg.adjacent (h : Peg p (i + 1)) (hd : Fair d) : Edge (job d p i) (job d p (i + 1)) :=
  edge (h.cable.draft hd) (h.slot hd)

namespace Lit
variable (h : Lit r)
include h

theorem runs (hd : Fair d) : Bend (atLens d r) :=
  (h.peg.placed hd).shift r.epoch

theorem placed : Bend r.leg := by
  simpa only [roll_atLens] using h.runs lucky.ball

theorem loc (hd : Fair d) :
    Ev (Shop.loc d (.bend r) =
      eye (job d r.track r.index) + X.cons (mark r.epoch) 0) := by
  evt [desk, (h.peg.placed hd).ok] with D ok
  exact (D.copy ok.live r.epoch).1

theorem image (bd : r.t + mark j ≲ₒ 1) : ∃ L, Image r.leg j L := by
  obtain ⟨L, c, s⟩ := h.peg.cable.final_draft.limit (j := r.epoch + j) h.peg.assigned (by
    simp only [mark_add, ← add_assoc]
    exact bd)
  refine ⟨L, h.placed.ok, ?_, s⟩
  change Leg.Converges (((_ : Leg).shift (mark r.epoch)).shift _) _
  simpa only [mark_add, Leg.shift_shift] using c

theorem remaining : Ev (0 < r.remaining) := by
  have d := h.peg.cable.final_draft
  evt [h, d.ok, d.stop] with h ok stop
  set w := wire r.track
  have g := (ok.ok _ h.2).lt₂
  rw [ok.stop _ h.2] at g
  have e := g.trans_le (ok.cut_le h.2 le_rfl)
  rw [stop] at e
  unfold Lens.remaining
  change 0 < _ - ((w.leg r.index).t + mark r.epoch)
  rw [add_comm r.epoch, mark_add, ← add_assoc, add_sub_add_right_eq_sub]
  exact sub_pos.mpr e

end Lit

theorem display : Ev Display := by
  have count : Ev (∀ p, board.IsWire p → (wire p).n = N p) := by
    simp only [Ev.forall_iff, Ev.imp_iff]; exact fun _ => Cable.final_number
  have time : Ev (∀ l : Lens, l.Ok →
      |l.t - ((template l.track).t l.index + mark l.epoch)| ≤ Δ) := by
    simp only [Ev.forall_iff, Ev.imp_iff]
    intro l h
    have dt := ((Lit.peg h).near lucky.ball).proj 0
    simp only [job, roll_model, Pi.sub_apply, eye_time] at dt
    change Ev (|(((wire l.track).leg l.index).t + mark l.epoch) -
      ((base l.track l.index).t + mark l.epoch)| ≤ Δ)
    vdom [dt, Δ_pos]
  evt [count, time]
  exact ⟨count, fun g => time _ g⟩

end Shop

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit
