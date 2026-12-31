module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondPassageFrost
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage.Lanes
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdWedgeWindCompare
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdWedgeCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Hamilton
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Convex
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Direction
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthSegment
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CvJet
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonCompare
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeLagAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Winds.ThirdWedgeWindDecode
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Winds.ThirdWedgeWindsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.ZoomAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.ThirdWedgeWindHorizon
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondSoftAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthMarkAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthRate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Station geometry for placing a tube

API and short-time estimates for soft tube placement. "Dawn" = light
perturbations of a calm station.

* `Calm`: winds station with smallness; gives `World` and `Gen`.
  Conventions and helpers around the pole (unit phase on the marked
  generator). In particular `y_rank` (sky derivative of comoving
  angular label is full rank there).
* `SoftLimit`, `Drifts`: soft convergence; may zoom around any
  drifting time, since the base is periodic. We collect common
  corollaries, e.g. trajectory convergence (`Frost`), finite-time
  ray flow derivatives (`flow_jet`), comoving labels including
  limits on the remote past tail (`tail`).
* Short-time displacement (`step`, `step_pair`, `step_var`) and
  initial separation on the sky, including the derivative version.
  The end result `SoftLimit.early` supplies the `Short` field for
  tube construction. Here one needs estimates on arbitrarily small
  time scales. This is compatible with soft comparisons: at second
  derivative level even unit-time *integrated* control suffices
  for convergence of flow derivatives; to resolve finer scales we
  take difference quotients in time of **position** (only), as
  position velocity has even pointwise C¹ convergence at comparing
  points.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage

set_option autoImplicit false

open scoped Accelerate FastAdditive

public section
noncomputable section

open Set

open Cyl
open Ray Wedge Filter Topology
variable {c : Source.Config}

/-- A regular winds station, with the smallness for horizon attraction. -/
structure Calm (S : Station c) : Prop where
  tiny : c.α < 1 / (10 ^ 9 * c.M)
  winds : S.Winds

/-- Unit marked phase. -/
abbrev pole (S : Station c) (u : ℝ) := dir (S.mark.z u)

namespace Calm
variable {S : Station c} (h : Calm S)
include h

lemma opt : StationOpt c.M c.α S.L S.G S.H S.mark := h.winds.opt

lemma pos : 0 < S.L := h.opt.pos

lemma world : World S.G S.H := by
  refine ⟨?_, ⟨S.L, h.pos, fun s => ⟨h.opt.periodic s, h.opt.horPeriodic s⟩⟩, ?_⟩
  · apply h.opt.good.of_le
    have hm : 10 ≤ 4 * c.M := by have := h.winds.many; omega
    exact_mod_cast hm
  intro s
  apply h.opt.attractor h.winds.many _ h.tiny _ (Nat.zero_le _)
  unfold Source.Config.α
  positivity

lemma mark : IsMark (S.G .inner) S.L S.mark := h.opt.mark

lemma κ : 0 < S.v.κ := h.opt.rates.pos

lemma north : IsOrbit (S.G .inner) S.L S.mark.orbit :=
  h.opt.ns.choose_spec.1.north

omit h in
lemma dir_ray (S : Station c) (u : ℝ) : dir (S.mark.ray u) = pole S u :=
  dir_dil (Real.exp_pos _) _

lemma gen (u : ℝ) : Gen S.G S.H .inner u (S.mark.z u) := by
  refine ⟨h.world, ?_⟩
  obtain ⟨hθ, e⟩ := h.opt.ns.choose_spec.1.liftN u
  exact ⟨_, hθ, (dir_ray S u).symm.trans e⟩

lemma genPole (u : ℝ) : Gen S.G S.H .inner u (pole S u) := (h.gen u).to_dir

lemma freq_pole (u : ℝ) : freq (pole S u) = 1 := freq_dir (h.gen u).snd

lemma neg (u : ℝ) : (pole S u).2 0 < 0 :=
  mul_neg_of_pos_of_neg (inv_pos.mpr (h.gen u).freqPos) (h.mark.neg u)

lemma drive (u : ℝ) :
    HasDerivAt S.mark.z (Cyl.drive (S.G .inner) S.v.κ u (S.mark.z u)) u :=
  h.mark.deriv_z u

lemma deriv_pos (u : ℝ) :
    HasDerivAt (fun t => (S.mark.z t).1) (rhs (S.G .inner) 0 u (S.mark.z u)).1 u := by
  have e : HasDerivAt (fun t => (S.mark.z t).1) _ u := (h.drive u).fst
  simpa only [Cyl.drive, Prod.fst_add, add_zero] using e

lemma mark_cont : Continuous S.mark.z :=
  continuous_iff_continuousAt.mpr fun t => (h.drive t).continuousAt

lemma mark_period : Function.Periodic S.mark.z S.L := h.mark.periodic_z

lemma dflow (u t : ℝ) :
    Ray.dflow (S.G .inner) u t (pole S u) = pole S t := by
  rw [← dir_ray, ← dir_ray]
  exact h.north.dflow u t

lemma pos_pole (u t : ℝ) :
    (flow (S.G .inner) 0 u t (pole S u)).1 = (S.mark.z t).1 :=
  (congrArg Prod.fst (h.dflow u t) :)

lemma zero (u : ℝ) :
    gap (S.H .inner) (S.mark.x u) = 0 := (h.gen u).zero

lemma charted : S.zoom.Charted := h.winds.charted

lemma decodes : S.zoom.Decodes := h.winds.decodes

lemma chart_pole (u : ℝ) : S.zoom.chart (X.cons u focus) = S.mark.x u :=
  h.winds.axial u

lemma basin_pole (u : ℝ) : S.zoom.Basin u (pole S u) :=
  (h.winds.mark_basin u).dir

lemma axis (r u : ℝ) :
    ∃ a < (0 : ℝ), S.zoom.read r u (pole S u) = (0, X.cons a 0) := by
  let b := -(depth S.v r u * (S.frame 0).1.slope)
  let k := (freq (S.mark.z u))⁻¹
  have hb : b < 0 := neg_neg_of_pos (mul_pos (depth_pos ..) (h.winds.valid 0).pos)
  have hk : 0 < k := inv_pos.mpr (h.gen u).freqPos
  refine ⟨k * b, mul_neg_of_pos_of_neg hk hb, ?_⟩
  change S.zoom.read _ _ (Ray.dil k _) = _
  rw [Zoom.read_dil, h.winds.reads_mark]
  exact Prod.ext rfl (by simpa only [smul_zero] using! (X.cons_smul k b (0 : X 2)).symm)

lemma sample_pole (r u t : ℝ) :
    S.zoom.sample r u (pole S u) t = S.zoom.read r u (pole S u) := by
  obtain ⟨a, ha, e⟩ := h.axis r u
  have q := h.winds.axis_sample (r := r) (t := u) (u := t) ha e
  rwa [h.charted.emit_read] at q

lemma label_pole (r u : ℝ) :
    S.zoom.label r u (pole S u) = S.zoom.read r u (pole S u) := by
  obtain ⟨a, ha, e⟩ := h.axis r u
  have q := h.winds.axis_label (r := r) (t := u) ha e
  rwa [h.charted.emit_read] at q

lemma read_fst (r u : ℝ) : (S.zoom.read r u (pole S u)).1 = 0 := by
  obtain ⟨a, -, e⟩ := h.axis r u
  rw [e]

lemma read_neg (r u : ℝ) : (S.zoom.read r u (pole S u)).2 0 < 0 := by
  obtain ⟨a, ha, e⟩ := h.axis r u
  rw [e]
  exact ha

lemma read_mark_sign (a u : ℝ) (V : Phase 3) :
    (fderiv ℝ (S.zoom.read a u) (pole S u) V).1 0 ≤ 0 ↔ 0 ≤ (pole S u).2 ⬝ᵥ V.1 := by
  obtain ⟨b, hb, e⟩ := h.axis a u
  have m := h.charted.sample_taut ((h.genPole u).seg u).flows a V
  simp only [Zoom.sample, flow_self, e, taut] at m
  rw [← m, X.dot_tail, X.cons_zero, X.tail_cons, zero_dotProduct, add_zero,
    ← neg_mul_neg, mul_nonneg_iff_of_pos_left (neg_pos.mpr hb), neg_nonneg]

lemma y_pole (r u : ℝ) : yLabel S.zoom r u (pole S u) = 0 := by
  rw [yLabel, h.label_pole, h.read_fst]
  rfl

end Calm

lemma read_self (Z : Zoom) (u : ℝ) (z : Phase 3) :
    (Z.read u u z).1 = X.tail (Z.unchart (event u z)) - focus := by
  rw [Zoom.read, uncomPhase, depth_self, inv_one, dilPhase_one]
  rfl

lemma read_spatial (Z : Zoom) (r u : ℝ) {p q : Phase 3} (e : p.1 = q.1) :
    (Z.read r u p).1 = (Z.read r u q).1 :=
  (congrArg (fun x => (Z.read r u (x, (0 : X 3))).1) e :)

lemma emit_spatial (Z : Zoom) (r u : ℝ) {p q : Phase 3} (e : p.1 = q.1) :
    (Z.emit r u p).1 = (Z.emit r u q).1 :=
  (congrArg (fun x => (Z.emit r u (x, (0 : X 3))).1) e :)

namespace Calm
variable {S : Station c} (h : Calm S)
include h

lemma read_zero_iff {r u : ℝ} {z : Phase 3} :
    (S.zoom.read r u z).1 = 0 ↔ z.1 = (S.mark.z u).1 := by
  rw [← h.read_fst r u]
  constructor
  · intro e
    have m := emit_spatial S.zoom r u e
    rwa [h.charted.emit_read, h.charted.emit_read] at m
  · exact read_spatial S.zoom r u

lemma emit_zero (r u : ℝ) :
    (S.zoom.emit r u 0).1 = (S.mark.z u).1 :=
  (h.read_zero_iff (r := r)).mp (by rw [h.charted.read_emit]; rfl)

lemma sample_zero_iff {r u t : ℝ} {z : Phase 3} :
    (S.zoom.sample r u z t).1 = 0 ↔
      (flow (S.G .inner) 0 u t z).1 = (S.mark.z t).1 :=
  h.read_zero_iff

lemma y_kernel (r : ℝ) {u : ℝ} {z : Phase 3} (hb : S.zoom.Basin u z) (hx : len z.1 ≤ 1)
    (v : Phase 3) :
    fderiv ℝ (yLabel S.zoom r u) z v = 0 ↔
      v ∈ fast .inner (S.G .inner) (S.H .inner) u z :=
  h.winds.y_kernel r hb hx v

lemma y_vertical (r u : ℝ) {q : X 3}
    (hy : fderiv ℝ (yLabel S.zoom r u) (pole S u) (0, q) = 0) :
    ∃ a : ℝ, q = a • (pole S u).2 := by
  apply (h.genPole u).nonfocal (0, q) _ rfl
  refine ⟨(h.y_kernel r (h.basin_pole u) (h.genPole u).lt.le _).mp hy, ?_⟩
  exact dotProduct_zero _

/-- Angular label detects tangent directions on the unit sky at the pole. -/
lemma y_rank (r u : ℝ) {q : X 3} (hd : (pole S u).2 ⬝ᵥ q = 0)
    (hy : fderiv ℝ (yLabel S.zoom r u) (pole S u) (0, q) = 0) :
    q = 0 := by
  obtain ⟨a, rfl⟩ := h.y_vertical r u hy
  have e : (pole S u).2 ⬝ᵥ (pole S u).2 = 1 := dot_of_mem_shell (h.freq_pole u)
  rw [dotProduct_smul, e, smul_eq_mul, mul_one] at hd
  rw [hd, zero_smul]

end Calm

/-! ### Soft comparison -/

/-- Soft convergence between winds. -/
structure SoftLimit (S : Station c) (T : ℋ (Station c)) : Prop where
  base : Calm S
  winds : Ev T.Winds
  soft : ∀ ε > 0, Ev (Station.soft ε S T)

/-- Anchored soft convergence, at a shift by periods of the reference station. -/
structure Drifts (S : Station c) (T : ℋ (Station c)) (B : ℋ ℝ) : Prop
    extends SoftLimit S T where
  shift : ∃ n : ℋ ℤ, @B = fun [Cur] => (n : ℝ) * S.L

variable {S : Station c} {T : ℋ (Station c)} {B : ℋ ℝ}

lemma Calm.soft (h : Calm S) : SoftLimit S S :=
  ⟨h, Ev.all h.winds, fun _ he => Ev.all ((Station.soft.refl S).mono he.le)⟩

namespace SoftLimit

lemma of_soft {ε : ℋ ℝ} (he : Cv ε 0) (h : Calm S) (ht : Ev T.Winds)
    (hs : Ev (Station.soft ε S T)) : SoftLimit S T := by
  refine ⟨h, ht, fun δ hd => ?_⟩
  evt [hs, he.lt_constC hd] with hs le
  exact hs.mono le.le

variable (d : SoftLimit S T)
include d

lemma calm : Ev (Calm T) := d.winds.mono fun h => ⟨d.base.tiny, h⟩

lemma worlds : Ev (World T.G T.H) := d.calm.mono fun h => h.world

lemma v : Ev (T.v = S.v) := (d.soft _ one_pos).mono fun h => h.v.symm

lemma at_period (n : ℋ ℤ) : Drifts S T (n * S.L) :=
  ⟨d, n, rfl⟩

lemma zero : Drifts S T 0 :=
  ⟨d, 0, by funext; simp⟩

lemma anchor (t : ℋ ℝ) :
    ∃ (B : ℋ ℝ) (u : ℝ), Drifts S T B ∧ Cv (t - B) u := by
  obtain ⟨n, u, hu⟩ := cv_anchor t S.L ⟨S.L, Ev.all ⟨d.base.pos, le_rfl⟩⟩
  exact ⟨_, _, d.at_period n, hu⟩

end SoftLimit

namespace Drifts
variable (d : Drifts S T @B)
include d

lemma neg : Drifts S T (-B) := by
  refine ⟨d.toSoftLimit, ?_⟩
  obtain ⟨n, rfl⟩ := d.shift
  exact ⟨-n, by funext; simp⟩

lemma centered (s : Side) : Drifts S T (center s B) := by
  cases s
  · exact d
  · exact d.neg

lemma follows : Zoom.FollowsZoom T.zoom B S.zoom := by
  obtain ⟨n, rfl⟩ := d.shift
  exact d.base.winds.follows d.winds d.soft n

lemma side3 (s : Side) : Ev (GoodSide 3 s (T.G s)) :=
  d.worlds.mono fun w => w.side3 s

private lemma hessian (s : Side) :
    ∀ ε > (0 : ℝ), Ev (
      (∀ x ∈ tube 1, dist (tape 1 (T.G s) x) (tape 1 (S.G s) x) ≤ ε) ∧
      ∃ w : ℝ → ℝ, Continuous w ∧ (∀ t, 0 ≤ w t) ∧
        (∀ t, (∫ u in t..t + 1, w u) ≤ ε) ∧
        ∀ x ∈ tube 1, dist (tape 2 (T.G s) x) (tape 2 (S.G s) x) ≤ w (x 0)) := by
  intro ε he
  evt [d.soft ε he] with h
  obtain ⟨w, a, b, c', hw⟩ := h.symm.hess
  exact ⟨h.symm.metric s, w, a, b, c', hw.hess s⟩

lemma weak (s : Side) :
    WeakCmp (T.G s) Corr.id B (S.G s) univ := by
  obtain ⟨n, rfl⟩ := d.shift
  exact weak_of_hessian s _ _ _ (d.base.opt.periodic s)
    (d.base.world.side3 s) (d.side3 s) d.base.pos (d.hessian s) n

lemma frost : Frost S.G S.H T.G T.H B :=
  ⟨d.base.world, d.worlds, fun s => ((d.centered s).weak s).toRayCmp⟩

lemma freezes (s : Side) : Freezes 0 s (T.G s) Corr.id := by
  refine ⟨d.worlds.mono (fun w => w.side s), Ev.all (Corr.regular_id 2), fun t => ?_⟩
  obtain ⟨A, u, d', ht⟩ := d.anchor t
  exact ⟨A, ⟨u, ht⟩, _, _, d.base.world.attractor s, (d'.weak s).mono (subset_univ _)⟩

variable {r t u : ℋ ℝ} {r₀ t₀ u₀ : ℝ} {z : ℋ (Phase 3)} {z₀ : Phase 3}

lemma flow_jet (s : Side) (hu : Cv (u - B) u₀) (hz : Cv z z₀)
    (ht : Cv (t - B) t₀) (hn : z₀.2 ≠ 0)
    (hs : Ev (Segment (T.G s) u t z (tube 1))) :
    CvJet 1 (fun p => flow (T.G s) 0 p.1 p.2.1 p.2.2) (u, t, z)
      (fun p => flow (S.G s) 0 p.1 p.2.1 p.2.2) (u₀, t₀, z₀) := by
  obtain ⟨n, rfl⟩ := d.shift
  exact flow_of_hessian s _ _ _ (d.base.opt.periodic s) (d.base.world.side3 s)
    (d.side3 s) d.base.pos (d.hessian s) n hu ht hz hn hs

lemma metric (s : Side) : MetCmp 1 (T.G s) B (S.G s) := by
  obtain ⟨n, rfl⟩ := d.shift
  exact metric_of_hessian s _ _ _ (d.base.opt.periodic s) (d.base.world.side3 s)
    (d.side3 s) d.base.pos (d.hessian s) n

section Zoom
variable (hr : Cv (r - B) r₀) (hu : Cv (u - B) u₀) (hz : Cv z z₀)
include hu hz

lemma basin (hx : len z₀.1 < 1) (hb : S.zoom.Basin u₀ z₀) :
    Ev (T.zoom.Basin u z) :=
  d.follows.basin hu hz hx hb

include hr

lemma read :
    CvJet 1 (fun p => T.zoom.read p.1 p.2.1 p.2.2) (r, u, z)
      (fun p => S.zoom.read p.1 p.2.1 p.2.2) (r₀, u₀, z₀) :=
  d.follows.read (hr.pairC (hu.pairC hz))

lemma emit :
    CvJet 1 (fun p => T.zoom.emit p.1 p.2.1 p.2.2) (r, u, z)
      (fun p => S.zoom.emit p.1 p.2.1 p.2.2) (r₀, u₀, z₀) :=
  d.follows.emit (hr.pairC (hu.pairC hz))

lemma label (hx : len z₀.1 < 1) (hb : S.zoom.Basin u₀ z₀) :
    CvJet 1 (fun p => T.zoom.label p.1 p.2.1 p.2.2) (r, u, z)
      (fun p => S.zoom.label p.1 p.2.1 p.2.2) (r₀, u₀, z₀) :=
  d.follows.label (hr.pairC (hu.pairC hz)) hx hb

lemma tail (ht : Follows (t - B) atBot) (hx : len z₀.1 < 1) (hb : S.zoom.Basin u₀ z₀) :
    CvJet 1 (fun p => T.zoom.sample p.1 p.2.1 p.2.2 t) (r, u, z)
      (fun p => S.zoom.label p.1 p.2.1 p.2.2) (r₀, u₀, z₀) :=
  d.follows.tail (hr.pairC (hu.pairC hz)) ht hx hb

lemma sample (ht : Cv (t - B) t₀) (hn : z₀.2 ≠ 0)
    (hs : Ev (Segment (T.G .inner) u t z (tube 1))) :
    CvJet 1 (fun p => T.zoom.sample p.1 p.2.1 p.2.2 t) (r, u, z)
      (fun p => S.zoom.sample p.1 p.2.1 p.2.2 t₀) (r₀, u₀, z₀) := by
  have f := d.flow_jet .inner hu hz ht hn hs
  have g := d.read hr ht f.val
  have i := CvD.id (r, u, z) (r₀, u₀, z₀)
  have j := i.snd.fst.pair ((CvD.const t t₀).pair i.snd.snd)
  have k := i.fst.pair ((CvD.const t t₀).pair (j.post f.toCvD))
  exact ((k.post g.toCvD).jet g.val :)

lemma y (hx : len z₀.1 < 1) (hb : S.zoom.Basin u₀ z₀) :
    CvJet 1 (fun p => yLabel T.zoom p.1 p.2.1 p.2.2) (r, u, z)
      (fun p => yLabel S.zoom p.1 p.2.1 p.2.2) (r₀, u₀, z₀) :=
  ((d.label hr hu hz hx hb).fst.clm (X.tailL 2) :)

end Zoom

section Mark
variable (hu : Cv (u - B) u₀)
include hu

lemma mark_pos :
    CvJet 1 (fun a => (T.mark.z a).1) u (fun a => (S.mark.z a).1) u₀ := by
  have m := (d.emit hu hu (Cv.constC 0)).right.left.fst
  apply m.congr
  · evt [d.calm] with ht
    exact Eventually.of_forall fun a => (ht.emit_zero _ a).symm
  · exact Eventually.of_forall fun a => (d.base.emit_zero _ a).symm

lemma periodic {E : Type*} [TopologicalSpace E] {f : ℝ → E}
    (hp : Function.Periodic f S.L) (hc : ContinuousAt f u₀) :
    Cv (f u) (f u₀) := by
  apply (hu.post hc).congr_ev
  obtain ⟨n, rfl⟩ := d.shift
  evt []
  exact (hp.int_mul n).sub_eq u

lemma mark_base : Cv (S.mark.z u) (S.mark.z u₀) :=
  d.periodic hu d.base.mark_period d.base.mark_cont.continuousAt

lemma pole_base : Cv (pole S u) (pole S u₀) :=
  (d.mark_base hu).dirC (d.base.gen _).snd

lemma pole_cv : Cv (pole T u) (pole S u₀) := by
  change Cv (dir (T.mark.z u)) (dir (S.mark.z u₀))
  rw [← (d.base.gen _).lift]
  exact (d.frost.cv_lift .inner hu (d.mark_pos hu).val (d.base.gen _).fst).congr_ev
    (d.calm.mono fun ht => (ht.gen _).lift)

lemma miss {p : ℋ (X 3)} {p₀ : X 3} (hp : Cv p p₀) :
    Cv (Lanes.miss S u p) (Lanes.miss S u₀ p₀) :=
  hp.distC (d.pole_base hu).sndC

lemma offset {x : ℋ (X 3)} {x₀ : X 3} (hx : Cv x x₀) :
    Cv (Lanes.offset S u x) (Lanes.offset S u₀ x₀) :=
  hx.distC (d.mark_base hu).fstC

end Mark

lemma velocity (s : Side) (hu : Cv (u - B) u₀) (hz : Cv z z₀)
    (hx : Ev (len z.1 ≤ 1)) (hn : z₀.2 ≠ 0) :
    CvJet 1 (fun p => (rhs (T.G s) 0 p.1 p.2).1) (u, z)
      (fun p => (rhs (S.G s) 0 p.1 p.2).1) (u₀, z₀) := by
  have hx₀ := hz.fstC.lenC.leC cv_const hx
  have g₀ : Ray.Good (S.G s) 0 u₀ z₀ := good_null.mpr
    ⟨(d.base.world.side2 s).good _ hx₀, hn⟩
  have m := d.metric s hu hz.fstC hx
  have i := CvD.id (u, z) (u₀, z₀)
  have j := (i.fst.pair i.snd.fst).map (X.consEquiv 3).toContinuousLinearEquiv.toContinuousLinearMap
  have k := (j.post m.toCvD).jet m.val
  have a := k.prodMk ((CvJet.const (Cv.constC (0 : ℝ))).prodMk (i.snd.snd.jet hz.sndC))
  have e := speed_reg g₀.metric.eventually_temporal.self_of_nhds g₀.rad
  have b := a.smooth (e.of_le (WithTop.coe_le_coe.mpr le_top))
  apply b.congr
  · evt [d.worlds, hx, hz.sndC.neC hn] with w hx hn
    have g : Ray.Good (T.G s) 0 u z :=
      good_null.mpr ⟨(w.side2 s).good _ hx, hn⟩
    exact g.eventually.mono fun _ h => h.rhs_fst
  · exact g₀.eventually.mono fun _ h => h.rhs_fst

end Drifts

/-! ### Short-time estimates -/

lemma cv_mvt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u t B c : ℋ ℝ} {a d : ℝ} {f : ℋ (ℝ → E)} {v : E}
    (hu : Cv (u - B) a) (ht : Cv (t - B) a) (hc : Cv (c * (t - u)) d)
    (h : ∀ r : ℋ ℝ, Cv (r - B) a →
      ∃ w : ℋ E, Ev (HasDerivAt f w r) ∧ Cv w v) :
    Cv (c • (f t - f u)) (d • v) := by
  let g : ℋ (ℝ → E) := fun r => f (r + B)
  have hd (r : ℋ ℝ) (hr : Cv r a) :
      Ev (DifferentiableAt ℝ g r) ∧
      Cv (fderiv ℝ g r) (ContinuousLinearMap.toSpanSingleton ℝ v) := by
    obtain ⟨w, hw, cv⟩ := h (r + B) (by simpa only [add_sub_cancel_right])
    refine ⟨hw.mono fun m => (m.comp_add_const _ _).differentiableAt, ?_⟩
    have k := cv.post (ContinuousLinearMap.toSpanSingletonLIE ℝ E).continuous.continuousAt
    exact k.congr_ev (hw.mono fun m => (m.comp_add_const _ _).hasFDerivAt.fderiv.symm)
  have cm : Cv (c • ((t - B) - (u - B))) d := by simpa only [sub_sub_sub_cancel_right] using! hc
  have m := cv_secant hd hu ht cm
  simpa only [g, sub_add_cancel] using! m

private lemma rhs_diff {g : GField} {u : ℝ} {z : Phase 3} (h : Ray.Good g 0 u z) :
    DifferentiableAt ℝ (rhs g 0 u) z :=
  ((h.reg_rhs.differentiableAt (by decide)).comp _
    (hasFDerivAt_prodMk_right u z).differentiableAt :)

namespace Drifts
variable {u t : ℋ ℝ} {u₀ : ℝ} {z : ℋ (Phase 3)} {z₀ : Phase 3} (d : Drifts S T B)
  (hu : Cv (u - B) u₀) (ht : Cv (t - B) u₀) (hz : Cv z z₀)
  (hx : len z₀.1 < 1) (hn : z₀.2 ≠ 0)
include d hu ht hz hx hn

lemma local_seg : Ev (Segment (T.G .inner) u t z (tube 1)) :=
  d.frost.small_ev .inner hu hz ht rfl hx hn

lemma local_flow :
    CvJet 1 (flow (T.G .inner) 0 u t) z id z₀ := by
  have m := (d.flow_jet .inner hu hz ht hn (d.local_seg hu ht hz hx hn)).right.right
  simpa only [flow_self] using! m

lemma local_vel :
    CvJet 1 (fun p => (rhs (T.G .inner) 0 t (flow (T.G .inner) 0 u t p)).1) z
      (fun p => (rhs (S.G .inner) 0 u₀ p).1) z₀ := by
  have f := d.local_flow hu ht hz hx hn
  have hr := d.velocity .inner ht f.val (f.val.fstC.lenC.lt_constC hx |>.mono fun h => h.le) hn
  exact hr.right.comp f

variable {k : ℋ ℝ} {δ : ℝ}

/-- Short-time position displacement in any scale. -/
lemma step (hk : Cv (k * (t - u)) δ) :
    Cv (k • ((flow (T.G .inner) 0 u t z).1 - z.1))
      (δ • (rhs (S.G .inner) 0 u₀ z₀).1) := by
  let f : ℋ (ℝ → X 3) := fun r => (flow (T.G .inner) 0 u r z).1
  refine (cv_mvt (f := f) hu ht hk ?_).congr_ev (by evt []; simp only [f, flow_self])
  intro r hr
  refine ⟨_, ?_, (d.local_vel hu hr hz hx hn).val⟩
  evt [d.local_seg hu hr hz hx hn] with hs
  exact hs.flows.hasDerivAt.fst

/-- Difference of short-time position displacements. -/
lemma step_pair (hk : Cv (k * (t - u)) δ)
    {w : ℋ (Phase 3)} {a : ℋ ℝ} {v : Phase 3}
    (hw : Cv w z₀) (hv : Cv (a • (z - w)) v) :
    Cv (k • a • (((flow (T.G .inner) 0 u t z).1 - (flow (T.G .inner) 0 u t w).1) - (z.1 - w.1)))
      (δ • fderiv ℝ (fun p => (rhs (S.G .inner) 0 u₀ p).1) z₀ v) := by
  let f : ℋ (ℝ → X 3) := fun r =>
    a • ((flow (T.G .inner) 0 u r z).1 - (flow (T.G .inner) 0 u r w).1)
  refine (cv_mvt (f := f) hu ht hk ?_).congr_ev (by evt []; simp only [f, flow_self, ← smul_sub])
  intro r hr
  have cv := CvJet.secant (fun _ h => d.local_vel hu hr h hx hn) hw hz hv
  refine ⟨_, ?_, cv⟩
  evt [d.local_seg hu hr hz hx hn, d.local_seg hu hr hw hx hn] with p q
  exact (HasDerivAt.sub p.flows.hasDerivAt.fst q.flows.hasDerivAt.fst).const_smul a

omit d hu ht hz hx hn in
private lemma var_deriv {g : GField} {a b : ℝ} {p : Phase 3}
    (hs : Segment g a b p (tube 1)) (v : Phase 3) :
    HasDerivAt (fun r => (fderiv ℝ (flow g 0 a r) p v).1)
      (fderiv ℝ (fun q => (rhs g 0 b (flow g 0 a b q)).1) p v) b := by
  have e := ((rhs_diff hs.flows.good).hasFDerivAt.comp p
    hs.flows.differentiableAt.hasFDerivAt).fst.fderiv
  dsimp only [Function.comp_apply] at e
  rw [e]
  exact (hs.flows.deriv_fderiv_apply v).fst

/-- Short-time change of a position variation. -/
lemma step_var (hk : Cv (k * (t - u)) δ)
    {w : ℋ (Phase 3)} {v : Phase 3} (hw : Cv w v) :
    Cv (k • ((fderiv ℝ (flow (T.G .inner) 0 u t) z w).1 - w.1))
      (δ • fderiv ℝ (fun p => (rhs (S.G .inner) 0 u₀ p).1) z₀ v) := by
  let f : ℋ (ℝ → X 3) := fun r => (fderiv ℝ (flow (T.G .inner) 0 u r) z w).1
  refine (cv_mvt (f := f) hu ht hk ?_).congr_ev ?_
  · intro r hr
    refine ⟨_, ?_, (d.local_vel hu hr hz hx hn).toCvD.apply hw⟩
    evt [d.local_seg hu hr hz hx hn] with hs
    exact var_deriv hs w
  · evt []
    dsimp only [f]
    rw [show flow (T.G .inner) 0 u u = id from funext fun _ => flow_self, fderiv_id]
    rfl

end Drifts

/-! ### Sky calculations -/

/-- Spatial null velocity in Eulerian coordinates. -/
abbrev heading (g : GField) (u : ℝ) (z : Phase 3) := (rhs g 0 u z).1

section Heading
variable {g : GField} {u : ℝ} {z : Phase 3}

lemma heading_dir (hn : z.2 ≠ 0) :
    heading g u (dir z) = heading g u z := by
  rw [heading, dir, rhs_dil g (inv_pos.mpr (freq_pos.mpr hn))]
  rfl

variable {x p q : X 3} (hg : GoodAt 2 g (X.cons u x))
include hg

private lemma heading_eq (hp : p ≠ 0) :
    heading g u (x, p) = speed (g (X.cons u x)) 0 p :=
  (show Ray.Good g 0 u (x, p) from good_null.mpr ⟨hg, hp⟩).rhs_fst

lemma heading_angle (hp : len p = 1) (hq : len q = 1) (he : p ≠ q) :
    0 < p ⬝ᵥ (heading g u (x, p) - heading g u (x, q)) := by
  have m := hg.eventually_temporal.self_of_nhds
  obtain ⟨C, hC, e⟩ := ham_gap 3 (temporalSize (g (X.cons u x)))
  have pn := ne_zero_of_mem_shell hp
  have qn := ne_zero_of_mem_shell hq
  have l := (e _ m le_rfl p q hp hq).1
  rw [speed_is_gradient m ((radicand_zero_pos m).mpr qn), dotProduct_comm] at l
  rw [heading_eq hg pn, heading_eq hg qn, dotProduct_sub,
    dot_speed m ((radicand_zero_pos m).mpr pn), mul_zero, sub_zero]
  exact (mul_pos (inv_pos.mpr hC) (pow_pos (dist_pos.mpr he) _)).trans_le l

lemma heading_strict (hp : p ≠ 0) (hq : q ≠ 0) (he : ang p ≠ ang q) :
    0 < p ⬝ᵥ (heading g u (x, p) - heading g u (x, q)) := by
  have k := mul_pos (len_pos.mpr hp) (heading_angle hg (len_ang hp) (len_ang hq) he)
  rw [← smul_eq_mul, ← smul_dotProduct, len_smul_ang] at k
  rw [← heading_dir (z := (x, p)) hp, ← heading_dir (z := (x, q)) hq]
  exact k

private lemma steer_eq (hp : p ≠ 0) (v : X 3) :
    fderiv ℝ (heading g u) (x, p) (0, v) =
      fderiv ℝ (speed (g (X.cons u x)) 0) p v := by
  have h : Ray.Good g 0 u (x, p) := good_null.mpr ⟨hg, hp⟩
  have hd : DifferentiableAt ℝ (heading g u) (x, p) := (rhs_diff h).fst
  have e : ((heading g u) ∘ (fun y => (x, y))) =ᶠ[𝓝 p] speed (g (X.cons u x)) 0 :=
    (eventually_ne_nhds hp).mono fun _ hy => heading_eq hg hy
  rw [← e.fderiv_eq, (hd.hasFDerivAt.comp p (hasFDerivAt_prodMk_right x p)).fderiv]
  rfl

lemma steer_tangent (hp : p ≠ 0) (v : X 3) :
    p ⬝ᵥ fderiv ℝ (heading g u) (x, p) (0, v) = 0 := by
  have m := hg.eventually_temporal.self_of_nhds
  have h := (radicand_zero_pos m).mpr hp
  rw [steer_eq hg hp, fderiv_speed m h, dotProduct_smul, dotProduct_sub,
    dotProduct_smul, ← Mat.bil_eq_dot, ← Mat.bil_eq_dot]
  simp only [radicand, add_zero] at h ⊢
  rw [smul_eq_mul, smul_eq_mul, div_mul_cancel₀ _ h.ne', sub_self, mul_zero]

lemma steer_ne (hp : p ≠ 0) {v : X 3} (hd : p ⬝ᵥ v = 0) (hv : v ≠ 0) :
    fderiv ℝ (heading g u) (x, p) (0, v) ≠ 0 := by
  rw [steer_eq hg hp]
  have hn (a : ℝ) : v ≠ a • p := by
    rintro rfl
    rw [dotProduct_smul, smul_eq_mul, ← len_sq_dot] at hd
    have ha := (mul_eq_zero.mp hd).resolve_right (pow_ne_zero _ (len_pos.mpr hp).ne')
    rw [ha, zero_smul] at hv
    exact hv rfl
  intro e
  have h := speed_pos hg.eventually_temporal.self_of_nhds hp hn
  rw [e, dotProduct_zero] at h
  exact h.false

end Heading

section Sky
variable {g : GField} {u t : ℝ} {z : Phase 3}

/-- Criterion for full vertical projection in terms of perpendicular inputs. -/
lemma vert_iff (hf : Flows g 0 u t z) :
    Projects 2 (prop g u t z vertPlane) ↔
      ∀ v : X 3, z.2 ⬝ᵥ v = 0 →
      (fderiv ℝ (flow g 0 u t) z (0, v)).1 = 0 → v = 0 := by
  rw [vert_projects_iff hf]
  have i := hasFDerivAt_prodMk_right (𝕜 := ℝ) z.1 z.2
  have m := (hf.differentiableAt.hasFDerivAt.comp z.2 i).fst.fderiv
  dsimp only [Function.comp_apply] at m
  rw [SkyRank, m]
  rfl

end Sky

/-- Secant directions on the unit sky have tangential limits. -/
lemma sky_tangent {n : ℕ} {x y : ℋ (X n)} {x₀ v : X n} {a : ℋ ℝ}
    (hx : Cv x x₀) (hy : Cv y x₀) (mx : Ev (len x = 1)) (my : Ev (len y = 1))
    (hv : Cv (a • (x - y)) v) :
    x₀ ⬝ᵥ v = 0 := by
  have e : (x₀ + x₀) ⬝ᵥ v = 0 := by
    apply ((hx.addC hy).dotC hv).eq_constC
    evt [mx, my]
    rw [dotProduct_smul, add_dotProduct, dotProduct_sub, dotProduct_sub,
      ← len_sq_dot, ← len_sq_dot y, mx, my, dotProduct_comm y x]
    rw [sub_add_sub_cancel, sub_self, smul_zero]
  rwa [add_dotProduct, add_self_eq_zero] at e

lemma exists_cv_unit {n : ℕ} {p : ℋ (X n)} (hp : Ev (len p = 1)) :
    ∃ p₀, len p₀ = 1 ∧ Cv p p₀ :=
  exists_cv_mem (isCompact_shell n) hp

lemma exists_cv_sky {n : ℕ} {x y : ℋ (X n)} {x₀ : X n}
    (hx : Cv x x₀) (hy : Cv y x₀) (mx : Ev (len x = 1)) (my : Ev (len y = 1))
    (hn : Ev (x ≠ y)) :
    ∃ v, v ≠ 0 ∧ x₀ ⬝ᵥ v = 0 ∧ Cv ((dist x y)⁻¹ • (x - y)) v := by
  have m : Ev (x - y ≠ 0) := hn.mono fun h => sub_ne_zero.mpr h
  obtain ⟨v, hv, cv⟩ := exists_cv_norm m
  exact ⟨_, hv, sky_tangent hx hy mx my cv, by simpa only [dist_eq_norm]⟩

lemma ev_vert {g : ℋ GField} {u t : ℋ ℝ} {z : ℋ (Phase 3)} {p₀ : X 3}
    (hf : Ev (Flows g 0 u t z)) (hz : Cv z.2 p₀)
    (h : ∀ {v : ℋ (X 3)} {v₀ : X 3}, Cv v v₀ → p₀ ⬝ᵥ v₀ = 0 →
      Ev ((fderiv ℝ (flow g 0 u t) z (0, v)).1 = 0) → v₀ = 0) :
    Ev (Projects 2 (prop g u t z vertPlane)) := by
  suffices Ev (∀ v : X 3, z.2 ⬝ᵥ v = 0 →
      (fderiv ℝ (flow g 0 u t) z (0, v)).1 = 0 → v = 0) by
    evt [hf, this]
    exact (vert_iff hf).mpr this
  rw [Ev.forall_iff]
  intro v
  rw [Ev.imp_iff, Ev.imp_iff]
  intro hd hk
  by_contra hn
  obtain ⟨v₀, ne, cv⟩ := exists_cv_norm (Ev.not_iff.mpr hn)
  apply ne (h cv _ _)
  · apply (hz.dotC cv).eq_constC
    evt [hd]
    rw [dotProduct_smul, hd, smul_zero]
  · evt [hk]
    have e : ((0 : X 3), ‖v‖⁻¹ • v) = ‖v‖⁻¹ • ((0 : X 3), v) :=
      Prod.ext (smul_zero _).symm rfl
    rw [e, map_smul, Prod.smul_fst, hk, smul_zero]

lemma cv_inv_span {t u : ℋ ℝ} (he : Ev (t ≠ u)) : Cv ((t - u)⁻¹ * (t - u)) 1 :=
  cv_const.congr_ev (he.mono fun h => (inv_mul_cancel₀ (sub_ne_zero.mpr h)).symm)
/-! ### Short-time separation and front tests -/

namespace Drifts
variable {u t : ℋ ℝ} {u₀ : ℝ} {z : ℋ (Phase 3)} {z₀ : Phase 3}

/-- Persistence of vertical rank, short time. -/
lemma local_vert (d : Drifts S T B) (hu : Cv (u - B) u₀) (ht : Cv (t - B) u₀)
    (hz : Cv z z₀) (hx : len z₀.1 < 1) (hn : z₀.2 ≠ 0) (he : Ev (t ≠ u)) :
    Ev (Projects 2 (prop (T.G .inner) u t z vertPlane)) := by
  have hf : Ev (Flows (T.G .inner) 0 u t z) :=
    (d.local_seg hu ht hz hx hn).mono fun h => h.flows
  apply ev_vert hf hz.sndC
  intro v v₀ cv hd hk
  by_contra ne
  have m := d.step_var hu ht hz hx hn (cv_inv_span he) ((Cv.constC (0 : X 3)).pairC cv)
  rw [one_smul] at m
  have hg := (d.base.world.side2 .inner).good (event u₀ z₀) hx.le
  apply steer_ne hg hn hd ne
  apply m.eq_constC
  evt [hk]
  rw [hk, sub_self, smul_zero]

section
variable (d : Drifts S T B) (hu : Cv (u - B) u₀)
  (hz : Cv z z₀) (hx : len z₀.1 < 1) (hn : z₀.2 ≠ 0)
include d hu hz hx hn
open Tune

omit d hu hz hx hn in
private lemma entry_cv {x : ℋ (Mat 4)} {x₀ : Mat 4} (h : Cv x x₀) (i j : Fin 4) :
    Cv (x i j) (x₀ i j) :=
  (h.post (continuous_apply i).continuousAt).coordC j

-- Compare the analogous front continuity calculation in Third (here
-- the inputs are drifting; we work from soft estimates).

lemma front_seed :
    Cv (frontSeed (T.G .inner) u z) (frontSeed (S.G .inner) u₀ z₀) := by
  have m := ((d.base.world.side2 .inner).good (event u₀ z₀) hx.le).eventually_temporal.self_of_nhds
  have cv := d.metric .inner hu hz.fstC (hz.fstC.lenC.lt_constC hx |>.mono fun h => h.le)
  have p := (cv.val.pairC ((Cv.constC 0).pairC hz.sndC)).post
    (cov_reg m ((radicand_zero_pos m).mpr hn)).continuousAt
  have inv := cv.val.post (Mat.continuousAt_inv m.lorentz.det)
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  unfold frontSeed
  apply tendsto_finsetSum
  intro k _
  apply (p.coordC k).mul
  unfold christ
  apply tendsto_finsetSum
  intro l _
  let e := fun (a b c : Fin 4) => entry_cv (cv.cv [a] (by simp)) b c
  exact ((entry_cv inv k l).mulC (((e _ _ _).addC (e _ _ _)).subC (e _ _ _))).div_const _

lemma local_front (ht : Cv (t - B) u₀) :
    Ev ((frontD (T.G .inner) u z t (frontSeed (T.G .inner) u z)).det ≠ 0) := by
  have m : Cv (frontD (T.G .inner) u z t (frontSeed (T.G .inner) u z)) (Mat.one 3) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    have c : Continuous (fun p : Mat 3 => p.tp j) :=
      continuous_pi fun k => (continuous_apply j).comp (continuous_apply k)
    have v := (Cv.constC (Pi.single j (1 : ℝ) : X 3)).pairC
      ((d.front_seed hu hz hx hn).post c.continuousAt)
    have m := (d.local_flow hu ht hz hx hn).toCvD.apply v
    rw [fderiv_id] at m
    rw [show Mat.one 3 i j = (Pi.single j 1 : X 3) i by
      simp only [Mat.one, Pi.single_apply]]
    exact m.fstC.coordC i
  exact (m.post Mat.continuous_det.continuousAt).neC (by rw [Mat.det_one]; exact one_ne_zero)

end

section
variable (d : Drifts S T B) (hu : Cv (u - B) u₀) (ht : Cv (t - B) u₀)
  {x p q : ℋ (X 3)} {x₀ : X 3}
  (hx : Cv x x₀) (hr : len x₀ < 1)
  (hp : Ev (len p = 1)) (hq : Ev (len q = 1))
include d hu ht hx hr hp hq

/-- Initial separation of distinct sky points, even after dividing by the
elapsed time and input distance. If limiting momenta coincide, use first-order
variation of velocity on the sky. Otherwise use distinct limiting velocities. -/
lemma local_sky_dir (hv : Ev (t ≠ u)) (hne : Ev (p ≠ q)) :
    ∃ v : X 3, v ≠ 0 ∧ Cv ((t - u)⁻¹ • (dist p q)⁻¹ •
      ((flow (T.G .inner) 0 u t (x, p)).1 - (flow (T.G .inner) 0 u t (x, q)).1)) v := by
  obtain ⟨p₀, pm, pc⟩ := exists_cv_unit hp
  obtain ⟨q₀, qm, qc⟩ := exists_cv_unit hq
  have hk := cv_inv_span hv
  have pn := ne_zero_of_mem_shell pm
  have qn := ne_zero_of_mem_shell qm
  have hg := (d.base.world.side2 .inner).good (X.cons u₀ x₀) hr.le
  by_cases h : p₀ = q₀
  · subst q₀
    obtain ⟨v, n, hd, cv⟩ := exists_cv_sky pc qc hp hq hne
    have m : Cv ((dist p q)⁻¹ • ((x, p) - (x, q))) (0, v) := by
      apply ((Cv.constC (0 : X 3)).pairC cv).congr_ev
      evt []
      rw [Prod.mk_sub_mk, sub_self, Prod.smul_mk, smul_zero]
    refine ⟨_, steer_ne hg pn hd n, ?_⟩
    have e := d.step_pair hu ht (hx.pairC pc) hr pn hk (hx.pairC qc) m
    simpa only [one_smul, sub_self, sub_zero] using! e
  · have f := d.step hu ht (hx.pairC pc) hr pn hk
    have k := d.step hu ht (hx.pairC qc) hr qn hk
    have e := f.subC k
    rw [one_smul, one_smul] at e
    have hn : heading (S.G .inner) u₀ (x₀, p₀) - heading (S.G .inner) u₀ (x₀, q₀) ≠ 0 := by
      intro hh
      have l := heading_angle hg pm qm h
      rw [hh, dotProduct_zero] at l
      exact l.false
    have dn := (dist_pos.mpr h).ne'
    refine ⟨_, smul_ne_zero (inv_ne_zero dn) hn, ?_⟩
    apply (((pc.distC qc).invC dn).smulC e).congr_ev
    evt []
    rw [← smul_sub, sub_sub_sub_cancel_right, smul_comm]

lemma local_sky {ε : ℋ ℝ} (he : Cv ε 0) (he' : Ev (0 < ε)) :
    Ev (|t - u| * dist p q ≤ ε⁻¹ *
      dist (flow (T.G .inner) 0 u t (x, p)).1 (flow (T.G .inner) 0 u t (x, q)).1) := by
  by_cases hv : Ev (t = u)
  · evt [hv, he'] with hv he
    rw [hv, sub_self, abs_zero, zero_mul]
    exact mul_nonneg (inv_nonneg.mpr he.le) dist_nonneg
  by_cases hpq : Ev (p = q)
  · evt [hpq]
    rw [hpq, dist_self, dist_self, mul_zero, mul_zero]
  have hv' : Ev (t ≠ u) := Ev.not_iff.mpr hv
  have hpq' : Ev (p ≠ q) := Ev.not_iff.mpr hpq
  obtain ⟨v, hn, h⟩ := d.local_sky_dir hu ht hx hr hp hq hv' hpq'
  evt [he.ltC h.normC (norm_pos_iff.mpr hn), he', hv', hpq'] with hl he hv hpq
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv,
    abs_of_nonneg (inv_nonneg.mpr dist_nonneg), ← dist_eq_norm] at hl
  have hp := dist_pos.mpr hpq
  have ht := abs_pos.mpr (sub_ne_zero.mpr hv)
  rw [le_inv_mul_iff₀ he]
  rw [lt_inv_mul_iff₀ ht, lt_inv_mul_iff₀ hp] at hl
  simpa only [mul_comm, mul_assoc, mul_left_comm] using hl.le

end
end Drifts

open Tune

/-- Uniform short time tests in a single statement, intended with positive margin `e`. -/
@[expose] def Early (S : Station c) (e : ℝ) : Prop :=
  ∀ (u t : ℝ), |t - u| ≤ e → ∀ (x p : X 3), len x ≤ 0.4 → len p = 1 →
    Segment (S.G .inner) u t (x, p) (tube 1) ∧
    (frontD (S.G .inner) u (x, p) t (frontSeed (S.G .inner) u (x, p))).det ≠ 0 ∧
    (t ≠ u → Projects 2 (prop (S.G .inner) u t (x, p) vertPlane)) ∧
    ∀ q, len q = 1 →
      |t - u| * dist p q ≤ e⁻¹ *
        dist (flow (S.G .inner) 0 u t (x, p)).1 (flow (S.G .inner) 0 u t (x, q)).1

lemma Early.short {e : ℝ} (h : Early S e) {d : Design}
    (ht : d.τ ≤ e) (hb : e⁻¹ ≤ d.B) : Short (S.G .inner) d where
  good u t hv z hx hz := by
    have m := h u t (hv.trans ht) _ _ hx hz
    exact ⟨m.1, m.2.1⟩
  sky u t hv x p q hx hp hq :=
    (h u t (hv.trans ht) x p hx hp).2.2.2 q hq |>.trans
      (mul_le_mul_of_nonneg_right hb dist_nonneg)

lemma SoftLimit.early (s : SoftLimit S T)
    {ε : ℋ ℝ} (he : Cv ε 0) (he' : Ev (0 < ε)) :
    Ev (Early T ε) := by
  simp only [Early, Ev.forall_iff, Ev.imp_iff]
  intro u t hv x p hx hp
  obtain ⟨B, a, d, hu⟩ := s.anchor u
  have ht : Cv (t - B) a := by
    apply hu.nearC
    simp only [sub_sub_sub_cancel_right]
    exact squeeze_zero_norm' hv he
  obtain ⟨x₀, hx₀, cx⟩ := exists_cv_mem (ball_compact 0.4) hx
  obtain ⟨p₀, hp₀, cp⟩ := exists_cv_unit hp
  have cz := cx.pairC cp
  have hr : len x₀ < 1 := lt_of_le_of_lt hx₀ (by norm_num)
  have hn := ne_zero_of_mem_shell hp₀
  rw [Ev.and_iff, Ev.and_iff, Ev.and_iff]
  exact ⟨d.local_seg hu ht cz hr hn, d.local_front hu cz hr hn ht,
    Ev.imp_iff.mpr (d.local_vert hu ht cz hr hn),
    Ev.forall_iff.mpr fun _ => Ev.imp_iff.mpr fun hq => d.local_sky hu ht cx hr hp hq he he'⟩

lemma exists_small {P : ℝ → Prop} (h : ∀ ε : ℋ ℝ, Cv ε 0 → Ev (0 < ε) → Ev (P ε)) :
    ∃ ε : ℝ, 0 < ε ∧ P ε := by
  have k : ∀ᶠ ε in 𝓝[>] (0 : ℝ), P ε :=
    eventually_of_follows fun ε f =>
      h ε (f.mono_right nhdsWithin_le_nhds) (f.ev self_mem_nhdsWithin)
  have p : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  exact (p.and k).exists

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage
