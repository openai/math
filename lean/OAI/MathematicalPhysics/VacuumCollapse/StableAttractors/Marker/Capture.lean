module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundryRoomy
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondKernelReading
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Marker.Echo
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondSoft
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailDeck
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailHistory
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CAt
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.BasicReal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.ChartAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.Contact
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.Jump
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Foundry.Interior
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Marker.Axis
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondSoftAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.CuspAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Conductor.Flux
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.PoseAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.VelocityAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondSourceWeight
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.SecondTailLinPull
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailSmoothAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailUpgrade
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthMarkAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPullEq
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdWedgeCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.ThirdWedgeGoodWinds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.ThirdWedgeWindHorizon
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.PolyRel.WaveEinsteinPolyTools
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate

/-!
# Capturing the marker pattern

Connects the local test of [V] J5 (`Marker.Echo`, etc.) to actual
stations and variations in the augmented system. Public surface:

* `Capture`: station variation satisfying tail bounds on a deck,
  with marker accessible on the patch.
* `Capture.rate`: obstruction to being a homothety (lab frame).
  Also `lab_action` for transferring an aligned homothety to lab.
* `Dark`: lab metric variation vanishes on marker echoes.
  Special case of a lab homothety; gives more by `pose_test`
  and `angle_test`.
* `marker`: plant a marker accessible at any station in a soft
  neighborhood using that marker. The echoes are safely inside
  the horizon, and have an extra clearance for Foundry detectors.

To recover the marker pattern from tail regularity, construct
a one-parameter presentation of the echo germ: exact cusp,
with metric argument (axis restriction) and slots varied linearly;
also vary amplitude, remainder, charts. All these ingredients are
then smooth (for remainder: smooth at samples, also with enough
bounded derivatives). This presentation matches the actual
variation because the variation of the cusp only sees the metric
value along the posed axis. Thus we can run `Stamped.signature`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Marker

open scoped Accelerate

noncomputable section
open StableAttractors.Extensions

set_option autoImplicit false

section
open scoped Est

open Set _root_.Filter Topology Cyl

variable {c : Source.Config}

open Aug Source ER
open Wedge (Drum)

@[expose] public section

/-- Profiling variation: the message itself times n (`n = 1` for the detector). -/
def send (s : Station c) (n : ℝ) : Feed ℝ :=
  Feed.ofProfile (n • s.profile)

def τ (s : Station c) (t : ℝ) : ℋ ℝ := t - Cur.n * s.L

/-- Sample at the patch parameter x; converges to the pole (`lamp_cv`). -/
def lamp (s : Station c) (t : ℝ) (x : X 3) : ℋ Pt :=
  samplePoint s.v t (τ s t) x

/-- Variation assumptions for running the marker. Tail regularity is local in t. -/
structure Capture (s : Station c) (D : Drum) (x : Run c ℝ) (n : ℝ) (U : Set (X 3)) :
    Prop where
  deck : s.Deck D
  reg : s.orbit.Reg univ c.W x
  clear (t : ℝ) : ∃ I : Set ℝ, ∃ w : ℝ → ℝ, I ∈ 𝓝 t ∧
    Tail.LinClear ordinary s.v D s.orbit I w (send s n) x
  patch : ∃ φ, Patch c s.v s.L s.profile φ U
  lit (t : ℝ) (z) : z ∈ U → Ev (lamp s t z ∈ D.wedge ∩ D.punct)

end

/-! ## Encoder built from the Capture

Write p for `s.orbit`.

* `trace`: aligned metric variation (`tensor` unpacks).
* B(a) = `line`: path of (not necessarily solving) Plays, the literal affine
  variation through p. Defines the posed event, chart, Jacobian also off shell.
* P = `pen`: the encoder, also varying with a. Its metric (lab components at
  the event) uses **only the first jet** of the actual one along a.
  This matters because we need joint smoothness (`metric`).
-/

def trace (s : Station c) (x : Run c ℝ) : Pt → Mat 4 :=
  tensor (s.orbit.linPull x)

def line (s : Station c) (x : Run c ℝ) (n a : ℝ) : Play c :=
  s.orbit.withVars (s.orbit.feed + a • send s n) (s.orbit.path + a • x)

def pen (s : Station c) (x : Run c ℝ) (n : ℝ) : Encoder c where
  g q := s.orbit.G (pole q.2) + q.1 • s.orbit.linG x (pole q.2)
  s q := (line s x n q.1).slots q.2
  j q := jac (line s x n q.1).phi q.2

variable [c.Ready] {s : Station c} {D : Drum} {x : Run c ℝ}
  {n t : ℝ} {U : Set (X 3)}

omit [c.Ready] in
lemma early (h : s.Good) (t : ℝ) : Follows (τ s t) atBot :=
  tendsto_atBot.mpr fun b => Ev.mono
    (((tendsto_natCast_atTop_atTop.comp follows_n).atTop_mul_const h.pos).eventually
      (eventually_ge_atTop (t-b))) fun k => sub_le_comm.mp k

public lemma lamp_cv (h : s.Good) (t : ℝ) (z : X 3) :
    Cv (lamp s t z) (pole t) :=
  cv_point h.source (early h t) z

lemma stripe {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f g : E → F} {x : E} (h : CAt ⊤ f x) (j : CAt ⊤ g x) :
    CAt ⊤ (fun q => f q.2 + q.1 • g q.2) ((0 : ℝ), x) :=
  (h.chain contDiffAt_snd).add (contDiffAt_fst.smul (j.chain contDiffAt_snd))

/-! Switching between the aligned and lab gauges -/

@[expose] public section

def scale (y : Pt) := -y 0

/-- Physical Lie plus homothety term (in conformal components). -/
def action (g : TenF) (V : VecF) (a : ℝ) : TenF :=
  JPhys scale g V + (2*a) • g

section
variable (s x)

/-- Eulerian chart velocity. -/
def shift : VecF := s.orbit.linPhi x ∘ s.orbit.psi

/-- Lab to aligned vector, including chart variation. `lab` conversely. -/
def align (V : VecF) := pullVec s.orbit.phi (V + shift s x)
def lab (Z : VecF) := pullVec s.orbit.psi Z - shift s x

end

end

public lemma scale_mark (y : Pt) (k : I) : grad4 scale y k = if k = 0 then -1 else 0 := by
  let L : Pt →L[ℝ] ℝ := -(ContinuousLinearMap.proj 0)
  change fderiv ℝ L y (Pi.single k 1) = _
  rw [L.fderiv]
  by_cases h : k = 0
  · simp [L, h]
  · simp [L, h, Ne.symm h]

section
open scoped ER.PolyRel.Tactic
variable {g : TenF} {V W : VecF} {y : Pt}

lemma mv_drag (hv : CAt 1 V y) (i j : I) :
    Raw.mv (g y) (grad4 V y i) j = drag (tensor g) V i j y := by
  simp only [Raw.mv, drag, grad4]
  exact Finset.sum_congr rfl fun k _ =>
    congrArg₂ (· * ·) (unpack_symm (g y) j k) (pd_apply i hv.diff1 k).symm

lemma Lie_eq (hg : CAt 1 g y) (hv : CAt 1 V y) (a : ℝ) :
    tensor (action g V a) y = Lie (tensor g) V a y := by
  funext i j
  have eq (k : I) :
      unpack (grad4 g y k) i j = pd k (row (tensor g) i j) y :=
    (pd_apply k hg.diff1 s(i, j)).symm
  rw [tensor, action, Pi.add_apply, Pi.smul_apply, JPhys, Frozen.J]
  change unpack (Raw.J _ _ (grad4 scale y) _ _ + _) _ _ = _
  simp only [Raw.J, Raw.physD, unpack_add, unpack_smul, unpack_sum, Pi.add_apply, Pi.smul_apply,
    Finset.sum_apply, smul_eq_mul, unpack_pack, mv_drag hv, eq, mul_add, Finset.sum_add_distrib]
  have h : (half : ℝ) = 1/2 := by norm_num [half]
  simp [scale_mark, ite_mul, mul_ite, Lie, amp, h, tensor]
  ring

public lemma J_linear (g : TenF) (y : Pt) :
    IsLinearMap ℝ (fun p : Pt × (I → Pt) =>
      Raw.J (g y) (grad4 g y) (grad4 scale y) p.1 p.2) := by polylinear

lemma J_add (hv : CAt 1 V y) (hw : CAt 1 W y) :
    JPhys scale g (V+W) y = JPhys scale g V y + JPhys scale g W y := by
  rw [JPhys, Frozen.J, grad4_add hv hw]
  exact (J_linear g y).map_add (V y, grad4 V y) (W y, grad4 W y)

lemma J_natural {φ : VecF} (hφ : CAt 2 φ y) (hj : (jac φ y).det ≠ 0)
    (ht : scale ∘ φ = scale) (hg : CAt 1 g (φ y)) (hd : (tensor g (φ y)).det ≠ 0)
    (hv : CAt 1 V (φ y)) :
    JPhys scale (pullTen φ g) (pullVec φ V) y =
      pullTen φ (JPhys scale g V) y := by
  have hs : CAt 1 scale (φ y) := by unfold scale; est
  rw [JPhys, JPhys, ← J_pull hφ hj hg hd hv, Frozen.J, Frozen.J]
  have e := pull_cov_grad (hφ.diff (by decide)) hs.diff1
  rw [ht] at e
  have e' : Raw.z ((Frozen.ofScale scale).a y) =
      Raw.z ((pullFrozen φ (Frozen.ofScale scale)).a y) := e
  rw [e']

lemma J_zero (g : TenF) (y : Pt) : action g 0 0 y = 0 := by
  have h := J_add (V := 0) (W := 0) (g := g) (y := y) contDiffAt_const contDiffAt_const
  simpa [action] using h

end

@[expose] public section

/-- Hypotheses for locally testing a homothety in lab gauge. -/
structure ReadsLab (s : Station c) (x : Run c ℝ) (U : Set (X 3)) (t : ℝ)
    (V : VecF) (a : ℝ) : Prop where
  center : CAt (depth c+1 : ℕ) V (s.orbit.ray t)
  sees (z) : z ∈ U → Ev (
    CAt ⊤ V (s.orbit.phi (lamp s t z)) ∧
    x.g =ᶠ[𝓝 (s.orbit.phi (lamp s t z))] action s.orbit.g V a)

/-- The special case of matching zero at the samples. -/
def Dark (s : Station c) (x : Run c ℝ) (U : Set (X 3)) (t : ℝ) :=
  ∀ z ∈ U, Ev (x.g =ᶠ[𝓝 (s.orbit.phi (lamp s t z))] 0)

end

omit [c.Ready] in
public lemma Dark.reads (hd : Dark s x U t) : ReadsLab s x U t 0 0 :=
  ⟨contDiffAt_const, fun z hz => (hd z hz).mono fun h =>
    ⟨contDiffAt_const, h.trans (Eventually.of_forall (fun _ => (J_zero _ _).symm))⟩⟩

/-! ## Smooth encoder -/

namespace Capture
open scoped Source.Config

variable (h : Capture s D x n U)
include h

omit [c.Ready] in
lemma slots (t : ℝ) : CAt ⊤ x.slots t := by
  obtain ⟨_, _, i, l⟩ := h.clear t
  exact (l.slots t (.all (mem_of_mem_nhds i))).uc.cAt

local notation "P" => pen s x n
local notation "p" => s.orbit

lemma focus_mem (t : ℝ) : pole t ∈ (p).D := h.deck.good.host.stage.ray t

omit [c.Ready] h in
lemma active {y} (hy : y ∈ (p).D) : (p).phi y ∈ (p).lab univ :=
  ⟨_, ⟨hy, trivial⟩, rfl⟩

lemma lab_metric {y} (hy : y ∈ (p).D) : CAt 1 (p).g ((p).phi y) :=
  (h.deck.good.solves.sol.reg.g _ (active hy)).lower (by budget c [])

lemma metric (t : ℝ) : CAt ⊤ (P).g (0, t) := by
  have e : pole = D.axis := by unfold pole Wedge.Drum.axis; rw [h.deck.sound.center]
  have m (r) : D.axis r ∈ (p).D := e ▸ h.focus_mem r
  obtain ⟨_, _, i, l⟩ := h.clear t
  have ct (r) : ContinuousAt (p).G (D.axis r) :=
    (h.lab_metric (m r)).continuousAt.comp (h.deck.phi _ trivial).continuousAt
  have a := axis_reg h.deck.sound h.deck.smooth.smooth (fun r _ => ct r) (t := t) univ_mem
  have b := axis_reg h.deck.sound l.smooth
    (fun r _ => (h.deck.good.host.linG_reg (by budget c []) h.reg _ ⟨m r, trivial⟩).continuousAt) i
  rw [← e] at a b
  exact stripe a b

lemma seat (t : ℝ) : CAt ⊤ (P).s (0, t) :=
  stripe (h.deck.slots t trivial) (h.slots t)

local notation "B" => line s x n

omit h [c.Ready] in
lemma base : B 0 = p := by simp [line, Play.withVars]

lemma valid (t : ℝ) : ((B 0).pose t).Valid := by
  rw [base]
  exact h.deck.good.frame_valid t

lemma chart (y : Pt) :
    CAt ⊤ (fun q => (B q.1).phi q.2) (0, y) := by
  have ht : CAt ⊤ (fun q => q.2 0) ((0 : ℝ), y) := by est
  have b := ((h.seat (y 0)).chain (x := ((0 : ℝ), y))
    (f := fun q => (q.1, q.2 0))
    (contDiffAt_fst.prodMk ht)).fst.fst
  exact ht.xcons (CAt.thenPost (b.prodMk contDiffAt_snd.xtail) ((h.valid _).smooth_fwd _))

lemma jacobian (y : Pt) : CAt ⊤ (P).j (0, y) :=
  ((h.chart y).fderiv_snd le_top).clm Mat.clmEquiv.symm.toContinuousLinearMap

omit [c.Ready] h in
lemma col_eq {d : ℕ} (M : Mat d) (i) : M.tp i = M.mv (StableAttractors.axis _ i) :=
  funext fun j => (Mat.mv_axis_apply M i j).symm

omit [c.Ready] h in
lemma reads_of {g : Ten ℝ} {q : Play c} (hz : CAt 1 q.pose t)
    (hv : (q.pose t).Valid) (ht : Temporal (unpack g)) :
    Reads g (q.slots t) (jac q.phi (pole t)) := by
  refine ⟨hv, ht, fun i => ?_⟩
  rw [col, col_eq, col_eq, Play.phi, chart_mv (x := pole t) hz hv, ← cons_zero_axis]
  simp [pole]; rfl

omit [c.Ready] h in
lemma center (t : ℝ) : (P).g (0, t) = (p).G (pole t) := by simp [pen]

lemma temporal (t : ℝ) : Temporal (unpack ((p).G (pole t))) :=
  h.deck.good.solves.sol.ok.temporal _ (active (h.focus_mem t))

lemma reads (t : ℝ) :
    ∀ᶠ q in 𝓝 (0, t), Reads ((P).g q) ((P).s q) ((P).jac q.1 q.2) := by
  have hz := ((h.seat t).lower (show 1 ≤ _ from le_top)).fst.fst
  have hg : Temporal (unpack ((P).g (0, t))) := by rw [center]; exact h.temporal t
  filter_upwards [CAt.ev hz (by decide), hz.continuousAt.eventually (h.valid t).eventually,
    (h.metric t).continuousAt.eventually (temporal_eventually hg)] with ⟨a, r⟩ hq hv ht
  exact reads_of (q := B a) hq.right hv ht

lemma ray_deriv (t : ℝ) :
    let v := raylift ((p).G (pole t)) ((p).slots t)
    HasDerivAt ((p).phi ∘ pole) ((v 0)⁻¹ • v) t := by
  let r : Conductor c := {
    f := (p).par.base, g := (p).g, v := s.v, s := (p).slots }
  have g := h.deck.good
  have u := (g.host.usable t).of_le (show (c.N : ℕ∞)+3 ≤ _ by budget c [])
  have hr : r.Runs t := ⟨u, Eventually.of_forall g.frame_ode⟩
  have e : r.event = (p).phi ∘ pole := funext (p).event_ray
  have d := hr.deriv_event
  unfold Conductor.cov Conductor.metric at d
  rw [e] at d
  exact d

lemma tracks (t : ℝ) :
    Tracks ((P).g (0, t)) ((P).s (0, t)) ((P).jac 0 t) := by
  rw [center]
  change Tracks _ ((B 0).slots _) (jac (B 0).phi _)
  rw [base, Tracks, col, col_eq, jac_mv]
  exact ((h.deck.phi (pole t) trivial).diff le_top).along_time.unique (h.ray_deriv t)

/-! Matching first variations -/

lemma tint {y} (hy : y ∈ (p).D) :
    HasDerivAt (fun a => (B a).G y) ((p).linG x y) 0 := by
  have hg := h.lab_metric hy
  have hx := (h.reg.g _ (active hy)).lower (show 1 ≤ _ by budget c [])
  have e : (p).phi y = (B 0).phi y := by rw [base]
  rw [e] at hg hx
  have m : CAt 1 (fun a => (B a).phi y) 0 := ((h.chart y).left.lower le_top)
  have g : CAt 1 (fun a => (B a).G y) 0 :=
    (m.thenPost hg).add (contDiffAt_id.smul (m.thenPost hx))
  exact g.diff1.hasDerivAt

omit [c.Ready] h in
lemma axis_post (q : Ten ℝ × Mat 4) : CAt ⊤ (Function.uncurry axis) q :=
  reg_axis contDiffAt_fst contDiffAt_snd

omit [c.Ready] h in
lemma reroute {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f g : ℝ → E} {z u : E} {k : E → F}
    (hk : DifferentiableAt ℝ k z)
    (df : HasDerivAt f u 0) (dg : HasDerivAt g u 0) (ef : f 0 = z) (eg : g 0 = z) :
    HasDerivAt (fun a => k (g a)) (deriv (fun a => k (f a)) 0) 0 := by
  rw [(hk.along_path df ef).deriv]
  exact hk.along_path dg eg

/-- Only the first jet of the composed metric is needed to get its alignment. -/
lemma mark_jet {y} (hy : y ∈ (p).D) {f : ℝ → Ten ℝ} (e : f 0 = (p).G y)
    (d : HasDerivAt f ((p).linG x y) 0) :
    axis (f 0) ((P).j (0, y)) = s.glass y ∧
      HasDerivAt (fun a => axis (f a) ((P).j (a, y))) (trace s x y) 0 := by
  constructor
  · change axis _ (jac (B 0).phi _) = tensor _ _
    rw [base, e, (p).tensor_pull]; rfl
  · -- Detour through pack because trace uses a packed derivative.
    let j (a : ℝ) := (P).j (a, y)
    have dj : DifferentiableAt ℝ j 0 := (h.jacobian y).left.diff le_top
    let k := packCLM ∘ Function.uncurry axis
    have hk : DifferentiableAt ℝ k ((p).G y, j 0) :=
      packCLM.differentiableAt.comp _ ((axis_post _).diff le_top)
    have d' := reroute hk ((h.tint hy).prodMk dj.hasDerivAt)
      (d.prodMk dj.hasDerivAt) (by rw [base]) (by rw [e])
    have u : (fun a => axis (f a) (j a)) = unpackCLM ∘ (fun a => k (f a, j a)) :=
      funext fun _ => (unpack_pack_eq ((unpack_symm _).pull _)).symm
    rw [u]
    exact (unpackCLM.hasFDerivAt.comp_hasDerivAt _ d' :)

omit h [c.Ready] in
lemma axis_change (t : ℝ) :
    HasDerivAt (fun a => (P).g (a, t)) ((p).linG x (pole t)) 0 :=
  hasDerivAt_affine ((p).G (pole t)) ((p).linG x (pole t)) 0

lemma encodes (t : ℝ) :
    (P).Encodes s.glass (trace s x) t := by
  have a (r) := h.mark_jet (h.focus_mem r) (f := fun b => (P).g (b, r)) (center r) (axis_change r)
  exact ⟨h.metric t, h.seat t, h.jacobian, h.reads t, h.tracks t,
    (fun _ => (a _).1), (a t).2⟩

section
variable (s x n)

/-- Cusp with variable ray metric. `flare` uses the smooth one of P. When
using the actual one of B, recover actual cusp (`burst_cusp`). -/
def burst (y : Pt) (ag : ℝ × Ten ℝ) :=
  (1+ag.1*n) • cusp ag.2 ((P).s (ag.1, y 0)) s.v s.L
    (fun _ => s.profile) (y 0) (X.tail y)

def flare (y : Pt) (a : ℝ) := burst s x n y (a, (P).g (a, y 0))

end

lemma burst_reg (y : Pt) : CAt 1 (burst s x n y) (0, (p).G (pole (y 0))) := by
  unfold burst cusp
  refine (contDiffAt_const.add (contDiffAt_fst.mul contDiffAt_const)).smul
    (contDiffAt_const.fun_smul ?_)
  refine singular_reg ?_ ?_ contDiffAt_snd ?_ (fun _ => contDiffAt_const)
  · exact h.temporal _
  · exact h.valid _
  · exact ((h.seat (y 0)).left.lower le_top).chain (x := ((0 : ℝ), (p).G (pole (y 0))))
      (f := Prod.fst) contDiffAt_fst

lemma burst_cusp (y : Pt) (a : ℝ) :
    burst s x n y (a, (B a).G (pole (y 0))) = (B a).cusp y := by
  have v : (B a).rates = s.v := by
    change s.v + a • (0 : Rates) = _
    simp
  have f : (fun _ => (B a).profile) = (1+a*n) • (fun _ : ℤ => s.profile) := by
    funext m
    change s.profile + a • n • s.profile = (1+a*n) • _
    rw [smul_smul, add_smul, one_smul]
  rw [Play.cusp, v, f]
  exact (cusp_smul h.deck.good.source h.deck.good.pos
    (h.deck.good.profile.playlist.lower le_top) _).symm

lemma flare_zero (y : Pt) : flare s x n y 0 = (p).cusp y := by
  have e := h.burst_cusp y 0
  rw [base] at e
  rw [flare, center, e]

lemma flare_deriv (y : Pt) :
    HasDerivAt (flare s x n y) ((p).linCusp (send s n) x y) 0 := by
  have ht := hasDerivAt_id' (0 : ℝ)
  have d := reroute (h.burst_reg y).diff1 (ht.prodMk (h.tint (h.focus_mem (y 0))))
    (ht.prodMk (axis_change (n := n) (y 0))) (by rw [base]) (by rw [center])
  rw [funext (h.burst_cusp y)] at d
  exact d

section
variable (s x n)

/-! Presentation of the whole metric: `whole` has correct first jet; near the
lamps it's `backdrop` + echo (`echoes`). This same backdrop satisfies
`smooth` and `regular` (bounded derivatives through `order+1`). -/

def back (q : ℝ × Pt) := (p).tail q.2 + q.1 • (p).linTail (send s n) x q.2
def backdrop : Reel := fun q => axis (back s x n q) ((P).j q)
def whole : Reel := fun q => axis (back s x n q + flare s x n q.2 q.1) ((P).j q)
end

lemma whole_jet {y} (hy : y ∈ (p).D) :
    whole s x n (0, y) = s.glass y ∧
    HasDerivAt (fun a => whole s x n (a, y)) (trace s x y) 0 := by
  refine h.mark_jet hy (f := fun a => back s x n (a, y) + flare s x n y a) ?_ ?_
  · simp [back, Play.tail, h.flare_zero]
  · have e := (hasDerivAt_affine ((p).tail y) ((p).linTail (send s n) x y) 0).add
      (h.flare_deriv y)
    simp only [Play.linTail, Pi.sub_apply, sub_add_cancel] at e
    exact e

lemma smooth {y} (hy : y ∈ D.wedge ∩ D.punct) :
    CAt ⊤ (backdrop s x n) (0, y) := by
  obtain ⟨_, _, i, l⟩ := h.clear (y 0)
  have ha := h.deck.sound
  have hb := (h.deck.tail.smooth.ucAt (.all ha) (x := y) (.all ⟨trivial, hy⟩)).cAt
  have hd := (l.tail.ucAt (.all ha) (x := y) (.all ⟨mem_of_mem_nhds i, hy⟩)).cAt
  exact reg_axis (stripe hb hd) (h.jacobian y)

omit h in
lemma degree (g : s.Good) : ((order s.v + 1 : ℕ) : ℝ) ≤ Tail.order c := by
  have near : s.v.s - (c.r + 1/2 : ℝ) < 1/10 := (abs_lt.mp g.host.feed.near).2
  have le : m s.v ≤ ((c.r+1 : ℕ) : ℝ) := by
    unfold m
    push_cast
    linarith only [near, (g.source.α_range 0).1, (g.source.α_range 1).1]
  have k : order s.v ≤ c.r+2 :=
    Nat.succ_le_succ (by simpa only [Nat.floor_natCast] using Nat.floor_mono le)
  unfold Tail.order
  have k' : (order s.v : ℝ) ≤ c.r+2 := by exact_mod_cast k
  push_cast
  linarith only [k', g.source.deep_α]

lemma regular {z} (hz : z ∈ U) (t : ℝ) :
    ordinary.Sym (order s.v+1 : ℕ) (backdrop s x n) (0, lamp s t z) 1 1 := by
  let y : ℋ Pt := lamp s t z
  let k : ℕ∞ := (order s.v+1 : ℕ)
  have cv : Cv ((0 : ℝ), y) (0, pole t) := tendsto_const_nhds.prodMk_nhds (lamp_cv h.deck.good _ _)
  have r := (CvJet.id (k := k) cv).sym
  have b := r.snd.drift.fits_one
  obtain ⟨_, w, i, l⟩ := h.clear t
  have m := h.lit t _ hz
  have k' := degree h.deck.good
  have ht := (h.deck.tail.smooth.raw (.all h.deck.sound) k' (x := y)
    ((Ev.all trivial).and m)).comp (f := fun q : ℝ × Pt => q.2) (x := (0, y)) b
  have hl := ((l.tail.raw (.all h.deck.sound) k' (x := y)
    ((Ev.all (mem_of_mem_nhds i)).and m)).mono (.const (w t))).comp
      (f := fun q : ℝ × Pt => q.2) (x := (0, y)) b
  have u : ordinary.Sym k (back s x n) (0, y) 1 1 := by
    refine ht.add ?_
    simpa only [one_mul] using! r.fst.smul hl
  have hj := ((CvJet.fixed (h.jacobian _) cv).sym.lower (show k ≤ _ from le_top))
  have both := u.prodMk hj
  obtain ⟨_, cv'⟩ := both.val.exists_cv
  let := Axes.ofBasis (Module.finBasis ℝ (Ten ℝ × Mat 4))
  exact ((CvJet.fixed (axis_post _) cv').sym.lower le_top).comp
    (x := ((0 : ℝ), y)) both.drift.fits_one

lemma echoes {φ} (hφ : Patch c s.v s.L s.profile φ U) {z} (hz : z ∈ U) (t : ℝ) :
    Ev (∀ᶠ y in 𝓝 (lamp s t z), ∀ a,
      (backdrop s x n + (P).echo s.v n t (τ s t) φ) (a, y) = whole s x n (a, y)) := by
  have cv := lamp_cv h.deck.good t z
  have at_pole : ∀ᶠ y in 𝓝 (pole t), cut (X.tail y) = 1 := by
    have ct : Continuous (fun y : Pt => len (X.tail y-focus)) := by fun_prop
    filter_upwards [ct.continuousAt (x := pole t) |>.eventually (ge_mem_nhds
      (show len (X.tail (pole t)-focus) < 1/150 from by norm_num [pole]))] with _ m using cut_one m
  apply Ev.mono (cv.eventually at_pole.eventually_nhds)
  intro _ ht
  have e := hφ.near t (Cur.n : ℤ) _ hz
  rw [Int.cast_natCast] at e
  filter_upwards [ht, e] with y ha hy a
  rw [Pi.add_apply, backdrop, whole, axis_add]
  congr 1
  simp only [flare, burst, cusp, ha, one_smul, Encoder.echo, hy]
  rw [show τ s t + (y 0-t) = y 0-Cur.n*s.L by unfold τ; ring, axis_smul]
  rfl

lemma lamp_in (t : ℝ) (z : X 3) :
    Ev ((p).D ∈ 𝓝 (lamp s t z)) := by
  have a := (focus_rad (x := pole t) (by norm_num [pole])).2
  have near : ∀ᶠ y in 𝓝 (pole t), y ∈ (p).D :=
    continuous_rad.continuousAt.eventually (ge_mem_nhds (a.trans (by norm_num)))
  exact (lamp_cv h.deck.good t z).eventually near.eventually_nhds

omit h [c.Ready] in
lemma glass_axis (y : Pt) :
    s.glass y = axis ((p).G y) (jac (p).phi y) :=
  congrFun (p).tensor_pull _

lemma charts : (p).Charts ⊤ :=
  { h.deck.good.solves.charts with pose_reg := fun _ => (h.deck.slots _ trivial).fst.fst }

lemma pull_reg {y} (hy : y ∈ (p).D) : CAt 1 (p).pull y :=
  cAt_pullTen ((h.deck.phi _ trivial).lower le_top) (h.lab_metric hy)

lemma stamp {φ} (hφ : Patch c s.v s.L s.profile φ U) (t : ℝ) :
    Stamped P s.v s.glass (trace s x) n t (τ s t) φ U (backdrop s x n) where
  good := h.deck.good.source
  early := early h.deck.good t
  marked := hφ.marked
  encodes := h.encodes t
  regG := (h.pull_reg (h.focus_mem t)).clm unpackCLM
  regH := unpackCLM.continuous.continuousAt.comp
    (h.deck.good.solves.linPull_reg h.reg _ ⟨h.focus_mem t, trivial⟩).continuousAt
  det := by
    rw [glass_axis, axis, Mat.det_pull]
    exact mul_ne_zero (h.temporal t).lorentz.det
      (pow_ne_zero _ (h.charts.phi_det le_top _).ne')
  fit z hz := by
    refine ⟨?_, (h.lit t z hz).mono h.smooth, h.regular hz t⟩
    evt [h.lamp_in t z, h.echoes hφ hz t] with hy he
    filter_upwards [hy, he] with y hy he
    simp only [he]
    exact h.whole_jet hy

lemma signature (t : ℝ) :
    ∃ q : X 2, ∃ N Q,
      Pattern c s.v s.glass (trace s x) n t (τ s t) U ((P).emit 0 t q) N Q ∧
      q ≠ 0 ∧ HasDerivAt (fun a => (P).emit a t ((1+a*n) • q)) N 0 :=
  let ⟨_, hφ⟩ := h.patch
  (h.stamp hφ t).signature

/-! ## Gauge transfer and local rate obstruction -/

section
variable {k : ℕ∞} {V Z : VecF} {y : Pt}

lemma shift_reg (y : Pt) : CAt k (shift s x) y :=
  ((h.deck.psi y trivial).lower le_top).thenPost ((h.chart ((p).psi y)).pd_fst () le_top).right

lemma align_reg (hv : CAt k V ((p).phi y)) :
    CAt k (align s x V) y :=
  cAt_pullVec ((h.deck.phi _ trivial).lower le_top) (h.charts.phi_det le_top _).ne'
    (hv.add (h.shift_reg _))

public lemma lab_reg (hz : CAt k Z ((p).psi y)) :
    CAt k (lab s x Z) y :=
  (cAt_pullVec ((h.deck.psi _ trivial).lower le_top) (h.charts.psi_det le_top _).ne'
    hz).sub (h.shift_reg y)

lemma align_lab (Z : VecF) : align s x (lab s x Z) = Z := by
  rw [align, lab, sub_add_cancel]
  funext y
  rw [← pullVec_comp ((h.deck.psi _ trivial).diff le_top)
    ((h.deck.phi _ trivial).diff le_top),
    show (p).psi ∘ (p).phi = id from funext h.charts.psi_phi, pullVec_id]

lemma align_action (hy : y ∈ (p).D) (hv : CAt 1 V ((p).phi y)) (a : ℝ) :
    (p).linPull x y = action (p).pull (align s x V) a y ↔
    x.g ((p).phi y) = action (p).g V a ((p).phi y) := by
  have hd := (h.deck.good.solves.sol.ok.temporal _ ⟨_, ⟨hy, trivial⟩, rfl⟩).lorentz.det
  have hj := (h.charts.phi_det le_top y).ne'
  have e := J_natural (V := V+shift s x) ((h.deck.phi y trivial).lower le_top) hj
    (by ext; simp [scale])
    (h.lab_metric hy) hd (hv.add (h.shift_reg _))
  rw [h.deck.good.solves.linPull_eq h.reg ⟨hy, trivial⟩]
  change pullTen _ (x.g + JPhys scale (p).g (shift s x)) _ =
    JPhys scale (pullTen _ _) (pullVec _ _) _ + _ ↔ _
  rewrite [e, Pi.smul_apply, pullTen_eq, pullTen_eq,
    show (p).pull = pullTen (p).phi (p).g from rfl, pullTen_eq,
    ← map_smul, ← map_add, (pullSym_injective hj).eq_iff, Pi.add_apply, J_add hv (h.shift_reg _),
    add_right_comm _ _ ((2*a) • _), add_left_inj]
  rfl

public lemma lab_action (hy : y ∈ (p).D) (hz : CAt 1 Z y) (a : ℝ)
    (e : (p).linPull x y = action (p).pull Z a y) :
    x.g ((p).phi y) = action (p).g (lab s x Z) a ((p).phi y) := by
  rw [← h.align_action hy (h.lab_reg (by rw [h.charts.psi_phi]; exact hz)) a, h.align_lab]
  exact e

end

lemma acts {V a} (hv : ReadsLab s x U t V a) :
    Mimics c s.v s.glass (trace s x) t (τ s t) U (align s x V) a := by
  refine ⟨h.align_reg hv.center, fun z hz =>
    (hv.sees z hz).mono fun k => h.align_reg k.1, fun z hz => ?_⟩
  evt [h.lamp_in t z, hv.sees z hz] with m b
  have ct := (h.deck.phi (lamp s t z) trivial).continuousAt
  filter_upwards [m, ct.eventually ((b.1.lower (show 1 ≤ _ from le_top)).ev (by decide)),
    ct.eventually b.2] with y hy hw e
  change tensor _ y = Lie (tensor (p).pull) _ _ y
  rw [← Lie_eq (h.pull_reg hy) (h.align_reg hw) a, tensor, tensor,
    (h.align_action hy hw a).mpr e]

/-- Local obstruction test. Needs the homothety only in neighborhoods
of the sampled points, and modest regularity at the ray itself. -/
public lemma rate {V a} (hv : ReadsLab s x U t V a) : a = n :=
  let ⟨_, _, _, r, _⟩ := h.signature t
  r.match_rate (h.acts hv)

/-! ## Dark test, recovering pose and angle -/

lemma displace (y : Pt) :
    (p).linPhi x y =
      X.cons 0 (((p).pose (y 0)).dt (x.slots (y 0)).1.1 (X.tail y)) := by
  rw [Play.linPhi_eq _ (h.charts.pose_valid _), Play.displace, Pose.dt]
  congr 1
  have diff := (((h.charts.pose_valid (y 0)).smooth_fwd (X.tail y)).diff le_top)
  have e := diff.hasFDerivAt.comp (f := fun z => (z, X.tail y)) _
    ((hasFDerivAt_id _).prodMk (hasFDerivAt_const (X.tail y) _))
  exact DFunLike.congr_fun e.fderiv.symm _

lemma field_eq (y : Pt) :
    align s x 0 y =
      X.cons 0 (((p).pose (y 0)).field (x.slots (y 0)).1.1 (X.tail y)) := by
  have v := h.charts.pose_valid (y 0)
  apply Mat.det_ne_iff.mp (h.charts.phi_det le_top y).ne'
  rw [align, zero_add, pullVec, Mat.mv_inv_mv (h.charts.phi_det le_top y).ne',
    shift, Function.comp_apply, h.charts.psi_phi, h.displace,
    Play.phi, chart_mv ((h.charts.pose_reg _).lower le_top) v,
    X.cons_zero, X.tail_cons, zero_smul, zero_add, Pose.field, Mat.mv_inv_mv (v.fwd_det _).ne']

/-- Gauge for reading zero is the pure pose field (`field_eq`). Thus
nonnegative-rate pose rows vanish. -/
public lemma pose_test (hd : Dark s x U t) (k : Key c) (hk : 0 ≤ Key.rate s.v k) :
    ((p).pose t).action (x.slots t).1.1 k = 0 := by
  obtain ⟨_, _, _, r, -⟩ := h.signature t
  refine r.blind (h.acts hd.reads) ?_ k hk
  intro u j
  simp [slip, h.field_eq]

lemma dark_ray (hd : Dark s x U t) : x.g ((p).ray t) = 0 := by
  obtain ⟨_, m⟩ := h.patch
  obtain ⟨z, hz, -⟩ := m.marked.bright
  have cv := lamp_cv h.deck.good t z
  have cx := (h.reg.g _ ⟨_, ⟨h.focus_mem t, trivial⟩, rfl⟩).continuousAt
  exact tendsto_nhds_unique (cx.tendsto.comp ((h.deck.phi _ trivial).continuousAt.tendsto.comp cv))
    (tendsto_const_nhds.congr' ((hd z hz).mono fun e => e.self_of_nhds.symm))

section
variable (hd : Dark s x U t) (hp : ∀ r, (x.slots r).1.1 = 0)
include hp

lemma align_zero : align s x 0 = 0 := by
  funext y
  simp [h.field_eq, hp, Pose.field, Pose.dt]

omit [c.Ready] h in
lemma pose_fixed (a : ℝ) : (B a).pose = (p).pose := by
  funext r
  change (p).pose r + a • (x.slots r).1.1 = _
  rw [hp, smul_zero, add_zero]

omit [c.Ready] h in
lemma phi_fixed (a : ℝ) : (B a).phi = (p).phi :=
  congrArg Source.chart (pose_fixed hp _)

include hd

lemma metric_fixed (a : ℝ) : (P).g (a, t) = (P).g (0, t) := by
  have e (b : ℝ) : (B b).G (pole t) = (p).G (pole t) := by
    rw [Play.G, phi_fixed hp]
    change (p).G _ + b • x.g ((p).ray t) = _
    rw [h.dark_ray hd, smul_zero, add_zero]
  have d := h.tint (h.focus_mem t)
  rw [funext e] at d
  have k := d.unique (hasDerivAt_const _ _)
  simp [pen, k]

/-- Given zero pose variation, even the angle row vanishes. -/
public lemma angle_test : (x.slots t).1.2 = 0 := by
  obtain ⟨q, N, Q, r, hq, d⟩ := h.signature t
  have b := r.silent (h.acts hd.reads) rfl (h.align_zero hp)
  have e (a : ℝ) : (P).emit a t ((1+a*n) • q) =
      signal ((P).g (0, t)) ((P).s (a, t)) ((P).jac 0 t) q := by
    rw [Encoder.emit, h.metric_fixed hd hp, show (1+a*n) • q = q from by
      simp [← h.rate hd.reads]]
    have j : (P).jac a t = (P).jac 0 t := by
      change jac (B a).phi _ = jac (B 0).phi _
      rw [phi_fixed hp, phi_fixed hp]
    rw [j]
  rw [funext e] at d
  refine (h.reads t).self_of_nhds.angle hq _ (fun a => (P).s (a, t)) ?_ ?_ ?_
  · intro a
    change (B a).pose t = (B 0).pose t
    rw [pose_fixed hp, pose_fixed hp]
  · intro a
    change ((p).slots t).1.2 + _ = ((B 0).slots t).1.2 + _
    rw [base]
    rfl
  · rw [← b]
    exact hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j =>
      hasDerivAt_pi.mp (hasDerivAt_pi.mp d _) _

end
end Capture
end

/-! ## Marker access -/

open Set _root_.Filter Topology Cyl

variable {c : Source.Config}

open Wedge (rho adil dil Drum)

@[expose] public section

/-- Inside horizon, off shallow flights (all designs of size B). -/
structure Safe (S : Station c) (B : ℝ) (y : Pt) : Prop where
  radius : rad y ∈ Ioo 0.1 0.4
  inside : gap (S.H .inner) y < 0
  deep : ∀ d : Passage.Design, d.B = B → ¬ S.Shallow d y

/-- Robust safety. -/
def Room (S : Station c) (B : ℝ) (y : Pt) :=
  ∃ r > 0, ∀ T : Station c, T.Good → Station.soft r S T →
    ∀ w, dist w y ≤ r → Safe T B w

/-- All lamps eventually have room. -/
structure Access (S : Station c) (B : ℝ) (U : Set (X 3)) : Prop where
  good : S.Good
  patch : ∃ φ, Patch c S.v S.L S.profile φ U
  room (t : ℝ) (z) : z ∈ U →
    Ev (Room S B (S.orbit.phi (lamp S t z)))

end

variable {S T : Station c} {U : Set (X 3)} {D : Drum} {B : ℝ}

public lemma Room.safe (g : S.Good) {y : Pt} (h : Room S B y) : Safe S B y :=
  let ⟨_, r, k⟩ := h
  k S g ((Station.soft.refl S).mono r.le) y (by simpa using r.le)

public lemma Room.near {y : Pt} (h : Room S B y) : ∀ᶠ z in 𝓝 y, Room S B z := by
  obtain ⟨r, hr, h⟩ := h
  filter_upwards [Metric.ball_mem_nhds y (half_pos hr)] with z (hz : dist z y < _)
  exact ⟨_, half_pos hr, fun T g e w l => h T g (e.mono (half_le_self hr.le)) w
    ((dist_triangle _ z _).trans (by linarith))⟩

public lemma Access.lit [c.Ready] (h : Access S B U) (d : S.Deck D)
    (t : ℝ) (z) (hz : z ∈ U) : Ev (lamp S t z ∈ D.wedge ∩ D.punct) := by
  evt [h.room t z hz] with k
  have m := Foundry.deck_inside d (k.safe h.good).inside
  rwa [h.good.solves.charts.psi_phi] at m

/-! An open cone clear of shallow flights -/

def cone (v : Rates) (B M r : ℝ) : Set (X 3) :=
  {x | M * rho v (X.tail x) < -x 0 ∧ |x 0| < B⁻¹ * B⁻¹ ∧
    B * |x 0| < ‖X.tail x‖ ∧ ‖x‖ < r}

section
variable {v : Rates} {C M r : ℝ}

lemma cone_open (h : Wedge.Weights v) : IsOpen (cone v B M r) := by
  have := h.rho_reg.continuous
  simp only [cone, ofPred_and]
  exact (isOpen_lt (by fun_prop) (by fun_prop)).inter
    ((isOpen_lt (by fun_prop) continuous_const).inter
      ((isOpen_lt (by fun_prop) (by fun_prop)).inter (isOpen_lt continuous_norm continuous_const)))

def Width (v : Rates) (B M : ℝ) :=
  ∀ θ, B⁻¹ ≤ ‖θ‖ → ‖θ‖ ≤ B → B ≤ M * rho v θ

lemma width (h : Wedge.Weights v) (hb : 0 < B) (C : ℝ) : ∃ M ≥ C, Width v B M := by
  have hc : IsCompact (Metric.closedBall (0 : X 2) B ∩ {θ | B⁻¹ ≤ ‖θ‖}) :=
    (isCompact_closedBall ..).inter_right (isClosed_le continuous_const continuous_norm)
  obtain ⟨a, ha, m⟩ := hc.exists_forall_le' h.rho_reg.continuous.continuousOn
    (fun _ hy => h.rho_pos.mpr (norm_pos_iff.mp ((inv_pos.mpr hb).trans_le hy.2)))
  refine ⟨max C (B/a), le_max_left .., fun θ hl hu => ?_⟩
  exact ((div_le_iff₀ ha).mp (le_max_right C (B/a))).trans
    (mul_le_mul_of_nonneg_left (m _ ⟨by simpa, hl⟩) (by positivity))

def rel (S : Station c) (y : Pt) := X.tail (S.orbit.psi y) - focus

/-- Choose M large enough so the cone test eliminates all shallow points. -/
lemma deep (h : Wedge.Weights S.v) (hb : 0 < B) (hw : Width S.v B M)
    {y : Pt} (hy : rel S y ∈ cone S.v B M r)
    (d : Passage.Design) (hd : d.B = B) : ¬ S.Shallow d y := by
  let x := rel S y
  obtain ⟨wide, small, long, _⟩ := hy
  rw [Station.Shallow, hd]
  rintro (⟨e, he, lo, hi, ang⟩ | h)
  · let z := dil S.v e⁻¹ x
    have vert : z 0 = e⁻¹*x 0 := by simp [z]
    have a : B⁻¹ ≤ ‖X.tail z‖ := by
      by_cases v : e ≤ B⁻¹
      · exact ang v
      have w : B⁻¹ ≤ max ‖z 0‖ ‖X.tail z‖ := by rw [← X.norm_cons, X.cons_tail]; exact lo
      refine (le_max_iff.mp w).resolve_left (not_le.mpr ?_)
      rw [vert, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr he), inv_mul_lt_iff₀ he]
      exact small.trans (mul_lt_mul_of_pos_right (not_le.mp v) (inv_pos.mpr hb))
    have m := hw _ a ((X.norm_tail_le _).trans hi)
    apply not_lt_of_ge m
    calc
      _ = e⁻¹ * (M * rho S.v (X.tail x)) := by
        rw [Wedge.tail_dil, h.rho_adil (by positivity)]
        ring
      _ < -z 0 := by rw [vert, ← mul_neg]; gcongr
      _ ≤ B := (neg_le_abs _).trans ((norm_le_pi_norm z 0).trans hi)
  · exact long.not_ge h
end

/-- Since angular radius dominates vertical asymptotically. -/
lemma long_side {v : Rates} (h : Wedge.Weights v) (hb : 0 < B)
    {z : X 3} (hz : X.tail z ≠ 0) :
    ∀ᶠ x in 𝓝 (0 : X 3), ∀ d > 0, x = dil v d z → B * |x 0| < ‖X.tail x‖ := by
  have pos := h.rho_pos.mpr hz
  have m := ((h.rho_reg.differentiable (by simp)) 0).hasFDerivAt.isLittleO
  rw [h.fderiv_rho_zero] at m
  have p : 0 < B*|z 0|+1 := by positivity
  have e := m.bound (div_pos pos p)
  simp only [Wedge.rho_zero, zero_apply, sub_zero,
    Real.norm_eq_abs] at e
  have ct : Tendsto X.tail (𝓝 (0 : X 3)) (𝓝 0) := X.continuous_tail.continuousAt
  filter_upwards [ct.eventually e] with x hx d hd eq
  have a : rho v (X.tail x) = d * rho v (X.tail z) := by
    rw [eq, Wedge.tail_dil, h.rho_adil hd.le]
  rw [a, abs_of_pos (mul_pos hd pos), div_mul_eq_mul_div, le_div_iff₀ p] at hx
  apply lt_of_mul_lt_mul_left _ pos.le
  refine lt_of_lt_of_le ?_ hx
  rw [show x 0 = d*z 0 by simp [eq], abs_mul, abs_of_pos hd]
  linarith only [mul_pos hd pos]

variable [c.Ready] {M r : ℝ}

lemma light_cone (g : S.Good) (hb : 0 < B) (hr : 0 < r)
    {z : X 3} (hz : X.tail z ≠ 0)
    (wide : M * rho S.v (X.tail z) < -z 0) (t : ℝ) :
    Ev (X.tail (lamp S t z) - focus ∈ cone S.v B M r) := by
  let x : ℋ (X 3) := X.tail (lamp S t z)-focus
  have cv : Cv x 0 := by
    simpa [pole] using (lamp_cv g t z).xtail.sub_const focus
  have e : Ev (|x 0| < B⁻¹*B⁻¹) :=
    ((tendsto_pi_nhds.mp cv 0).abs).eventually (gt_mem_nhds (by rw [Pi.zero_apply, abs_zero]; positivity))
  have w := g.source.weights
  evt [e, cv.eventually (long_side w hb hz),
    cv.norm.eventually (gt_mem_nhds (by simpa using hr))] with hx u v
  let d := Real.exp (S.v.κ * τ S t)
  have p : 0 < d := Real.exp_pos _
  have eq : x = dil S.v d z := by simp [x, lamp, samplePoint, spot, d, dil_zoom g.source]
  refine ⟨?_, hx, u _ p eq, v⟩
  change M * rho S.v (X.tail x) < -x 0
  rw [show x 0 = d*z 0 by simp [eq], eq, Wedge.tail_dil, w.rho_adil p.le, mul_left_comm, ← mul_neg]
  exact mul_lt_mul_of_pos_left wide p

def Free (S : Station c) (B M r : ℝ) (y : Pt) :=
  rel S y ∈ cone S.v B M r ∧ rad y ∈ Ioo 0.1 0.4

lemma light (g : S.Good) (hb : 0 < B) (hr : 0 < r)
    {z : X 3} (hz : X.tail z ≠ 0)
    (wide : M * rho S.v (X.tail z) < -z 0) (t : ℝ) :
    Ev (Free S B M r (S.orbit.phi (lamp S t z))) := by
  have ct := continuous_rad.continuousAt.comp
    (g.solves.charts.phi_reg (pole t)).continuousAt
  have m : rad (S.orbit.phi (pole t)) ∈ Ioo 0.1 0.4 := by
    obtain ⟨a, b⟩ := g.geo.mark.clearance t
    change rad (S.orbit.ray t) ∈ _
    rw [← g.mark_ray]
    exact ⟨lt_trans (by norm_num) a, b.trans (by norm_num)⟩
  evt [light_cone g hb hr hz wide t,
    (lamp_cv g t z).eventually (ct.eventually (isOpen_Ioo.eventually_mem m))] with c0 r0
  exact ⟨by rw [rel, g.solves.charts.psi_phi]; exact c0, r0⟩

lemma free_robust (g : S.Good) {y} (hy : Free S B M r y) :
    ∃ δ > 0, ∀ T : Station c, Station.soft δ S T →
      ∀ w, dist w y ≤ δ → Free T B M r w := by
  obtain ⟨ε, he, hp⟩ := exists_pos_cv_zero
  refine Ev.const_iff.mp (Ev.exists_and.mpr ⟨ε, hp, Ev.forall_imp.mpr fun T h =>
    Ev.forall_imp.mpr fun w hw => ?_⟩)
  have cw : Cv w y :=
    Foundry.cv_near he cv_const (hw.mono fun hw => by rwa [dist_comm])
  have cv : Cv (rel T w) (rel S y) :=
    (Foundry.soft_charts_cv g he h cw).2.xtail.sub_const focus
  evt [h, cv.ev ((cone_open g.source.weights).eventually_mem hy.1),
    (cw.post continuous_rad.continuousAt).ev (isOpen_Ioo.eventually_mem hy.2)] with k a b
  exact ⟨k.v ▸ a, b⟩

/-- `Free` gives room, using the uniform horizon bounds and soft robustness. -/
lemma free_room (g : S.Good) (hb : 0 < B) :
    ∃ ε > 0, ∃ M : ℝ, ∃ r > 0, ∀ T : Station c, T.Good → Station.soft ε S T →
      ∀ y, Free T B M r y → Room T B y := by
  obtain ⟨ε, hε, C, -, r, hr, wall⟩ := g.winds.horizon_soft
  obtain ⟨M, hM, width⟩ := width g.source.weights hb C
  refine ⟨_, half_pos hε, M, r, hr, fun T tg l y m => ?_⟩
  obtain ⟨δ, hδ, w⟩ := free_robust tg m
  refine ⟨min δ (ε/2), by positivity, fun q qg k z d => ?_⟩
  obtain ⟨hy, rad⟩ := w q (k.mono (min_le_left ..)) z (d.trans (min_le_left ..))
  have e := l.trans (k.mono (min_le_right ..))
  rw [add_halves] at e
  rw [e.v] at width
  refine ⟨rad, ?_, deep qg.source.weights hb width hy⟩
  have a := (wall q qg.winds e (z 0) (rel q z) hy.2.2.2.le).2
  have r0 : X.cons (z 0) (focus + rel q z) = q.orbit.psi z := by
    rw [rel, add_sub_cancel]
    exact (congrArg (fun t => X.cons t (X.tail (q.orbit.psi z))) (q.orbit.psi_time z).symm).trans
      (X.cons_tail _)
  rw [r0, qg.solves.charts.phi_psi, e.v, neg_mul] at a
  by_contra! ge
  have b := neg_le_neg (a ge)
  rw [neg_neg] at b
  exact hy.1.not_ge (b.trans (mul_le_mul_of_nonneg_right hM (qg.source.weights.rho_nonneg _)))

/-- Plant with access, robust to additional messages in K. -/
public theorem marker (g : S.Good) (hb : 0 < B) {K : Set (X 3)}
    (hc : IsCompact K) (off : ∀ y ∈ K, X.tail y ≠ 0) :
    ∃ φ : Source.Profile, Source.Valid φ ∧
      ∃ ε > 0, ∀ T : Station c, T.Good → T.L = S.L → Station.soft ε S T →
        ∀ a : ℝ, a ≠ 0 → tsupport (T.profile - a • φ) ⊆ K →
          ∃ U, Access T B U := by
  obtain ⟨ε, hε, M, r, hr, room⟩ := free_room g hb
  have cw := g.source.weights.rho_reg.continuous
  have m : {z : X 3 | M * rho S.v (X.tail z) < -z 0} ∈ 𝓝 south :=
    (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds (by simp [south])
  obtain ⟨U, sub, i⟩ := island g.source g.pos hc off m
  obtain ⟨φ, p, s⟩ := plant c S.v i.isOpen i.nonempty i.off
  refine ⟨φ, p.valid, ε, hε, fun T tg hl l a ha hs => ⟨U, tg, ?_, ?_⟩⟩
  · rw [l.v, ← hl] at i
    rw [l.v] at p
    exact ⟨_, i.patch tg.source (p.smul ha)
      ((tsupport_smul_subset_right (fun _ => a) φ).trans s) tg.profile hs⟩
  · rw [l.v] at sub
    exact fun t z hz => (light tg hb hr (i.off _ hz) (sub hz) t).mono fun h =>
      room T tg l _ h

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Marker
