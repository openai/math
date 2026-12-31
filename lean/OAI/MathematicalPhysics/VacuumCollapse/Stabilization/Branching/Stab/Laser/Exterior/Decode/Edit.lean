module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Decode.Stage
import Mathlib.Topology.MetricSpace.Contracting
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Implicit
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Decode

open scoped Names

open_stabilization_methods

/-!
# Editing a decoder to align the frame

This is the modulation correction within the slow decoder.
Starting from any smooth rig (smooth field and frame), apply
the local projector `Play.Lock`. We obtain another smooth rig
locked to the exact frame law in the sense of `Rig.Locked`.
The variation is also locked to the linearized law.

At the root, where we were already aligned, the edit is the
identity. Induced on variations at the root that were already
aligned, it is the identity too.

On the wire rays we track exact alignment up to one scalar
first-order equation. Then we differentiate: by construction
with `Green`, both scalar error and its variation vanish.

We also construct the chart motion to follow the frame edits,
and invert by the implicit function theorem.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
section
open SmoothBranching.Extensions
open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Exterior

open _root_.Filter Topology SmoothBranching.Ultra
open scoped _root_.ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {θ : Turf} {B : Board θ}

open _root_.Set Branching.Frame SmoothBranching.Ultra.Frame SmoothBranching.Frame Branching.Wedge SmoothBranching.Wedge Branching.EAlg SmoothBranching.EAlg
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise Cusp.Fast
sb_fix_matrix

private lemma space_pds {g : Bichar.Met} {z : V 4} {l : List (Fin 3)} {x : V 3}
    (hg : ContDiffAt ℝ l.length g (z + txSpace x)) :
    pds l (fun y => g (z + txSpace y)) x =
      pds (l.map Fin.succ) g (z + txSpace x) := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    simp only [pds_cons, List.map_cons]
    have e : pds l (fun y => g (z + txSpace y)) =ᶠ[𝓝 x]
        (fun y => pds (l.map Fin.succ) g (z + txSpace y)) :=
      (((txSpace.continuous.continuousAt (x := x)).const_add z).eventually
        (hg.eventually (by simp))).mono fun y h => ih (h.of_le (by simp))
    have d := (hg.pds (l.map Fin.succ) (m := 1) (by simp [add_comm])).differentiableAt one_ne_zero
    refine e.pd_eq.trans ((DFunLike.congr_fun
      (d.hasFDerivAt.comp x (txSpace.hasFDerivAt.const_add z)).fderiv _).trans ?_)
    exact congrArg (fderiv ℝ (pds _ g) _) (tx_single_succ _ i)

def spatial (a : ℕ) (g : Bichar.Met) (z : V 4) : Tape a :=
  (fun s => pds (s.val.toList.map Fin.succ) g z, pd 0 g z)

lemma spatial_eq {a : ℕ} {g : Bichar.Met} {z : V 4}
    (hg : ContDiffAt ℝ a g z) : spatial a g z = tape a g z := by
  refine Prod.ext (funext fun s => Eq.symm ?_) rfl
  have hs : s.val.toList.length ≤ a := by simpa using (Taylor.mem_through.mp s.property)
  simpa only [map_zero, add_zero] using! (space_pds (x := 0) (l := s.val.toList)
    (z := z) (g := g) (by simpa only [map_zero, add_zero] using hg.of_le (by exact_mod_cast hs)))

def Wire.tape (w : Wire θ (V 4) (Mat 4 4)) : Wire θ (V 4) (Tape θ.a) :=
  (Wire.pi (fun s : Taylor.through _ θ.a => w.dlist (s.val.toList.map Fin.succ))).prod (w.dpd 0)

lemma Smooth.tape {w : Wire θ (V 4) (Mat 4 4)} (h : Smooth B w) : Smooth B w.tape :=
  .prod (.pi fun _ => h.dlist _) (h.dlist [0])

open SmoothBranching.Play

-- Shortcuts for repeated instance synthesis on stamps.

@[reducible] local instance (priority := high) stampGroup {a : ℕ} :
    NormedAddCommGroup (Lock.Stamp a) := inferInstance

@[reducible] local instance (priority := high) stampSpace {a : ℕ} :
    NormedSpace ℝ (Lock.Stamp a) := inferInstance

@[reducible] local instance (priority := high) stampTopology {a : ℕ} :
    TopologicalSpace (Lock.Stamp a) := inferInstance

local notation "R" => Lock.reader θ.a

lemma decode_cd : ContDiff ℝ ∞ Reduced.decode :=
  contDiff_iff_contDiffAt.mpr fun _ => Reduced.decode_cd contDiffAt_id

lemma Stage.large [Cusp.Engine] [Tracks] (h : Stage B) : 2 ≤ θ.a :=
  h.rates.large.trans' (by decide)

lemma Stage.lock [Cusp.Engine] [Tracks] [Lock.API] (h : Stage B) : (R).Good :=
  Lock.good h.large

lemma Trace.slice {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {w : Wire θ X Y} {q : Probe θ} (h : Trace w q) (i x) (n : ℕ) :
    ∀ᶠ p in 𝓝 (0,x), ContDiffAt ℝ n (w.ray q i p.1) p.2 := by
  filter_upwards [((h.cd i x).of_le (m := n)
    (WithTop.coe_le_coe.mpr le_top)).eventually (by simp)] with p c
  exact c.comp (f := fun x => (p.1, x)) _ (contDiffAt_const.prodMk contDiffAt_id)

namespace Rig

variable (r : Rig B)

def met := r.u.post Reduced.decode

def rates (B : Board θ) : Frame.Rates := B.τ.rates

def stamp : Wire θ ℝ (Lock.Stamp θ.a) :=
  (r.met.tape.tip r.f).prod ((r.met.dx.tip r.f).prod
    (r.f.prod (standing fun _ => rates B)))

def pop := r.stamp.post fun p => factory (p.1, p.2.2.2, p.2.2.1)

def defect := r.f.dt.sub r.pop

lemma met_seed (s) : (r.seed s).met = r.met.read s := by
  funext z
  rw [Cusp.Input.met, seed_u]
  rfl

lemma dmet_push (q i) : (r.seed q.s).dmet (r.push q i) = r.met.d q i := by
  funext z
  rw [Cusp.Input.dmet, seed_u, push_u]
  rfl

variable {r}

lemma Ready.met (a : r.Ready) : Smooth B r.met :=
  a.u.post_global decode_cd

lemma Ready.stamp (a : r.Ready) : Smooth B r.stamp :=
  (a.met.tape.tip a.f).prod ((a.met.dx.tip a.f).prod
    (a.f.prod (smooth_const _ _)))

lemma stamp_view {s : Slow θ} (g : ContDiff ℝ ∞ (r.met.read s)) (t) :
    r.stamp.read s t = Lock.stamp (r.met.read s) (rates B) (r.f.read s) t :=
  Prod.ext (spatial_eq (g.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))) rfl

/-- To invoke smoothness of the lock on a compact set we want valid
stamps. Validity need not be open, but we can impose a closed condition
on the value recovered from the tape. -/
def extract {a : ℕ} (p : Lock.Stamp a) := (fake p.1 0, p.2.2.1)

lemma extract_cont (a : ℕ) : Continuous (extract (a := a)) :=
  (((Taylor.unpackL (sp 0)).continuous.comp continuous_fst.fst).add
    ((continuous_const (y := (0:ℝ))).smul continuous_fst.snd)).prodMk continuous_snd.snd.fst

section
variable [Cusp.Engine] [Tracks] [InstantAPI]

lemma Ready.stamp_safe (a : r.Ready) (h : Stage B) :
    ∃ K : Set (Lock.Stamp θ.a), IsCompact K ∧ (∀ p ∈ K, p.OK) ∧
      ∀ᶠ q in seen B, ∀ t, r.stamp.read q.s t ∈ K := by
  obtain ⟨_, k, s⟩ := a.stamp.reg.compact
  obtain ⟨_, u, vu, su⟩ := a.safe h
  obtain ⟨_, f, vf, sf⟩ := a.frame_safe h
  refine ⟨_, k.inter_right (((u.image decode_cd.continuous).prod f).isClosed.preimage
    (extract_cont _)), ?_, ?_⟩
  · rintro p ⟨-, ⟨x,hx,e⟩, hy⟩
    exact ⟨show Sliced (extract p).1 from e ▸ (Reduced.sliced_decode _).mpr (vu hx), (vf hy).1⟩
  · filter_upwards [s, su, sf, a.met.reg.seen_cd] with q s su sf g
    intro t
    refine ⟨s t, ?_⟩
    rw [stamp_view g]
    exact ⟨⟨_, su _, (fake_tape θ.a (r.met.read q.s) ((r.f.read q.s t).pt t)).symm⟩, sf t⟩

lemma Ready.pop (a : r.Ready) (h : Stage B) : Smooth B r.pop := by
  obtain ⟨_, k, v, s⟩ := a.stamp_safe h
  exact a.stamp.post k s (fun p hp =>
    (cd_factory h.large (v p hp).1 _ (v p hp).2).comp p
      (contDiffAt_fst.prodMk (contDiffAt_snd.snd.snd.prodMk contDiffAt_snd.snd.fst)))

lemma Ready.defect (a : r.Ready) (h : Stage B) : Smooth B r.defect :=
  a.f.dt.sub (a.pop h)

end

/-! ## Identifying the defect

Along a wire ray and locally in time, we can identify wire values with
exact frame data. This gives the defect test for alignment.
-/

structure Scene (r : Rig B) (q : Probe θ) (i : Bool) (y t : ℝ) : Prop where
  good : Frame.Good (r.met.ray q i y) t (r.f.ray q i y t)
  diff : DifferentiableAt ℝ (r.f.ray q i y) t

namespace Scene

variable {q : Probe θ} {i : Bool} {y t : ℝ}

lemma cd (v : Scene r q i y t) :
    ContDiffAt ℝ θ.a (r.met.ray q i y) ((r.f.ray q i y t).pt t) :=
  v.good.cd.of_le (by exact_mod_cast Nat.le_add_right _ _)

lemma stamp (v : Scene r q i y t) :
    r.stamp.ray q i y t = Lock.stamp (r.met.ray q i y) (rates B) (r.f.ray q i y) t :=
  Prod.ext (spatial_eq v.cd) rfl

variable [InstantAPI]

lemma stamp_ok (v : Scene r q i y t) : (r.stamp.ray q i y t).OK := by
  rw [v.stamp]
  exact Lock.stamp_ok v.good _

lemma pop (v : Scene r q i y t) (ha : 2 ≤ θ.a) :
    r.pop.ray q i y t = field (r.met.ray q i y) (rates B) t (r.f.ray q i y t) := by
  change (fun p : Lock.Stamp θ.a => factory (p.1, p.2.2.2, p.2.2.1)) (r.stamp.ray _ _ _ _) = _
  rw [v.stamp]
  exact factory_tape ha v.good.ok v.good.reg.sliced_near.self_of_nhds v.cd _

end Scene

variable {q : Probe θ} {i : Bool} {t : ℝ}

lemma tip_cont (f : Trace r.f q) (i t) :
    ContinuousAt (fun p : ℝ × ℝ => (r.f.ray q i p.1 p.2).pt p.2) (0,t) := by
  simp only [← tip_add]
  exact (txTime.continuous.continuousAt.comp continuousAt_snd).add
    ((tipMove _).continuous.continuousAt.comp (f.cd i t).continuousAt)

lemma ray_scene (f : Trace r.f q) (m : Trace r.met q) (u : Trace r.u q)
    (ok : (r.f.read q.s t).OK) (g : ∀ z, Reduced.Good (r.u.read q.s z)) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (0,t), Scene r q i p.1 p.2 := by
  let z := (r.f.ray q i 0 t).pt t
  have sl : ∀ᶠ p in 𝓝 (0,z), Sliced (r.met.ray q i p.1 p.2) := by
    have h : Reduced.Good (r.u.ray q i 0 z) := (u.zero i).symm ▸ g z
    exact ((u.cd i z).continuousAt.eventually
      (Reduced.isOpen_good.eventually_mem h)).mono fun _ h => (Reduced.sliced_decode _).mpr h
  have o : (r.f.ray q i 0 t).OK := (f.zero i).symm ▸ ok
  filter_upwards [
    (f.cd i t).continuousAt.eventually o.eventually,
    f.slice i t 1,
    (continuousAt_fst.prodMk (tip_cont f i t)).eventually
      ((m.slice i z (θ.a+2)).and sl.eventually_nhds)
  ] with p hp df pair
  exact ⟨⟨hp, ⟨pair.1.of_le (by exact_mod_cast Nat.le_add_left ..),
    (continuousAt_const.prodMk continuousAt_id).eventually pair.2⟩, pair.1⟩,
    df.differentiableAt (by simp)⟩

section
variable [Cusp.Engine] [Tracks]

lemma Ready.scene (a : r.Ready) (h : Stage B) :
    ∀ᶠ q in seen B, ∀ i t, ∀ᶠ p in 𝓝 (0,t), Scene r q i p.1 p.2 := by
  obtain ⟨_, -, vf, sf⟩ := a.frame_safe h
  obtain ⟨_, -, vu, su⟩ := a.safe h
  filter_upwards [a.f.trace, a.met.trace, a.u.trace, sf, su] with q f m u k g
  exact fun i t => ray_scene f m u (vf (k t)).1 (fun z => vu (g z))

variable [InstantAPI]

lemma Ready.pop_eq (a : r.Ready) (h : Stage B) :
    ∀ᶠ q in seen B, ∀ t,
      r.pop.read q.s t = field (r.met.read q.s) (rates B) t (r.f.read q.s t) ∧
      ∀ i, r.pop.d q i t =
        lin (r.met.read q.s) (rates B) t (r.f.read q.s t) (r.met.d q i) 0 (r.f.d q i t) := by
  filter_upwards [a.scene h, (a.pop h).trace, a.met.trace, a.f.trace] with q sc p m f
  intro t
  refine ⟨?_, fun i => ?_⟩
  · rw [← p.zero false, ← m.zero false, ← f.zero false]
    exact (sc _ t).self_of_nhds.pop h.large
  · rw [← m.zero i, ← f.zero i]
    refine (p.spec i t).unique ((field_path_deriv h.large (sc i t).self_of_nhds.good
      ((m.cd i _).of_le (WithTop.coe_le_coe.mpr le_top)) (.of_forall (m.spec i))
      (f.spec i t) (hasDerivAt_const ..)).congr_of_eventuallyEq ?_)
    exact ((continuousAt_id.prodMk continuousAt_const).eventually (sc i t)).mono
      fun _ v => v.pop h.large

lemma Ready.framed_iff (a : r.Ready) (h : Stage B) :
    ∀ᶠ q in seen B, (r.seed q.s).Framed univ ↔ r.defect.read q.s = 0 := by
  filter_upwards [a.pop_eq h, a.f.reg.seen_cd] with q p f
  change _ ↔ deriv (r.f.read q.s) - r.pop.read q.s = 0
  rw [sub_eq_zero, Cusp.Input.Framed, met_seed]
  refine ⟨fun k => funext fun t => ((k t trivial).deriv.trans (p t).1.symm),
    fun k t _ => ?_⟩
  have e := ((f.differentiable (by simp)) t).hasDerivAt
  rw [k, (p t).1] at e
  exact e

lemma Ready.aligned_iff (a : r.Ready) (h : Stage B) :
    ∀ᶠ q in seen B, r.Aligned q ↔ r.defect.read q.s = 0 ∧ r.defect.d q = 0 := by
  filter_upwards [a.framed_iff h, a.pop_eq h, a.f.reg.seen_cd_d, a.f.reg.d_dt] with q fr p f d
  change _ ↔ _ ∧ r.f.dt.d q - r.pop.d q = 0
  rw [← fr, sub_eq_zero, d]
  refine ⟨fun k => ⟨k.frame, funext fun i => funext fun t => ?_⟩,
    fun k => ⟨k.1, fun i t _ => ?_⟩⟩
  · have w := (k.var i t trivial).deriv
    rw [met_seed, dmet_push] at w
    exact w.trans ((p t).2 i).symm
  · rw [met_seed, dmet_push]
    have w := ((f i).differentiable (by simp) t).hasDerivAt
    rw [show deriv _ = _ from congrFun k.2 i, (p t).2] at w
    exact w

omit [InstantAPI] in
lemma Ready.framed_zero [Cusp.LocatorAPI] (a : r.Ready) (h : Stage B) :
    (r.seed 0).Framed univ := by
  rw [a.seed_zero]
  exact h.primer_lamp.framed

lemma Ready.defect_zero [Cusp.LocatorAPI] (a : r.Ready) (h : Stage B) :
    r.defect.read 0 = 0 :=
  (seen_origin (a.framed_iff h)).mp (a.framed_zero h)

end

/-! ## Modulation signal -/

variable (r)

def drive := (r.stamp.prod r.defect).post (R).drive

def rate (B : Board θ) := Lock.gap (rates B)

def auxV := r.drive.green B.P (rate B)

def signal : Wire θ ℝ (Lock.Signal θ.a) :=
  r.stamp.prod (r.defect.prod r.auxV)

def Safe {a : ℕ} (σ : Lock.Signal a) : Prop :=
  σ.1.OK ∧ σ ∈ interior (Lock.reader a).safe

section
variable {r} [Cusp.Engine] [Tracks] [InstantAPI] [Lock.API]

lemma Ready.drive (a : r.Ready) (h : Stage B) : Smooth B r.drive := by
  obtain ⟨_, k, v, s⟩ := a.stamp_safe h
  obtain ⟨_, k', s'⟩ := (a.defect h).reg.compact
  exact (a.stamp.prod (a.defect h)).post (k.prod k')
    ((s.and s').mono fun _ w t => ⟨w.1 t, w.2 t⟩)
    (fun _ hp => h.lock.drive_cd (v _ hp.1) _)

lemma Ready.auxV (a : r.Ready) (h : Stage B) : Smooth B r.auxV :=
  (a.drive h).green h.gap

lemma Ready.signal (a : r.Ready) (h : Stage B) : Smooth B r.signal :=
  a.stamp.prod ((a.defect h).prod (a.auxV h))

omit [InstantAPI] in
lemma resting (h : Stage B) {s : Slow θ} (e : r.defect.read s = 0) (t) :
    r.signal.read s t = (r.stamp.read s t, 0, 0) := by
  have d : r.drive.read s = 0 := by
    funext u
    change (R).drive (_, r.defect.read s u) = _
    rw [e]
    exact h.lock.drive_zero _
  have v : r.auxV.read s = 0 := green_zero _ _ d
  exact Prod.ext rfl (Prod.ext (congrFun e t) (congrFun v t))

lemma Ready.signal_safe [Cusp.LocatorAPI] (a : r.Ready) (h : Stage B) :
    ∃ K : Set (Lock.Signal θ.a), IsCompact K ∧ (∀ σ ∈ K, Safe σ) ∧
      ∀ᶠ q in seen B, ∀ t, r.signal.read q.s t ∈ K := by
  obtain ⟨_, k, v, s⟩ := a.stamp_safe h
  obtain ⟨_, k', v', s'⟩ := (a.signal h).reg.safe
    (k.prod (isCompact_singleton (x := ((0,0) : Slot θ.a × ℝ))))
    (isOpen_interior (s := (R).safe)) (by
      rintro ⟨p,x⟩ ⟨hp,rfl⟩
      exact mem_interior_iff_mem_nhds.mpr (h.lock.safe_mem (v p hp)))
    (fun t => by rw [resting h (a.defect_zero h)]; exact ⟨seen_origin s t, rfl⟩)
  exact ⟨_, k'.inter_right (k.isClosed.preimage continuous_fst),
    fun _ h => ⟨v _ h.2, v' h.1⟩,
    (s'.and s).mono fun _ h t => ⟨h.1 t, h.2 t⟩⟩

end

/-! ## Metric update

Only needed near the tip; cut off using the board lamp.
-/

def light (B : Board θ) (z : V 4) := Real.smoothTransition (2 * B.lamp z)

def key (B : Board θ) (z : V 4) := (light B z, light B z • sp z)

lemma key_off (h : B.Axle) {z : V 4} (hz : z ∉ B.chip) : key B z = 0 := by
  simp [key, light, h.lamp_off hz]

lemma smooth_key (h : B.Axle) : Smooth B (standing (key B)) := by
  have p : Function.Periodic (key B) (tx B.P 0) :=
    fun z => by simp only [key, light, h.lamp_per z, sp_add, sp_tx, add_zero]
  have c : ContDiff ℝ ∞ (light B) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul h.lamp_cd)
  have k : ContDiff ℝ ∞ (key B) := c.prodMk (c.smul (spCLM _).contDiff)
  refine smooth_standing B p fun z => ?_
  by_cases hz : Ev (z ∈ B.chip)
  · exact periodic_jet _ k p h.P_pos (hz.mono fun hz => h.chip_sp hz)
  exact AllJetAt.zero.congr ((ev_not.mpr hz).mono fun hz =>
    (h.closed.isOpen_compl.eventually_mem hz).mono fun _ => key_off h)

lemma lamp_tip (h : B.Axle) (t) : B.lamp ((B.frame t).pt t) = 1 := by
  have x : B.lamp (Frame.chart B.frame (tx t 0)) = 1 :=
    h.X_box_lamp (by rw [sp_tx]; exact h.zero_box)
  rwa [Frame.chart_tx] at x

lemma Ready.lit {r : Rig B} (a : r.Ready) (h : B.Axle) :
    ∀ᶠ q in seen B, ∀ t, 1/2 < B.lamp ((r.f.read q.s t).pt t) := by
  have l : Smooth B (standing B.lamp) := smooth_standing B h.lamp_per (h.lamp_jet _)
  filter_upwards [(l.tip a.f).reg.near (δ := 1/2) (by norm_num)] with q n
  intro t
  have e := n t
  change dist (B.lamp _) (B.lamp ((r.f.read 0 t).pt t)) < _ at e
  rw [a.f0, lamp_tip h, Real.dist_eq, abs_lt] at e
  linarith

/-- Paint in the locked metric near the frame. Use a difference at the level
of encoded metrics, so vanishing tilt implies zero correction even for inputs
outside the good set. -/
def paint {a : ℕ} (p : Lock.Signal a × Ten ℝ × (ℝ × V 3)) :=
  p.2.1 + p.2.2.1 • (Reduced.encode
    (pull (Reduced.decode p.2.1) ((Lock.reader a).tilt (p.1, p.2.2.2))) -
    Reduced.encode (Reduced.decode p.2.1))

def angle := r.signal.post (R).angle

def spin (a : ℕ) : ℝ →L[ℝ] Slot a :=
  ContinuousLinearMap.single ℝ (fun _ : Frame.Mode a => ℝ) Frame.Mode.spin

def edit : Rig B where
  u := (r.signal.onClock.prod (r.u.prod (standing (key B)))).post paint
  f := r.f.add (r.angle.clm (spin _))

section
variable {r} [Cusp.Engine] [Tracks] [Lock.API]

lemma paint_rest (h : Stage B) (p : Lock.Stamp θ.a) (x k) :
    paint ((p, 0, 0), x, k) = x := by
  simp [paint, h.lock.tilt_zero, pull]

lemma paint_cd (h : Stage B) {σ : Lock.Signal θ.a} (s : Safe σ) {x} (g : Reduced.Good x)
    (k) : ContDiffAt ℝ ∞ paint (σ, x, k) := by
  have l := h.lock.tilt_cd s.1 (interior_subset s.2) k.2
  have t := l.comp (σ, x, k) (contDiffAt_fst.prodMk contDiffAt_snd.snd.snd)
  have p := h.lock.sliced_tilt s.1 (interior_subset s.2) ((Reduced.sliced_decode x).mpr g) k.2
  exact contDiffAt_snd.fst.add (contDiffAt_snd.snd.fst.smul
    ((Reduced.encode_cd ((t.matrix_transpose.matrix_mul
      (Reduced.decode_cd contDiffAt_snd.fst)).matrix_mul t)
      p).sub (Reduced.encode_cd (Reduced.decode_cd contDiffAt_snd.fst)
        ((Reduced.sliced_decode x).mpr g))))

lemma edit_rest (h : Stage B) {s : Slow θ} (e : r.defect.read s = 0) :
    r.edit.u.read s = r.u.read s ∧ r.edit.f.read s = r.f.read s := by
  constructor
  · funext z
    change paint (r.signal.read s (z 0), _, _) = _
    rw [resting h e, paint_rest h]
  · funext t
    change r.f.read s t + spin _ ((R).angle (r.signal.read s t)) = _
    rw [resting h e, h.lock.angle_zero, map_zero, add_zero]

variable [InstantAPI] [Cusp.LocatorAPI]

lemma Ready.angle (a : r.Ready) (h : Stage B) : Smooth B r.angle := by
  obtain ⟨_, k, v, s⟩ := a.signal_safe h
  exact (a.signal h).post k s fun _ x =>
    h.lock.angle_cd (v _ x).1 (interior_subset (v _ x).2)

lemma Ready.edit (a : r.Ready) (h : Stage B) : r.edit.Ready := by
  have e := edit_rest h (a.defect_zero h)
  refine ⟨?_, a.f.add ((a.angle h).clm _), e.1.trans a.u0, e.2.trans a.f0⟩
  obtain ⟨_, ks, vs, ss⟩ := a.signal_safe h
  obtain ⟨_, ku, vu, su⟩ := a.safe h
  have k := smooth_key h.axle
  obtain ⟨_, kk, sk⟩ := k.reg.compact
  exact ((a.signal h).onClock.prod (a.u.prod k)).post (ks.prod (ku.prod kk))
    ((ss.and (su.and sk)).mono fun _ b z => ⟨b.1 _, b.2.1 z, b.2.2 z⟩)
    (fun _ hp => paint_cd h (vs _ hp.1) (vu hp.2.1) _)

lemma Ready.edit_off (a : r.Ready) (h : Stage B) :
    ∀ᶠ q in seen B, ∀ z ∉ B.chip, r.edit.u.read q.s z = r.u.read q.s z ∧
      ∀ i, r.edit.u.d q i z = r.u.d q i z := by
  filter_upwards [a.u.trace, (a.edit h).u.trace] with q u v
  intro z hz
  have e i y : r.edit.u.ray q i y z = r.u.ray q i y z := by
    change _ + (key B z).1 • _ = _
    rw [key_off h.axle hz, Prod.fst_zero, zero_smul, add_zero]
    rfl
  exact ⟨by rw [← u.zero false, ← v.zero false, e],
    fun i => (v.spec i z).unique ((u.spec i z).congr_of_eventuallyEq (.of_forall (e i)))⟩

end

/-! ### Identity on aligned variations -/

private lemma tangent {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {x v : X} {w : Y} {f : X → Y}
    (h : ContDiffAt ℝ ∞ f x) (y : Y) (k : ∀ t : ℝ, f (x + t • v) = y + t • w) :
    fderiv ℝ f x v = w := by
  have d : HasDerivAt (fun t : ℝ => y + t • w) w 0 := by
    simpa using! ((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add y
  exact HasDerivAt.unique ((h.differentiableAt (by simp)).hasFDerivAt.hasLineDerivAt v)
    (d.congr_of_eventuallyEq (.of_forall k))

variable {r}

section
variable [Cusp.Engine] [Tracks] [Lock.API]

lemma resting_d (h : Stage B) (v : ∀ t, Safe (r.signal.read q.s t))
    (e : r.defect.read q.s = 0) (d : r.defect.d q = 0) (i t) :
    r.signal.d q i t = (r.stamp.d q i t, 0, 0) := by
  have hd : r.drive.d q = 0 := by
    funext i t
    change fderiv ℝ (R).drive (_, r.defect.read q.s t) (_, r.defect.d q i t) = 0
    rw [e, d]
    refine tangent (h.lock.drive_cd (v t).1 _) 0 (fun x => ?_)
    simp [h.lock.drive_zero]
  have hv : r.auxV.d q = 0 := green_d_zero _ _ hd
  exact Prod.ext rfl (Prod.ext (congrFun (congrFun d i) t) (congrFun (congrFun hv i) t))

lemma Ready.edit_d [InstantAPI] [Cusp.LocatorAPI] (a : r.Ready) (h : Stage B) :
    ∀ᶠ q in seen B, r.Aligned q →
      r.edit.u.d q = r.u.d q ∧ r.edit.f.d q = r.f.d q := by
  obtain ⟨_, -, v, s⟩ := a.signal_safe h
  obtain ⟨_, -, vu, su⟩ := a.safe h
  filter_upwards [s, su, a.aligned_iff h] with q s u test
  have k t := v _ (s t)
  intro b
  obtain ⟨e,d⟩ := test.mp b
  constructor
  · funext i z
    change fderiv ℝ paint (r.signal.read q.s (z 0), _, _) (r.signal.d q i (z 0), r.u.d q i z, _) = _
    refine tangent (paint_cd h (k _) (vu (u z)) _) (r.u.read q.s z) (fun x => ?_)
    rw [resting h e, resting_d h k e d]
    simp [paint_rest h]
  · funext i t
    change r.f.d q i t + spin _ (r.angle.d q i t) = _
    have z : r.angle.d q i t = 0 := by
      change fderiv ℝ (R).angle (r.signal.read q.s t) (r.signal.d q i t) = 0
      refine tangent (h.lock.angle_cd (k t).1 (interior_subset (k t).2)) 0 (fun x => ?_)
      rw [resting h e, resting_d h k e d]
      simp [h.lock.angle_zero]
    rw [z, map_zero, add_zero]

end

/-! ### Exact ray identity -/

def scalar (r : Rig B) :=
  (r.auxV.dt.add (r.auxV.clm (rate B • ContinuousLinearMap.id ℝ ℝ))).sub r.drive

structure Beat (r : Rig B) (q : Probe θ) (i : Bool) (y t : ℝ) : Prop where
  scene : Scene r q i y t
  edit : Scene r.edit q i y t
  diff : DifferentiableAt ℝ (r.auxV.ray q i y) t
  lit : 1/2 < B.lamp ((r.f.ray q i y t).pt t)
  safe : r.signal.ray q i y t ∈ (R).safe

section
variable [InstantAPI] {y : ℝ}

lemma Scene.defect (v : Scene r q i y t) (ha : 2 ≤ θ.a) :
    r.defect.ray q i y t =
      Lock.defect (r.met.ray q i y) (rates B) (r.f.ray q i y) t :=
  congrArg (_ - ·) (v.pop ha)

lemma Beat.signal (k : Beat r q i y t) (ha : 2 ≤ θ.a) :
    r.signal.ray q i y t =
      Lock.signal (r.met.ray q i y) (rates B) (r.f.ray q i y) (r.auxV.ray q i y) t :=
  Prod.ext k.scene.stamp (Prod.ext (k.scene.defect ha) rfl)

variable [Cusp.Engine] [Tracks] [Lock.API]

lemma beat_metric (h : Stage B) (b : ∀ᶠ u in 𝓝 t, Beat r q i y u) :
    ∀ᶠ z in 𝓝 ((r.f.ray q i y t).pt t),
      r.edit.met.ray q i y z =
        pull (r.met.ray q i y z) ((R).tilt (Lock.signal (r.met.ray q i y)
          (rates B) (r.f.ray q i y) (r.auxV.ray q i y) (z 0), sp z)) := by
  have k := b.self_of_nhds
  have c : Tendsto (fun z : V 4 => z 0) (𝓝 ((r.f.ray q i y t).pt t)) (𝓝 t) :=
    (continuous_apply _).continuousAt
  filter_upwards [c.eventually b, k.scene.good.reg.sliced_near,
    h.axle.lamp_cd.continuous.continuousAt.eventually (lt_mem_nhds k.lit)]
    with z v sz l
  have e : key B z = (1, sp z) := by
    rw [key, light, Real.smoothTransition.one_of_one_le, one_smul]
    linarith
  rw [← v.signal h.large]
  change Reduced.decode (paint (r.signal.ray q i y (z 0), r.u.ray q i y z, key B z)) = _
  rw [e]
  have g : Reduced.Good (r.u.ray q i y z) := (Reduced.sliced_decode _).mp sz
  simp only [paint, one_smul, Reduced.encode_decode g, add_sub_cancel]
  have hp : (r.signal.ray q i y (z 0)).1.OK := v.scene.stamp_ok
  exact Reduced.decode_encode_sliced (h.lock.sliced_tilt hp v.safe sz (sp z))

lemma beat_lock (h : Stage B) (b : ∀ᶠ u in 𝓝 t, Beat r q i y u) :
    r.edit.defect.ray q i y t =
      spin _ ((R).weight (r.stamp.ray q i y t) * r.scalar.ray q i y t) := by
  have k := b.self_of_nhds
  have w := h.lock.locks (r := rates B)
    (b.mono fun _ v => v.scene.good) k.edit.good k.scene.diff k.edit.diff k.diff
    (b.mono fun _ v => (v.signal h.large) ▸ v.safe)
    (b.mono fun _ v => by rw [← v.signal h.large]; rfl)
    (beat_metric h b)
  rw [← k.scene.stamp, ← k.scene.defect h.large] at w
  rw [k.edit.defect h.large, Lock.defect, w, Slot.addSpin, add_sub_cancel_left]
  rfl

lemma Ready.scalar (a : r.Ready) (h : Stage B) :
    ∀ᶠ q in seen B, Trace r.scalar q ∧ r.scalar.read q.s = 0 ∧ r.scalar.d q = 0 := by
  have v := a.auxV h
  have s : Smooth B r.scalar := (v.dt.add (v.clm _)).sub (a.drive h)
  filter_upwards [
    s.trace, v.reg.d_dt, (a.drive h).green_eq h.gap, (a.drive h).green_d_eq h.gap
  ] with q t d e g
  refine ⟨t, funext fun x => sub_eq_zero.mpr (e x), ?_⟩
  funext i x
  change r.auxV.dt.d q i x + rate B * r.auxV.d q i x - r.drive.d q i x = 0
  rw [d]
  exact sub_eq_zero.mpr (g i x)

variable [Cusp.LocatorAPI]

lemma Ready.beat (a : r.Ready) (h : Stage B) :
    ∀ᶠ q in seen B, ∀ i t, ∀ᶠ p in 𝓝 (0,t), Beat r q i p.1 p.2 := by
  obtain ⟨_, -, ok, safe⟩ := a.signal_safe h
  filter_upwards [
    safe, (a.signal h).trace, a.scene h, (a.edit h).scene h, (a.auxV h).trace,
    a.f.trace, a.lit h.axle
  ] with q s k r₀ r₁ v f l
  intro i t
  have p : 1/2 < B.lamp ((r.f.ray q i 0 t).pt t) := by rw [f.zero]; exact l t
  have b : r.signal.ray q i 0 t ∈ interior (R).safe := by
    rw [k.zero]
    exact (ok _ (s t)).2
  filter_upwards [
    r₀ i t, r₁ i t, v.slice i t 1,
    (h.axle.lamp_cd.continuous.continuousAt.comp (tip_cont f i t)).eventually (lt_mem_nhds p),
    (k.cd i t).continuousAt.eventually (isOpen_interior.eventually_mem b)
  ] with _ m n d x u
  exact ⟨m, n, d.differentiableAt (by simp), x, interior_subset u⟩

theorem Ready.locked (a : r.Ready) (h : Stage B) : r.edit.Locked := by
  have c := a.edit h
  refine ⟨c, ?_⟩
  filter_upwards [
    c.aligned_iff h, (c.defect h).trace, a.scalar h, a.beat h, a.stamp.trace
  ] with q test d g b s
  have v (i t) : ∀ᶠ y in 𝓝 0, r.edit.defect.ray q i y t =
      spin _ ((R).weight (r.stamp.ray q i y t) * r.scalar.ray q i y t) := by
    filter_upwards [
      (continuousAt_id.prodMk continuousAt_const).eventually (b i t).eventually_nhds
    ] with y hy
    exact beat_lock h ((continuousAt_const.prodMk continuousAt_id).eventually hy)
  have z i t : r.scalar.ray q i 0 t = 0 := by rw [g.1.zero, g.2.1]; rfl
  refine test.mpr ⟨?_, ?_⟩
  · funext t
    rw [← d.zero false, (v _ _).self_of_nhds, z, mul_zero, map_zero]
    rfl
  · funext i t
    have c₀ := h.lock.weight_cd (b i t).self_of_nhds.scene.stamp_ok
    have c₁ := ((c₀.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0
      (s.spec i t)).mul (g.1.spec i t)
    rw [z, g.2.2, Pi.zero_apply, Pi.zero_apply, mul_zero, mul_zero, add_zero] at c₁
    have c₂ := (spin θ.a).hasFDerivAt.comp_hasDerivAt 0 c₁
    rw [map_zero] at c₂
    exact (d.spec i t).unique (c₂.congr_of_eventuallyEq (v i t))

end

end Rig

/-! ## Feeding the lock from raw inputs

This completes the smooth core of the decoder. The interface
`Perfect` includes a root variation criterion: recovery of any
solution of the slot law given shadow and frame inputs.
-/

open Branching.Cusp SmoothBranching.Cusp

def raw (B : Board θ) : Rig B where
  u := (standing (primer B).u.uncurry).add (shadow θ)
  f := (standing B.frame).add (motion θ)

lemma raw_du (B : Board θ) (q i) : (raw B).u.d q i = (q.v i).shadow :=
  zero_add _

lemma raw_df (B : Board θ) (q i) : (raw B).f.d q i = (q.v i).frame :=
  zero_add _

variable [Engine]

lemma Stage.primer_smooth [Tracks] (h : Stage B) : Smooth B (standing (primer B).u.uncurry) :=
  smooth_standing B (ground_periodic.mpr h.stats.periodic.u)
    (fun z => h.primed.base.smooth z (.of_forall trivial))

lemma Stage.frame_smooth [Tracks] (h : Stage B) : Smooth B (standing B.frame) :=
  smooth_standing B h.axle.frame_per (fun t => (h.sounds.slots t).fst)

lemma Stage.raw_ready [Tracks] (h : Stage B) : (raw B).Ready :=
  ⟨h.primer_smooth.add (smooth_shadow B), h.frame_smooth.add (smooth_motion B),
    add_zero _, add_zero _⟩

namespace Rig

/-- Slot law solution on a probe variation at the root. -/
structure Solo (B : Board θ) (q : Probe θ) (v : Duo (Cusp.Input θ)) : Prop where
  base : q.s = 0
  r (i) : (v i).r = 0
  s (i) : (v i).s = 0
  u (i) : (v i).u.uncurry = (q.v i).shadow
  f (i) : (v i).frame = (q.v i).frame
  echo : Repeats q.z B.P univ (fun i => (v i).wave)
  law (i) : (primer B).DLaw (v i) univ

structure Perfect (r : Rig B) : Prop extends r.Locked where
  off : ∀ᶠ q in seen B, ∀ z ∉ B.chip,
    r.u.read q.s z = (primer B).u.uncurry z + q.s.shadow z ∧
    ∀ i, r.u.d q i z = (q.v i).shadow z
  restore : ∀ᶠ q in seen B, ∀ v, Solo B q v → ∀ i, r.dplay q i = v i

variable {q : Probe θ} {v : Duo (Cusp.Input θ)}

lemma Solo.eq (s : Solo B q v) (r : Rig B) (i)
    (du : r.u.d q i = (q.v i).shadow) (df : r.f.d q i = (q.v i).frame) :
    (r.push q i).setWave (v i).wave = v i := by
  refine Prod.ext (s.r i).symm (Prod.ext (s.s i).symm (Prod.ext ?_ ?_))
  · change Ground.curry (r.u.d q i) = _
    rw [du, ← s.u, Ground.curry_uncurry]
  · exact funext fun t => Prod.ext (congrFun (df.trans (s.f i).symm) t) rfl

variable [Tracks] [LocatorAPI]

lemma solo_aligned (h : Stage B) :
    ∀ᶠ q in seen B, ∀ v, Solo B q v → (raw B).Aligned q := by
  filter_upwards [h.raw_ready.push_class] with q c
  intro v s
  refine ⟨by rw [s.base]; exact h.raw_ready.framed_zero h, fun i => ?_⟩
  have l := s.law i
  rw [← s.eq _ i (raw_du ..) (raw_df ..)] at l
  rw [s.base, h.raw_ready.seed_zero]
  exact l.dframed h.primer_lamp.toBase ⟨(c i _).s, (c i _).u⟩ h.valid

variable [TwistAPI] [CastAPI]

lemma Locked.restore {r : Rig B} (a : r.Locked) (h : Stage B) :
    ∀ᶠ q in seen B, ∀ v, Solo B q v →
      (∀ i, r.u.d q i = (q.v i).shadow) →
      (∀ i, r.f.d q i = (q.v i).frame) →
      ∀ i, r.dplay q i = v i := by
  filter_upwards [a.cast h] with q c
  intro v s u f i
  have e i := s.eq r i (u i) (f i)
  have w : (fun i => (v i).wave) = r.wave.d q := by
    refine (c.iff _).mp ⟨s.echo, fun i => ?_⟩
    rw [e, s.base, a.play_zero h]
    exact s.law i
  rw [dplay, ← w]
  exact e i

theorem perfect [InstantAPI] [Lock.API] (h : Stage B) :
    (raw B).edit.Perfect := by
  have k := h.raw_ready.locked h
  refine ⟨k, ?_, ?_⟩
  · filter_upwards [h.raw_ready.edit_off h] with q e
    exact fun z hz => ⟨(e z hz).1, fun i => by rw [(e z hz).2, raw_du]⟩
  · filter_upwards [solo_aligned h, h.raw_ready.edit_d h, k.restore h] with q b d t
    intro v s
    have e := d (b _ s)
    exact t _ s (by intro; rw [e.1, raw_du]) (by intro; rw [e.2, raw_df])

end Rig

end

/-! ## Inverting chart motions -/

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Exterior

open Filter Topology SmoothBranching.Ultra Function Branching.Wedge SmoothBranching.Wedge
open scoped ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {P X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

local notation "I" => ContinuousLinearMap.id ℝ X

structure Faint (f : X → X) : Prop where
  diff : Differentiable ℝ f
  norm (x) : ‖fderiv ℝ f x‖ ≤ 1/2
  inv (x) : (I + fderiv ℝ f x).IsInvertible
  bound (x) : ‖(I + fderiv ℝ f x).inverse‖ ≤ 2

/-- Inverse displacement. -/
def unwind (f : X → X) (y : X) : X :=
  Classical.epsilon fun v => -f (y + v) = v

namespace Faint

variable {f : X → X}

local notation "c" => (⟨1 / 2, by positivity⟩ : NNReal)

private lemma contract (h : Faint f) (y : X) :
    ContractingWith c (fun v => -f (y + v)) := by
  have a : LipschitzWith c f := lipschitzWith_of_nnnorm_fderiv_le h.diff h.norm
  refine ⟨show (1/2:ℝ) < 1 by norm_num, LipschitzWith.of_dist_le_mul fun v w => ?_⟩
  simpa only [dist_neg_neg, dist_add_left] using a.dist_le_mul (y+v) (y+w)

variable [CompleteSpace X]

lemma solve (h : Faint f) (y : X) : -f (y + unwind f y) = unwind f y :=
  Classical.epsilon_spec (p := fun v => -f (y + v) = v)
    ⟨_, (h.contract y).fixedPoint_isFixedPt⟩

lemma left (h : Faint f) : LeftInverse (id + unwind f) (id + f) := fun x => by
  change x + f x + unwind f (x + f x) = x
  have a := (h.contract (x + f x)).fixedPoint_unique' (x := unwind f _) (h.solve _)
    (y := -f x) (by simp [IsFixedPt])
  rw [a, add_neg_cancel_right]

lemma right (h : Faint f) : RightInverse (id + unwind f) (id + f) := fun y => by
  change y + unwind f y + f (y + unwind f y) = y
  rw [neg_eq_iff_eq_neg.mp (h.solve y), add_neg_cancel_right]

omit [NormedSpace ℝ P] in
lemma continuousAt {g : P → X → X} {p : P} {y : X}
    (hf : ∀ᶠ r in 𝓝 p, Faint (g r))
    (hc : ContinuousAt (uncurry g) (p, y + unwind (g p) y)) :
    ContinuousAt (fun z : P × X => unwind (g z.1) z.2) (p, y) := by
  let v := unwind (g p) y
  let l (z : P × X) := -g z.1 (z.2 + v)
  have hv : Tendsto l (𝓝 (p, y)) (𝓝 v) := by
    have h : ContinuousAt l (p, y) := (hc.comp (x := (p, y)) (f := fun z : P × X => (z.1, z.2 + v))
      (continuousAt_fst.prodMk (continuousAt_snd.add continuousAt_const))).neg
    exact (show l (p, y) = v from hf.self_of_nhds.solve y) ▸ h.tendsto
  have h := (tendsto_iff_dist_tendsto_zero.mp hv).div_const (1-c)
  rw [zero_div] at h
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ h)
  filter_upwards [continuousAt_fst.eventually hf] with z h
  rw [dist_comm, dist_comm (l z)]
  exact (h.contract z.2).dist_le_of_fixedPoint v (h.solve _)

variable [CompleteSpace P]

omit [CompleteSpace X] [CompleteSpace P] in
private lemma derivative {g : P → X → X} {p : P} {y v : X}
    (hg : DifferentiableAt ℝ (uncurry g) (p, y+v)) :
    fderiv ℝ (fun z : (P × X) × X => z.2 + g z.1.1 (z.1.2 + z.2)) ((p, y), v) ∘L
      .inr ℝ _ _ = I + fderiv ℝ (g p) (y + v) := by
  let r (z : (P × X) × X) := z.2 + g z.1.1 (z.1.2 + z.2)
  have hr : DifferentiableAt ℝ r ((p, y), v) :=
    differentiableAt_snd.add (hg.comp (f := fun z : (P × X) × X => (z.1.1, z.1.2 + z.2)) ((p, y), v)
      (differentiableAt_fst.fst.prodMk (differentiableAt_fst.snd.add differentiableAt_snd)))
  have d : DifferentiableAt ℝ (g p) (y+v) :=
    hg.comp (f := fun w => (p, w)) _ ((differentiableAt_const p).prodMk differentiableAt_id)
  have e : HasFDerivAt (fun w : X => ((p, y), w)) (.inr ℝ _ _) v :=
    (hasFDerivAt_const (p, y) v).prodMk (hasFDerivAt_id v)
  exact (hr.hasFDerivAt.comp v e).unique ((hasFDerivAt_id v).add
     (d.hasFDerivAt.comp (f := fun w => y + w) v ((hasFDerivAt_id v).const_add y)))

lemma jet {g : Hy (P → X → X)} {p : Hy P} {y : Hy X}
    (hg : AllJetAt .base 1 (uncurry g) (p, y + unwind (g p) y))
    (hf : Ev (∀ᶠ r in 𝓝 p, Faint (g r))) :
    AllJetAt .base 1 (fun z : P × X => unwind (g z.1) z.2) (p, y) := by
  let G : Hy (P × X → X) := fun z => unwind (g z.1) z.2
  let v : Hy X := G (p, y)
  let a : Hy ((P × X) × X) := ((p, y), v)
  let L : ((P × X) × X) → P × X := fun z => (z.1.1, z.1.2 + z.2)
  let R : Hy (((P × X) × X) → X) := fun z => z.2 + uncurry g (L z)
  have h : Ev (Faint (g p)) := hf.mono Eventually.self_of_nhds
  have vb : ‖v‖ ≲[.base] 1 := by
    refine .trans (.of_ev_eq ?_) (hg.neg.val)
    exact h.mono fun h => congrArg _ (h.solve y).symm
  have hr : AllJetAt .base 1 R a := by
    have i := Ride.centered_id (β := .base) (x := a)
    refine AllJetAt.add ?_ (AllJetAt.comp_centered (f := L) hg ?_)
    · simpa only [a, Prod.snd_sub, sub_add_cancel] using! i.snd.add (.const vb)
    · simpa only [L, Prod.mk_sub_mk, Prod.fst_sub, Prod.snd_sub, add_sub_add_comm] using!
        i.fst.fst.prodMk (i.fst.snd.add i.snd)

  have d := (hg 1).cd
  have u : UnitOn .base (I + fderiv ℝ (g p) (y+v)) :=
    ⟨h.mono fun h => h.inv _, Move.Est.major (h.mono fun h => h.bound _) (.const _)⟩
  have j : AllJetAt .base 1 (fun z => G z - v) (p, y) := by
    intro k
    refine JetAt.of_le (JetAt.implicit (g := G) (x := (p,y)) (hr (k+1))
      (Nat.succ_pos _) (u.congr ?_) ?_ ?_) (.of_forall k.le_succ)
    · exact d.mono fun d => (derivative (d.differentiableAt (by simp))).symm
    · filter_upwards [hf, d] with i h d
      exact continuousAt h d.continuousAt
    · filter_upwards [hf] with i h
      filter_upwards [continuousAt_fst.eventually h] with z h
      exact eq_neg_iff_add_eq_zero.mp (h.solve _).symm
  simpa only [sub_add_cancel] using! j.add (.const vb)

end Faint

variable {θ : Turf} {B : Board θ} {q : Probe θ} {w : Wire θ X X}

def Wire.back (w : Wire θ X X) : Wire θ X X :=
  direct (fun s => unwind (w.read s)) fun z s =>
    { toFun := fun a i y =>
        -(I + fderiv ℝ (unwind (w.read s)) y)
          (w.linear z s a i (y + unwind (w.read s) y))
      map_add' := fun a b => by ext; simp only [map_add, Pi.add_apply, neg_add]
      map_smul' := fun c a => by ext; simp }

variable [CompleteSpace X] [Axial X]

lemma Regular.faint (h : Regular B w) (hw : w.read 0 = 0) :
    ∀ᶠ q in seen B, Faint (w.read q.s) := by
  have hi : (I).IsInvertible := ⟨ContinuousLinearEquiv.refl _ _, rfl⟩
  have l : ∀ᶠ L in 𝓝 I, L.IsInvertible ∧ ‖L.inverse‖ < 2 := by
    refine (ContinuousLinearEquiv.isOpen.eventually_mem hi).and ?_
    refine (hi.contDiffAt_map_inverse (n := 0)).continuousAt.norm.eventually
      (gt_mem_nhds ?_)
    simp only [ContinuousLinearMap.inverse_id]
    exact ContinuousLinearMap.norm_id_le.trans_lt (by norm_num)
  obtain ⟨δ, hd, hr⟩ := Metric.eventually_nhds_iff.mp l
  filter_upwards [h.seen_cd, h.dx.near (lt_min hd (by norm_num : (0:ℝ) < 1/2))]
    with q d e
  have z : w.dx.read 0 = 0 := by change fderiv ℝ (w.read 0) = 0; rw [hw]; simp

  simp only [z, Pi.zero_apply, dist_zero_right, lt_min_iff] at e
  have r x := hr (y := I + fderiv ℝ (w.read q.s) x) (by
    rw [dist_eq_norm, add_sub_cancel_left]
    exact (e x).1)
  exact ⟨d.differentiable (by simp), fun x => (e x).2.le, fun x => (r x).1,
    fun x => (r x).2.le⟩

lemma Regular.back (h : Regular B w) (hw : w.read 0 = 0) : Regular B w.back := by
  intro S
  filter_upwards [h S, sized_of_seen S (h.faint hw), sized_input B S] with F h e k
  have base (p : Hy S.X) (hp : Ev (p ∈ S.U)) (y : Hy X) :
      AllJetAt .base 1 (w.back.family F) (p, y) := by
    refine Faint.jet (g := fun p => w.read (F.s p)) (h.base p hp _) ?_
    filter_upwards [hp, e] with i hp e
    exact (S.isOpen.eventually_mem hp).mono e
  refine ⟨base, fun p hp y i => ?_⟩
  have b := base p hp y
  let x : Hy X := y + w.back.family F (p, y)
  have cmp : fare B.P F.z (Axial.clock x) ≐ fare B.P F.z (Axial.clock y) := by
    refine fare_comparable _ k.hz.unit_size ?_
    simp only [x, map_add, add_sub_cancel_left]
    refine (abs_same _).2.trans ?_
    simpa only [Real.norm_eq_abs] using! (Budget.bound_base.mp ((b.map Axial.clock).val))
  let r : Hy (S.X × X → S.X × X) := fun a => (a.1, a.2 + w.back.family F a)
  have d := AllJetAt.comp_centered (f := r) (g := w.dFamily F i)
    ((h.var p hp x i).mono (Budget.bound_base.mpr cmp.1)) (drift_center I b)
  have t := ((AllJetAt.const (c := I) (.const _)).add (jet_dx b)).clm_apply d
  simp only [one_mul] at t
  exact t.neg

omit [Axial X] in
private lemma line_back {f : ℝ → X → X} {y c : X}
    (h : ∀ᶠ t in 𝓝 0, Faint (f t))
    (hd : HasDerivAt (fun t => f t (y + unwind (f 0) y)) c 0)
    (hg : DifferentiableAt ℝ (uncurry (unwind ∘ f)) (0, y)) :
    HasDerivAt (fun t => unwind (f t) y) (-(I + fderiv ℝ (unwind (f 0)) y) c) 0 := by
  let x := y + unwind (f 0) y
  let v t := x + f t x
  have dv : HasDerivAt v c 0 := hd.const_add _
  have vy : v 0 = y := h.self_of_nhds.right y
  have d := delta_apply (f := unwind ∘ f) (by rwa [vy]) dv.differentiableAt
  rw [vy, dv.deriv] at d
  have e : (fun t => (unwind ∘ f) t (v t)) =ᶠ[𝓝 0] fun t => -f t x := by
    filter_upwards [h] with t h
    have a : x + f t x + (unwind ∘ f) t (v t) = x := h.left x
    exact (neg_eq_iff_add_eq_zero.mpr ((add_eq_left).mp (by rwa [← add_assoc]))).symm
  have k := d.unique (hd.neg.congr_of_eventuallyEq e)
  rw [comp_apply] at k
  rw [add_apply, ContinuousLinearMap.id_apply, neg_add,
    ← sub_eq_add_neg, ← eq_sub_of_add_eq k]
  have t : DifferentiableAt ℝ (fun t => (unwind ∘ f) t y) 0 :=
    hg.comp (f := fun t => (t, y)) 0 (differentiableAt_id.prodMk (differentiableAt_const y))
  exact t.hasDerivAt

lemma Echo.back (h : Echo B w q) (f : Faint (w.read q.s)) : Echo B w.back q := by
  let g := unwind (w.read q.s)
  have p : Periodic g (Axial.shift B.P) := by
    intro y
    refine (f.contract _).fixedPoint_unique' (f.solve _) ?_
    change -w.read q.s (y + _ + g y) = g y
    rw [add_right_comm, h.periodic]
    exact f.solve _
  refine ⟨p, (((h.repeats.comp (e := id + g) (fun _ _ => trivial) ?_).apply_clm
    (L := fun y => I + fderiv ℝ g y) ?_).neg)⟩
  · intro y _
    simp only [Pi.add_apply, id_eq, p y, add_right_comm]
  · intro y hy
    rw [fderiv_periodicOn isOpen_univ (fun y _ => p y) _ hy]

lemma Smooth.back (h : Smooth B w) (hw : w.read 0 = 0) : Smooth B w.back := by
  have f := h.reg.faint hw
  have r := h.reg.back hw
  refine ⟨r, r.trace_direct rfl ?_, h.echo.mp (f.mono fun _ a b => b.back a)⟩
  filter_upwards [eventually_all.mpr (step_seen f), h.trace, r.seen_cd_step] with q e t c
  intro ha i y
  let g t := w.read ((q.step i).s t)
  have hf : ∀ᶠ t in 𝓝 0, Faint (g t) :=
    (Metric.eventually_nhds_iff_ball.mpr ⟨1, one_pos, e i ha⟩)
  have d x : HasDerivAt (fun t => g t x) (w.d q i x) 0 := by
    simpa only [t.actual ha] using t.spec i x
  have l := line_back hf (y := y) (d _)
    ((c ha i _ (Metric.mem_ball_self one_pos) y).differentiableAt (by simp))
  have gz : g 0 = w.read q.s := by simp [g, Probe.step]
  rw [gz] at l
  exact l

lemma Smooth.inverse (h : Smooth B w) (hw : w.read 0 = 0) :
    ∀ᶠ q in seen B,
      let Y := id + w.read q.s
      let Z := id + w.back.read q.s
      LeftInverse Z Y ∧ RightInverse Z Y ∧
        ∀ i x, w.back.d q i (Y x) = -fderiv ℝ Z (Y x) (w.d q i x) := by
  filter_upwards [h.reg.faint hw, (h.back hw).reg.seen_cd] with q f d
  intro Y Z
  refine ⟨f.left, f.right, fun i x => ?_⟩
  rw [show Z = _ from rfl, fderiv_add differentiableAt_id
    (d.differentiable (by simp) _), fderiv_id]
  change -(I + fderiv ℝ (w.back.read q.s) (Y x)) (w.d q i (Z (Y x))) = _
  rw [show Z (Y x) = x from f.left _]

omit [Axial X] [CompleteSpace X] in
lemma Wire.back_zero (hw : w.read 0 = 0) : w.back.read 0 = 0 := by
  change unwind (w.read 0) = 0
  rw [hw]
  funext y
  have h := Classical.epsilon_spec (p := fun v : X => -(0 : X) = v) ⟨_, rfl⟩
  exact h.symm.trans (neg_zero)

omit [Axial X] [CompleteSpace X] in
private lemma post_apply (L : P →L[ℝ] X) (v dv : P) :
    fderiv ℝ (fun a : (P →L[ℝ] X) × P => a.1 a.2) (L, v) (0, dv) = L dv := by
  rw [fderiv_clm_apply differentiableAt_fst differentiableAt_snd]
  rw [hasFDerivAt_fst.fderiv, hasFDerivAt_snd.fderiv]
  simp

namespace Rig

open scoped Cusp.Fast

variable (r : Rig B)

def ξ : Wire θ (V 4) (V 4) :=
  ((standing B.moveL).prod (r.f.sub (standing B.frame)).onClock).post fun a => a.1 a.2

def ζ := r.ξ.back

lemma ξ_read (s : Slow θ) : r.ξ.read s = B.move (r.f.read s - B.frame) :=
  funext fun x => (B.move_eq (r.f.read s - B.frame) x).symm

lemma ξ_d (q : Probe θ) (i : Bool) : r.ξ.d q i = B.move (r.f.d q i) := by
  funext x
  rw [B.move_eq]
  exact (post_apply (B.moveL x) ((r.f.read q.s - B.frame) (x 0))
    (r.f.d q i (x 0) - 0)).trans (by rw [sub_zero])

variable {r}

lemma Ready.ξ_zero (a : r.Ready) : r.ξ.read 0 = 0 := by
  rw [ξ_read, a.f0, sub_self]
  exact B.linear_move.map_zero

lemma Ready.ζ_zero (a : r.Ready) : r.ζ.read 0 = 0 := Wire.back_zero a.ξ_zero

variable [Cusp.Engine] [Tracks]

lemma Ready.ξ (a : r.Ready) (h : Stage B) : Smooth B r.ξ := by
  have s := smooth_standing B h.axle.moveL_per (h.axle.moveL_jet _)
  exact (s.prod (a.f.sub h.frame_smooth).onClock).post_global
    (contDiff_fst.clm_apply contDiff_snd)

lemma Ready.ζ (a : r.Ready) (h : Stage B) : Smooth B r.ζ :=
  (a.ξ h).back a.ξ_zero

end Rig

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Decode
