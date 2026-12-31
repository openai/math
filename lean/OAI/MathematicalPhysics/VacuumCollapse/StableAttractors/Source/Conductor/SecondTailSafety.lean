module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJet
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondStationGood
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Axis
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinSymbolAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Ports -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMist -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsLaw -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.PoseAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.PolyRel.WaveEinsteinPolyTools -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEPeriodLimits -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondUniform -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Pose.Valid -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections

-- internal

/-!
# Ordinary axial bounds near a station

Borrow periodic damping norms from a reference station. Given
closeness in each fiber, obtain ordinary safety as needed for
axial propagation, even on arbitrarily long intervals.
The comparison at each time is via a flexible reference frame;
in the wedge application, we compare at the exact same event in
lab coordinates; for loops, at station ray vs actual event.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Conductor

set_option autoImplicit false

open Filter Topology

open ER Set

variable {c : Config}

/-- Low axial geometry is near a station, comparing to the station
values at an approximate station event. -/
def NearStation (r : ℋ (Conductor c)) (S : Station c) (t : ℋ ℝ) : Prop :=
  ∃ w : ℋ (Frame c), Cv (w - S.frame t) 0 ∧
    Cv (r.frame t - S.frame t) 0 ∧
    Cv (r.g (r.event t) - S.orbit.g (w.1.event t)) 0 ∧
    Cv (grad4 r.g (r.event t) - grad4 S.orbit.g (w.1.event t)) 0 ∧
    Cv (r.f.a (r.event t) - S.orbit.par.base.a (w.1.event t)) 0

variable [c.Ready] {S : Station c} {r : ℋ (Conductor c)}

-- begin internal

section
open StableAttractors.Extensions
open scoped ER.PolyRel.Tactic Config
open Cyl
open scoped Accelerate

private lemma via {E : Type} [NormedAddCommGroup E] {x y : ℋ E} {z : E}
    (hx : Cv (x - y) 0) (hy : Cv y z) : Cv x z := by
  simpa using hx.add hy

private lemma grad_per {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X 4 → E} {L : ℝ} (hp : Periodic f L) :
    Periodic (grad4 f) L := fun x => funext fun i => hp.pd i x

private lemma test {u : ℝ} {t : ℋ ℝ} {n : ℋ ℤ} {w : ℋ (Frame c)} (h : S.Good)
    (ht : Cv (t+n*S.L) u) (hw : Cv w (S.frame u))
    {E : Type} [TopologicalSpace E] {f : X 4 → E}
    (hp : Periodic f S.L) (hf : ContinuousAt f (S.orbit.ray u)) :
    Cv (f (w.1.event t)) (f (S.orbit.ray u)) := by
  have v : (S.frame u).1.Valid := h.frame_valid u
  have x : Cv w.1.center (S.frame u).1.center :=
    Cv.post (hw.fst_nhds.prodMk_nhds cv_const) (v.smooth_fwd focus).continuousAt
  refine Cv.congr_ev (Cv.post (ht.xcons x) hf) (Ev.all ?_)
  intro
  simpa [Pose.event, ← X.cons_add] using hp.int_mul n (w.1.event t)

private lemma cons_cont {x : Ten ℝ × Four (Ten ℝ) × Aux ℝ} (h : Temporal (unpack x.1)) :
    ContinuousAt (fun y => Raw.C y.1 (invTen y.1) y.2.1 y.2.2) x := by
  suffices CAt ⊤ (fun y => Raw.C y.1 (invTen y.1) y.2.1 y.2.2) x from this.continuousAt
  polysmooth
  exact (invTen_cAt h.lorentz.det).chain contDiffAt_fst

private lemma safety (h : S.Good) (n : X 4 → Norms) (hn : COn ⊤ n (tube 1))
    (hp : Periodic n S.L)
    (hd : ∀ x ∈ tube 1, S.orbit.frozen.Damped S.orbit.g n x)
    (t : ℋ ℝ) (ht : NearStation r S t) :
    Ev (r.Damped n t) ∧ Safety ordinary r n t := by
  -- Fold the time to an ordinary point. Both reference and actual
  -- frames have the same limit; hence the coefficients and norms
  -- we need at the actual event converge to their station values.
  obtain ⟨w, hw, hr, m, g, a⟩ := ht
  obtain ⟨i, u, hu⟩ := slip_time_cv h.pos t
  let y := S.orbit.ray u
  have my := h.ray_tube u
  have z := Cv.congr_ev (Cv.post hu (h.frame_ode u).continuousAt)
    (Ev.all (h.frame_periodic.int_mul i t))
  have W := via hw z
  have R := via hr z
  have mx := via m (test h hu W h.solves.periodic.g (h.inner _ my).continuousAt)
  have lo : (0 : ℕ∞)+1 ≤ Aug.mid c := by budget c []
  have gx := via g (test h hu W (grad_per h.solves.periodic.g)
    (grad4_cAt ((h.inner _ my).lower lo)).continuousAt)
  have ax := via a (test h hu W (fun x => congrFun h.host.settings.periodic.base_a x)
    (Ports.base_a h.host.settings.base my).continuousAt)
  have nx := test h hu R hp (hn _ my).continuousAt
  have dx := test h hu R (grad_per hp)
    (grad4_cAt (k := 0) ((hn _ my).lower le_top)).continuousAt

  -- Damping is an open condition at that entire package. The
  -- auxiliary data agree with the station base data at the ray.
  have tmp : Temporal (unpack (S.orbit.g y)) := h.temporal_inner my
  have cx : Cv (r.f.C r.g (r.event t)) (S.orbit.par.base.C S.orbit.g y) :=
    Cv.post (mx.prodMk_nhds (gx.prodMk_nhds ax)) (cons_cont tmp)
  have strict : Strict (S.orbit.g y) (S.orbit.par.base.a y)
      (S.orbit.par.base.C S.orbit.g y) (n y) (grad4 n y) := by
    have ea : S.orbit.frozen.a y = S.orbit.par.base.a y :=
      (h.host.settings.mist h.solves.periodic.slots u).a _
    rw [Frozen.C, ← ea]
    exact hd _ my
  have e := strict.eventually tmp

  have frame : ordinary.Safe {z : Frame c | z.Valid} (r.frame t) :=
    Cv.safe R (continuousAt_fst (Pose.isOpen_valid.mem_nhds (h.frame_valid u)))
  have ev : Ev (r.event t ∈ tube 1) :=
    frame.mem.mono fun f => interior_subset (f.event_inside t)
  constructor
  · have s := Cv.ev (mx.prodMk_nhds (ax.prodMk_nhds (cx.prodMk_nhds (nx.prodMk_nhds dx)))) e
    exact (s.and ev).mono fun hh => ⟨hh.1, (hn _ hh.2).lower le_top⟩
  · constructor
    · exact frame
    · exact Cv.safe mx (temporal_eventually tmp)
    · apply Cv.safe nx
      have ct : ContinuousAt
          (fun z => (S.orbit.g y, S.orbit.par.base.a y,
            S.orbit.par.base.C S.orbit.g y, z, grad4 n y)) (n y) := by fun_prop
      exact (ct.eventually e).mono fun _ hh => ⟨hh.posX, hh.posC⟩
    · exact Cv.safe gx univ_mem
    · exact Cv.safe ax univ_mem

end

-- end internal

/-- Secure damping interval by borrowing norms. -/
theorem secure (h : S.Good) {a b : ℋ ℝ} (hab : Ev (a ≤ b))
    (hr : Ev (∀ t ∈ Icc a b, r.Runs t))
    (hn : ∀ t : ℋ ℝ, Ev (t ∈ Icc a b) → NearStation r S t) :
    ∃ n : X 4 → Norms, Secure ordinary r n a b := /-impl-/ by
  obtain ⟨n, hn', hp, hd⟩ := h.bg.damp .inner
  refine ⟨n, hab, hr, Ev.forall_iff.mpr (fun t => Ev.imp_iff.mpr fun ht =>
    (safety h n hn' hp hd t (hn t ht)).1), fun t ht =>
    (safety h n hn' hp hd t (hn t ht)).2⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Conductor
