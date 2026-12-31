module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Axis
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Canonical
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Conductor.Octaves -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.CanonVoice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.CanonicalAPI

-- internal

/-!
# Voice stability [V] F3.4

For the voice system at fixed frame, homogeneous root dynamics are
gauge, hence strictly stable. All other nodes have positive word gain.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source

set_option autoImplicit false
open scoped Accelerate FastAdditive

public section
noncomputable section

open Cyl ER Set

variable {c : Config}

namespace Conductor

theorem voiceA_cont {r : Conductor c} {t : ℝ} (h : r.Runs t)
    (hu : Usable c.arity r.f r.g r.v t (r.s t)) :
    CAt 0 (voiceA r.f r.g r.v r.frame) t := /-impl-/
  Recorded.cont ⟨h, hu⟩

/-- Decay of the linear voice system on a given coarse frame, in a safety regime. -/
theorem Secure.dom_voice {G : Gauge} {r : ℋ (Conductor c)} {n : ℋ (X 4 → Norms)}
    {s t : ℋ ℝ} (h : Secure G r n s t) (hv : G.Safe {v | Good c v} r.v)
    (hu : Ev (∀ x ∈ Icc s t, Usable c.arity r.f r.g r.v x (r.s x)))
    (hg : ∀ x : ℋ ℝ, Ev (x ∈ Icc s t) → G.Safe univ (tape c.arity r.g (r.event x)))
    (hd : ∀ x : ℋ ℝ, Ev (x ∈ Icc s t) → G.Safe univ (tape c.arity r.f.data (r.event x))) :
    G.Dom (Ode.prop (voiceA r.f r.g r.v r.frame) s t)
      (Real.exp (-0.01 * c.α * r.v.κ * (t-s))) := /-impl-/ by
  have recd : Ev (Record r s t) := by
    have hrs := h.runs
    evt [hrs, hu, h.le]
    constructor
    rw [uIcc_of_le ‹_›]
    exact fun _ hx => ⟨hrs _ hx, hu _ hx⟩
  have d := Recording.decay_all ⟨h, hv, recd, hg, hd⟩
  exact d.congr_right (by evt []; simp [Cascade.decay, Recording.gap])

-- begin internal

/-- Fixed-conductor extraction from the Current bound. -/
private lemma voiceStable_fixed {G : Gauge} (r : Conductor c) {n : X 4 → Norms}
    (recd : ∀ s t : ℋ ℝ, Ev (s ≤ t) → Recording G r n s t) :
    VoiceStable r.f r.g r.v r.frame := by
  have ok (t : ℝ) := recd t t (Ev.all le_rfl)
  refine ⟨continuous_iff_continuousAt.mpr (fun t =>
    (Ev.const_iff.mp (ok t).end_ok).cont.continuousAt), ?_⟩
  let δ := Recording.gap r
  obtain ⟨B, _, e⟩ := Gauge.Dom.uniform
    (x := fun p : ℝ × ℝ => Ode.prop r.voice p.1 p.2)
    (a := fun p => Cascade.decay δ p.1 p.2)
    (p := fun p => p.1 ≤ p.2)
    (fun p hp => (recd _ _ hp).decay_all)
  refine ⟨δ, Ev.const_iff.mp (ok 0).gap_safe.mem, Ev.const_iff.mp ?_⟩
  evt [e]
  refine ⟨B, fun s t le => ?_⟩
  have hi := e.2 (s, t) le
  rwa [abs_of_pos (Cascade.decay_pos ..)] at hi

-- end internal

end Conductor

-- begin internal

private lemma periodic_safe {L : ℝ} {G : Gauge} {F : Type} [TopologicalSpace F]
    {y : ℝ → F} {S : Set F} (hp : Function.Periodic y L) (hl : 0 < L)
    (hc : Continuous y) (hy : ∀ t, y t ∈ S) (t : ℋ ℝ) : G.Safe S (y t) :=
  (Gauge.Safe.of_compact (hp.compact_of_continuous hl.ne' hc)
    (Ev.all (mem_range.mpr ⟨t, rfl⟩))).mono (range_subset_iff.mpr hy)

-- end internal

namespace Medium
open StableAttractors.Extensions
open scoped EO

variable {L : ℝ} {g : TenF} {f : Frozen} {n : X 4 → Norms}
    (h : Medium (c.arity+3) f g L)
include h

-- begin internal

open Conductor

-- end internal

/-- For a periodic medium and frame orbit, every segment automatically meets
the safety requirements: the relevant inputs at ray events range over compact sets. -/
theorem voiceStable
    (hn : COn 1 n (tube 0.35)) (hp : Periodic n L)
    {v : Rates} {z : ℝ → Frame c} (hv : Good c v) (hz : FrameOrbit g v L z)
    (hd : ∀ t, f.Damped g n ((z t).1.event t)) :
    VoiceStable f g v z := /-impl-/ by
  let r : Conductor c := ⟨f, g, v, (fun t => (z t, 0)), fun _ => 1⟩
  have inside (t) : r.event t ∈ tube 0.35 := pose_inside (hz.valid t) t
  have ok (t) : r.Recorded t := by
    have hr := h.usable hv t (s := r.s t) (hz.valid t)
    have leg : c.N ≤ c.arity := by
      have := hv.deep; unfold Config.arity; omega
    exact ⟨⟨hr.of_le (by enat_omega), Filter.Eventually.of_forall hz.deriv⟩,
      hr.of_le (by enat_omega)⟩
  let G := Gauge.ordinary
  have safe {E : Type} [TopologicalSpace E] {S : Set E} {y : X 4 → E}
      (p : Periodic y L) (hc : ∀ t, ContinuousAt y (r.event t))
      (mem : ∀ t, y (r.event t) ∈ S) (t : ℋ ℝ) : G.Safe S (y (r.event t)) := by
    refine periodic_safe (y := fun t => y (r.event t)) ?_ h.pos
      (continuous_iff_continuousAt.mpr fun u => (hc u).comp (ok u).event_reg.continuousAt) mem _
    intro t
    change y ((z (t+L)).1.event (t+L)) = _
    rw [hz.periodic, event_shift, p]; rfl
  have data (t : ℋ ℝ) : G.Safe univ (f.data (r.event t)) :=
    safe h.data_periodic (fun t => (h.data_reg _ (inside t)).continuousAt) (fun _ => mem_univ _) t
  have strict (t) : r.Damped n t := ⟨hd t, hn _ (inside t)⟩
  have safety (t : ℋ ℝ) : Safety G r n t := by
    refine
      { frame := periodic_safe hz.periodic h.pos
          (continuous_iff_continuousAt.mpr fun t => (hz.deriv t).continuousAt) hz.valid t
        metric := safe h.periodic (fun t => (h.reg _ (inside t)).continuousAt)
          (fun t => (ok t).temporal) t
        norms := safe (S := {z : Norms | Mat.PosDef (unpack z.1) ∧ Mat.PosDef (unpack z.2)})
          hp (fun t => (strict t).2.continuousAt)
          (fun t => ⟨(strict t).1.posX, (strict t).1.posC⟩) t
        grad := ?_
        aux := (data t).map (f := Data.a)
          (by unfold Data.a; fun_prop) (mapsTo_univ ..) }
    refine safe (y := grad4 g) (fun x => funext fun i => Function.Periodic.pds h.periodic [i] x)
      ?_ (fun _ => mem_univ _) t
    intro u
    exact continuousAt_pi.mpr fun i =>
      ((h.reg _ (inside u)).pd (l := 0) i (by enat_omega)).continuousAt
  have recd (s t : ℋ ℝ) (hst : Ev (s ≤ t)) : Recording G r n s t :=
    { safe :=
        { le := hst
          runs := Ev.all (fun u _ => (ok u).toRuns)
          damped := Ev.all (fun u _ => strict u)
          safe := fun u _ => safety u }
      rates := Gauge.Safe.const hv
      recd := Ev.all ⟨fun u _ => ok u⟩
      g := fun a _ => safe (periodic_tape h.periodic _)
        (fun t => ((h.reg _ (inside t)).tape (l := 0) _ (by enat_omega)).continuousAt)
        (fun _ => mem_univ _) a
      d := fun a _ => safe (periodic_tape h.data_periodic _)
        (fun t => ((h.data_reg _ (inside t)).tape (l := 0) _ (by enat_omega)).continuousAt)
        (fun _ => mem_univ _) a }
  exact Conductor.voiceStable_fixed (G := G) _ recd

theorem canonBase (hd : ∀ x ∈ tube 0.35, f.Damped g n x)
    (hn : COn 1 n (tube 0.35)) (hp : Periodic n L)
    {m : Mark} (hm : IsMark (tensor g) L m) (hv : Good c m.v) :
    CanonBase c f g L m := /-impl-/ by
  have hz := (h.canonical_frame hm hv).frameOrbit
  exact ⟨h, hm, hv, h.voiceStable hn hp hv hz fun t => hd _ (pose_inside (hz.valid t) t)⟩

end Medium

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source
