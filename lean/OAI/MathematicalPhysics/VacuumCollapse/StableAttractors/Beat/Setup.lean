module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job.SecondConicTry
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat.Answer
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady

/-!
# Geometry for the two-probe jobs

This is the geometry for constructing responses (`Rich` of Beat.Answer),
not analyzing them. `Good` gives the domain, beam geometry and localization
requirements; in particular, we'll have no source at listening/probing
points, and negligible waves away from the intended interaction.
`Pair` isolates requirements on just the two probe jobs and their arena,
independent of interaction width, enough to work on the wave construction.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat

set_option autoImplicit false

open Filter Topology Weak
open ER Veil Focus Wedge Set Kernel

variable {c : Source.Config}

/-- Setup with aperture parameter w, far time F (for adjoint). -/
structure Setup (s : Station c) where
  D : Drum
  box : Set (X 3)
  w : ℝ
  beam : Bool → Beam
  F : ℝ

variable {s : Station c}

namespace Setup
variable (a : Setup s)

def job (i : Bool) : Job c := ⟨s, a.D, a.box, 1, 1, fun _ => a.beam i, a.w⟩

abbrev index (i : Bool) : (a.job i).Id := (0 : Fin 1)

def arena := a.D.wedge ∩ a.D.punct

def phase (i : Bool) := (a.beam i).phase

def tubes (i : Bool) := (a.job i).tubes

def punct (i : Bool) := (a.beam i).punct s.glass

/-- Testing points. The adjoint conclusion is `Station.BackSky`. -/
structure Heard (R : ℝ) (m : Mode) (z : Z) : Prop where
  mem : z.1 ∈ interior a.arena
  forward : m = .forward → ForwardSky s R z
  back : m = .adjoint → Away s (interior a.D.wedge) z

/-- Probe aperture small enough for encounters only close to the event. -/
structure Focused (m : Mode) (r : Trip) (ε b : ℝ) : Prop where
  pos : 0 < b
  small : b < a.w / 8
  arc (i : Bool) (t : ℝ) : t ∈ r.times m a.F → (r.listen s t).1 ∈ a.tubes i (2 * b) →
    |t - r.time| < ε ∧ |t| < s.L / 3 ∧ ∀ j, (r.listen s t).1 ∈ interior (a.punct j (a.w / 2))

/-- Jobs and their spatial overlap in a center slab. -/
structure Pair : Prop where
  deck : s.Deck a.D
  testable (i : Bool) : (a.job i).Testable
  wpos : 0 < a.w
  overlap (x : Pt) : |x 0| ≤ s.L / 2 → (∀ i, x ∈ a.tubes i a.w) →
    |x 0| < s.L / 3 ∧ (∀ i, x ∈ a.punct i a.w) ∧
    (s.glass x).inv.bil (grad4 (a.phase false) x) (grad4 (a.phase true) x) ≠ 0

/-- Geometry suited to probing a given trip. -/
structure Good (R : ℝ) (m : Mode) (r : Trip) : Prop extends a.Pair where
  valid : r.Valid s R m
  matched : r.Matched s a.phase
  grad (i : Bool) : grad4 (a.phase i) r.event = r.k s i
  far : m = .adjoint → r.Far s a.F
  event : a.Heard R m r.z
  event_punct (i : Bool) : r.event ∈ a.punct i 0
  lobby_mem : r.T ∈ r.times m a.F
  far_mem : m = .adjoint → a.F ∈ r.times m a.F
  listen : ∀ t ∈ r.times m a.F, a.Heard R m (r.listen s t)
  probe (i : Bool) : ∀ t ∈ uIcc r.time r.T,
    a.Heard R m (r.probe s i t) ∧ (r.probe s i t).1 ∈ a.punct i 0
  focus : ∀ ε > 0, ∃ b, a.Focused m r ε b
  tail : m = .forward → ∃ U ∈ 𝓝 r.z, ∃ t d, 0 < d ∧
    ∀ z ∈ tailTube s U t, z.1 ∈ interior a.arena ∧ ∀ i,
      z.1 ∉ a.tubes i a.w ∧ ∀ y ∈ (a.job i).vertices a.w, d ≤ dist z.1 y

end Setup

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat
