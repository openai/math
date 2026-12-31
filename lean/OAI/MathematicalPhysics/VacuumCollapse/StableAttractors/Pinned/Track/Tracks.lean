module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Pass

/-!
# Availability of short passages

Interface to local optics construction for [V] I2 and M3–4.
The intervals for ordinary passages can be chosen uniformly with the
initial ray data varying in a neighborhood of a given one.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Track

set_option autoImplicit false

@[expose] public section
noncomputable section

open Wedge ER Aug Set Filter Topology
open Source (Config)
variable {c : Config}

/-- Full metric. -/
def glass (p : Play c) := tensor p.pull

/-- Event and full covector (signed). -/
abbrev Finger := X 4 × X 4

def finger (G : X 4 → Mat 4) (σ t : ℝ) (z : Ray.Phase 3) : Finger :=
  (Ray.event t z, σ • Ray.cov (G (Ray.event t z)) 0 z.2)

def path (G : X 4 → Mat 4) (σ t : ℝ) (z : Ray.Phase 3) (t' : ℝ) : Finger :=
  finger G σ t' (Ray.flow G 0 t t' z)

def area (D : Drum) (I : Set ℝ) (cross : Bool) : Set (X 4) :=
  {y | y 0 ∈ I ∧ (cross = true → y ∈ interior D.wedge)}

/-- The whole ride remains within a phase-space neighborhood, and
live points track the given line up to infinitesimals at standard times
in `I`. -/
structure Follows (R : Ride) (U : Set Finger) (I : Set ℝ) (s : ℝ)
    (line : ℝ → Finger) : Prop where
  core : Ev (∀ y ∈ R.core, (y.2, R.dψ y) ∈ U)
  live : ∀ y : ℋ Base, Ev (y ∈ R.live) →
    Cv y.1 s ∧ ∀ t ∈ I, Cv (y.2 0) t → Cv (y.2, R.dψ y) (line t)

/-- For bursts launched at time `s` and aimed along the given line,
passages can be set up on the interval `I`. -/
def Leg (p : Play c) (D : Drum) (U : Set Finger) (I : Set ℝ) (s : ℝ)
    (line : ℝ → Finger) (cross : Bool) : Prop :=
  ∀ (K : Scale) (r : Burst), r.Aimed K (line s).1 (line s).2 →
    ∀ A ∈ 𝓝 (line s).1,
    ∃ R : Ride, R.Pass K p D r (area D I cross) cross ∧
      Follows R U I s line ∧ Ev (R.diag ⊆ A)

def Session (I : Set ℝ) (t : ℝ) : Prop := IsOpen I ∧ OrdConnected I ∧ t ∈ I

/-- Availability of passages near a regular point and for transverse
crossing of the axis. -/
structure Has (p : Play c) (D : Drum) : Prop where
  regular (σ t : ℝ) (z : Ray.Phase 3)
    (hin : Ray.event t z ∈ interior D.wedge ∩ D.punct)
    (hs : σ ≠ 0) (hz : z.2 ≠ 0)
    (U : Set Finger) (hU : U ∈ 𝓝 (finger (glass p) σ t z)) :
    ∃ I, Session I t ∧ ∀ᶠ x : ℝ × ℝ × Ray.Phase 3 in 𝓝 (σ, t, z),
      Leg p D U I x.2.1 (path (glass p) x.1 x.2.1 x.2.2) false
  crossing (σ t : ℝ) (z : Ray.Phase 3)
    (hin : z.1 = D.o) (hs : σ ≠ 0) (hz : z.2 ≠ 0)
    (ht : (finger (glass p) σ t z).2 0 ≠ 0)
    (U : Set Finger) (hU : U ∈ 𝓝 (finger (glass p) σ t z)) :
    ∀ᶠ s in 𝓝[<] t, ∃ I, Session I t ∧ s ∈ I ∧
      Leg p D U I s (path (glass p) σ t z) true

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Track
