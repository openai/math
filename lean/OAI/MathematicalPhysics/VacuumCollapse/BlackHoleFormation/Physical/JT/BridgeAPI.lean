module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.BarrierKerrAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.EarlyAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.LawBridgeAddress

/-!
# Bridge obstruction to weak trapping

Low-level interface specifying the sequence used in the no-trap argument.
Keep the old hearth fixed. Vary the late ferry and deck along the sequence,
together with scenes and their film of purported trapped sets.
The first element supplies the anchoring geometry at birth and the
label to be targeted for shadowing.

The `NearBirth` criterion says roughly that we're at or just after
birth, with a single trouble spot emerging, and that we have the seeds
to begin the propagation. `BridgeAPI.blocked` rules this situation out.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.JT

set_option autoImplicit false
noncomputable section

open Set Filter
open scoped Topology Matrix ContDiff Matrix.Norms.Elementwise

open SmoothBranching

set_option genSizeOf false
set_option genInjectivity false

open Pulse

structure Bridge where
  a : Hearth
  lamp : Law.Beacon
  b : ℕ → Ferry
  u : (i : ℕ) → Setup a lamp (b i)
  d : ℕ → V 4 → Mat 4 4
  K : (i : ℕ) → Set (u i).scene.N
  f : ℕ → News
  n : V 3

namespace Bridge
variable (z : Bridge)

def film : Film where
  S i := (z.u i).scene
  K := z.K

def deck (i : ℕ) : Deck (z.film.S i) := (z.u i).deck (z.d i)

/-- Fold label of the trouble spot. -/
def spot : V 3 := z.a.b.addr z.a.f.G ((z.b 0).addr z.n)

structure OK : Prop where
  each (i) : (z.u i).Ready (z.f i) (z.d i)
  series : ∃ I B, ∃ t : ℕ → ℝ, Ferry.Series I B ∧
    Tendsto t beam (𝓝 (t 0)) ∧ (∀ i, t i ∈ I) ∧ z.b = B ∘ t
  angle : rad z.n = 1
  valid : z.film.Valid
  near : NearBirth z.deck z.n
  echo : ∃ ρ g h, Law.Echo ρ z.a.c g h
  partners : rad z.spot = 1 → Law.Partners z.a.c z.spot

end Bridge

class BridgeAPI : Prop where
  blocked (z : Bridge) (h : z.OK) : False

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.JT
