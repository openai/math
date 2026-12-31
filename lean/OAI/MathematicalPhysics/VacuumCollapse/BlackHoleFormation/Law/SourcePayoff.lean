module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.SourceBeacon
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.SourceEcho
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.CostLaw

/-!
# What the core promises to the two experiments

A `Payoff` carries parameters shared across replies. The drift and
diffusion in this record are for **bill prices**, not yet for the
random process observed by either experiment.

Target both birth and contact to the safe basin. This avoids
exceptional never-entering addresses and makes even the cluster-set
inclusion exact.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching

open Filter
open scoped Topology
open SmoothBranching.ADS.Star (Core)

/-- A bi-Lipschitz chart of addresses on the label sphere,
as a function of the disk parameter. -/
structure Address (D : Set Plane) (z : Plane → V 3) : Prop where
  isOpen : IsOpen D
  nonempty : D.Nonempty
  rad (y) : y ∈ D → rad (z y) = 1
  nhds (y) : y ∈ D → map z (𝓝 y) = 𝓝[{x | SmoothBranching.rad x = 1}] (z y)
  bounds : ∃ C > 0, ∀ x ∈ D, ∀ y ∈ D,
    dist (z x) (z y) ≤ C * dist x y ∧ dist x y ≤ C * dist (z x) (z y)
  cd (y) : y ∈ D → ContDiffAt ℝ 1 z y

structure Payoff where
  /-- E-folding rate of inverse length per unit calendar time. -/
  ρ : ℝ
  T : ℝ
  /-- E-folding rate of inverse remaining emitter time. -/
  decay : ℝ
  /-- Mean asymptotic price per period. -/
  drift : ℝ
  /-- Diffusion of period prices. -/
  τ : ℝ
  /-- Cost spectrum. -/
  P : Profile
  /-- Safe labels. -/
  safe : Set (V 3)

instance : Nonempty Payoff := ⟨⟨0, 0, 0, 0, 0, ⟨0,0,0⟩, ∅⟩⟩

structure Payoff.Success (w : Payoff) (c : Core) : Prop where
  ρ_pos : 0 < w.ρ
  T : c.T = w.T
  decay : c.decay = w.decay
  fast : 2 < 4 * w.ρ / c.decay
  τ_pos : 0 < w.τ
  market : Market w.ρ c
  soundings : Soundings c
  premium {x} : rad x = 1 → Premium c x
  cost {D z} (h : Address D z) (hs : Set.MapsTo z D w.safe) :
    CostLaw w.drift w.τ w.P D (fun y => bill c (z y))
  beacon : ∃ b : Beacon, b.Valuable c w.ρ
  range : RangeBound c w.ρ
  steep : Steep c
  echo : ∃ g h, Echo w.ρ c g h
  partners {z} : rad z = 1 → z ∈ w.safe → Partners c z

/-- Location and width of the experimental spectrum inferred
from the cost spectrum. -/
def Payoff.Prize (w : Payoff) (j : ℕ) (c : ℝ) : Prop :=
  (w.P.reciprocal (4 * (w.ρ * w.T))).Rated j c

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law
