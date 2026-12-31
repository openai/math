module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EnergyOutflow

/-!
# Moving spatial windows

For the energy method (V A5.3). Unlike `Outflow`, which is designed for periodic
extensions in wave evolution, we work here on bounded subsets of spacetime.
Our geometric condition is purely local at the lateral boundary and we will not
need regularity of that boundary.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy

set_option autoImplicit false

open Set Filter
open scoped Topology

/-- A bounded spacetime domain in the slab of times I, relatively open. -/
structure Window (I : Set ℝ) (s : Set (X 4)) : Prop where
  sub : s ⊆ slab I
  nhds : ∀ x ∈ s, s ∈ 𝓝[slab I] x
  bounded : Bornology.IsBounded s

/-- Time section. -/
def cut (s : Set (X 4)) (t : ℝ) : Set (X 3) := (X.cons t) ⁻¹' s

/--
At each exterior boundary point, points slightly ahead on any straight timelike ray
are outside. This allows energy to escape but not enter, in evolution along time.
We use `σ = 1` in forward evolution, `σ = -1` in reverse.
-/
def Escapes (g : X 4 → Mat 4) (σ : ℝ) (s : Set (X 4)) : Prop :=
  ∀ x ∈ closure s, x ∉ s → ∀ v, Timelike (g x) dtCov v →
    ∀ᶠ t in 𝓝[>] (0 : ℝ), x + (σ * t) • v ∉ s

/-- An alternative that suffices in some applications, independent of geometry. -/
def Buffered {E : Type} [Zero E] (s : Set (X 4)) (F : X 4 → E) : Prop :=
  ∀ x ∈ closure s, x ∉ s → ∀ᶠ y in 𝓝[s] x, F y = 0

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy
