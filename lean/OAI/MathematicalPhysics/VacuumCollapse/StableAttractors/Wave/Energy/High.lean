module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLocalHL

/-!
# Local strong gains for a quasilinear wave

Germ-level vocabulary; see `Wave.Energy.Patch` for the results.
High regularity here means `HLAt J` (local Sobolev, or smooth when
`J = ⊤`); results are for J sufficiently large.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy

set_option autoImplicit false

open Set Filter
open scoped Topology

variable {ι : Type} [Fintype ι]

/-- A germ of hyperbolicity and classical `C^J` regularity around a single jet input. -/
structure SafeAt (J : ℕ∞) (Q : QEq ι) (x : X 4) (z : Option (Fin 4) → ι → ℝ) : Prop where
  wp : ∀ᶠ y in 𝓝 (x, z none), CAt J Q.wp y ∧ (Q.wp y).Good
  low : ∀ᶠ y in 𝓝 (x, z), CAt J Q.low y

/-- High-order solution germ, including high data regularity on **all** nearby slices. -/
structure Strong (J : ℕ∞) (Q : QEq ι) (u : X 4 → ι → ℝ) (x : X 4) : Prop where
  high : HLAt J u x
  solves : ∀ᶠ y in 𝓝 x, pds [0, 0] u y = Q.acc u y
  slices : ∀ᶠ y in 𝓝 x, HLAt J (slice u (y 0)) y.tail ∧
    HLAt (J-1) (slice (pd 0 u) (y 0)) y.tail

/-- Local extension to a high-order solution agreeing through first jets within D. -/
def Gains (J : ℕ∞) (Q : QEq ι) (u : X 4 → ι → ℝ) (D : Set (X 4)) (x : X 4) : Prop :=
  ∃ v, Strong J Q v x ∧ jet u (pd 0 u) =ᶠ[𝓝[D] x] jet v (pd 0 v)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy
