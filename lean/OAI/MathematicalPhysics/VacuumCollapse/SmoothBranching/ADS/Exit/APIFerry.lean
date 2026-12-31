module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.APIFluor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.APIShip

/-!
# From compact cap to launch

Ferrying to the flagship: Splice together the cap and its first outgoing
pulse, for a family of compact core solutions. In particular high-frequency
solutions; compare ADS exit, propagation and density read-off.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit

set_option autoImplicit false

@[expose] public section

open Ultra Align
open scoped ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

variable [Request] [Design] [Scene] [Arenas]

/-- A launch family, anchored and with a fluence comparison back to compact
generators. -/
structure Ferry {T : Type} [TopologicalSpace T] (U : Set T) (M : Model) (z : Depth)
    (f : Hy (T → Rig)) (Z : Hy (T → Rep)) : Prop where
  spark (p : Hy T) : Ev (p ∈ U) → Launch.Spark arena.cap arena.fill (Z p)
  tends : Ev (∀ p ∈ U, TendsCOn ∞ (𝓝[U] p) Z (Z p) Launch.sparkSlab)
  arcs : Ev (∀ p ∈ U, Sky.Arcs Arenas.δ arena.cap (Z p))
  density (p : Hy T) (s : Hy ℝ) (θ : Hy (V 3)) :
    Ev (p ∈ U ∧ |s - r0| ≤ r0 / 10 ∧ rad θ = 1) →
      Launch.launchDensity (Z p) arena.fill s θ - fluor M.sl (f p) z.R θ ≺[Launch.bh] 1

class FerryAPI : Prop where
  ferry {T : Type} [TopologicalSpace T] {U : Set T} {M d ρ z} {f : Hy (T → Rig)}
      (crew : Crew U M d ρ z f) :
    ∃ Z : Hy (T → Rep), Ferry U M z f Z

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit
