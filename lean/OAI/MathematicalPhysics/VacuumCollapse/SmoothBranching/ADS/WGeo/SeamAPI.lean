module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.PrismPrelude
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Gates

/-!
# Alignment input

For cuts from the axis to the wall we record two kinds of timing
information used in aligning the gauge (compare ADS)
and getting the marked ray rates (ADS Y setup).
The small displacements of the vertex will allow us to also compare
the momenta.

`WallRay` admits diagonal transfer.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo

set_option autoImplicit false

public section

open scoped DiagGate

open Ultra Wave
open scoped Real

variable [Request] [Design]

/-- Timing tests from the vertices (in the **lab**, future convention). -/
structure WallCuts [Moment] (g : Ray.Metric) (tv : ℝ) (k : ℕ) : Prop where
  cut (j : ℤ) (hj : |tv + Yard.time j| ≤ 6/m) (y : S3) (hy : S3.z y = 0) :
    |Ray.arrival g .pos (tv + Yard.time j) 1 y -
      Ray.arrival g .neg (tv + Yard.time (j+1)) 1 y| ≤ m^k
  step (j : ℤ) (hj : |tv + Yard.time j| ≤ 6/m) (y : S3) (hy : S3.z y = 0)
      (v : V 3) (hv : rad v ≤ 1) (s : Sense) :
    let q := S3.exp (m • v)
    |Ray.arrival g s (tv + Yard.time j) q y + π -
      Ray.arrival g s (tv + Yard.time (j+1)) q y| ≤ m^k

class WallRay [Scene] [Puffer] : Prop where
  cuts : ∃ tv : Hy ℝ, Ev (|tv| ≤ √M * d ^ (-(c 156 : ℝ))) ∧
    ∀ k, Ev (WallCuts (doubled preface) tv k)

attribute [local instance] Puffer.diag

@[diag_gate] theorem WallRay.transfer [Blocks] [∀ [Track], Puffer] [∀ [Track], WallRay] :
    DiagGate WallRay := by
  let v [Track] : Hy ℝ := WallRay.cuts.choose
  have a : DiagGate (Ev (takeDiag (|v| ≤ √M * d ^ (-(c 156 : ℝ))))) :=
    DiagGate.transfer WallRay.cuts.choose_spec.1
  have b : DiagGate (∀ k, Ev (takeDiag (WallCuts (doubled preface) v k))) :=
    DiagGate.all fun k => DiagGate.transfer (WallRay.cuts.choose_spec.2 k)
  exact (a.and b).mono fun h => ⟨takeDiag v,h⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo
