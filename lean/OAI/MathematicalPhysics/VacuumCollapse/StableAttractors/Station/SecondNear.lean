module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondStation
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEMove

/-!
# Convergence of nearby stations

We track a suitable (high) number of ordinary derivatives of geometric
and dynamic data. For stability or other high-order questions this is
paired with extra convergence hypotheses on the augmented seams.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station

set_option autoImplicit false
@[expose] public section

open Cyl

def nearLevel (c : Source.Config) : ℕ := 65 * c.r / 100
def farLevel (c : Source.Config) : ℕ := c.r / 3

variable {c : Source.Config}

/-- Geometric-data convergence to a fixed station. -/
structure Cvg (T : ℋ (Station c)) (S : Station c) : Prop where
  period : Ev (T.L = S.L)
  par : Ev (T.par = S.par)
  rates : Cv T.v S.v
  slots (t : ℋ ℝ) (u : ℝ) : Cv t u → CvJet (nearLevel c) T.slots t S.slots u
  inner : TubeCv (nearLevel c) (T.g .inner) (S.g .inner)
  outer : TubeCv (farLevel c) (T.g .outer) (S.g .outer)

/-- Neighborhood version. -/
structure Near (ε : ℝ) (S T : Station c) : Prop where
  period : S.L = T.L
  par : S.par = T.par
  rates : dist S.v T.v ≤ ε
  slots (t : ℝ) : dist (tape (nearLevel c) S.slots t) (tape (nearLevel c) T.slots t) ≤ ε
  inner : ∀ x ∈ tube 1,
    dist (tape (nearLevel c) (S.g .inner) x) (tape (nearLevel c) (T.g .inner) x) ≤ ε
  outer : ∀ x ∈ tube 1,
    dist (tape (farLevel c) (S.g .outer) x) (tape (farLevel c) (T.g .outer) x) ≤ ε

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station
