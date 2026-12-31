module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Def
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODEDefs

/-!
# Ray, direction, and frequency flows
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray

set_option autoImplicit false

open Set

variable {n : ℕ}
variable (G : X (n+1) → Mat (n+1)) (μ : X (n+1) → ℝ)

/-- This flow is used when `Flows G μ s t z`, ensuring the Hamiltonian
is regular throughout the segment. -/
def flow (s t : ℝ) : Phase n → Phase n :=
  Ode.flow (rhs G μ) s t

def Flows (s t : ℝ) (z : Phase n) : Prop :=
  ∃ Z, Sol G μ Z (uIcc s t) ∧ Z s = z

/-- Direction flow (massless). Accepts non-normalized inputs. -/
def dflow (s t : ℝ) (z : Phase n) : Phase n :=
  dir (flow G 0 s t z)

/-- Frequency multiplication factor. -/
def factor (s t : ℝ) (z : Phase n) : ℝ :=
  freq (flow G 0 s t z) / freq z

/-- A massless segment staying within `D`. Requires a temporal C² metric
along it and nonzero frequency; takes either direction of time. -/
structure Segment (s t : ℝ) (z : Phase n) (D : Set (X (n+1))) : Prop where
  flows : Flows G 0 s t z
  stays : ∀ u ∈ uIcc s t, event u (flow G 0 s u z) ∈ D

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray
