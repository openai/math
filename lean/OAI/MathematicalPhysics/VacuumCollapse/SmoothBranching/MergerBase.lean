module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoords
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManBase
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# A periodic station and coordinates convention

The length adjustment from cycle to cycle (Va2) uses an additional
log-scale drift `c`. We work with physical and normalized fields in
the same charts: physical = exp(2 stamp) × normalized. Here
stamp(c,t) = − t + c(t), and t means
* time in the contracting chamber I,
* negative time in the expanding chamber E.

For the actual exact fields, we seek periodic limits of normalized
fields, and in particular choose to represent the **limiting**
physical fields by zero drift.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

noncomputable section

def stamp (c : ℝ → ℝ) (t : ℝ) : ℝ := -t + c t

def contracting (c : ℝ → ℝ) (g : V 4 → Mat 4 4) (p : V 4) : Mat 4 4 :=
  Real.exp (2 * stamp c (p 0)) • g p

def expanding (c : ℝ → ℝ) (g : V 4 → Mat 4 4) (p : V 4) : Mat 4 4 :=
  Real.exp (2 * stamp c (-p 0)) • g p

/-- The limiting reference geometry in chambers I and E. These fields
are normalized. -/
class BaseStation where
  P : ℝ
  i : V 4 → Mat 4 4
  e : V 4 → Mat 4 4

namespace BaseStation

variable [BaseStation]

def gi := contracting 0 i
def ge := expanding 0 e

end BaseStation

class BaseOK [BaseStation] : Prop where
  P_pos : 0 < BaseStation.P
  period_i : Function.Periodic BaseStation.i (tx BaseStation.P 0)
  period_e : Function.Periodic BaseStation.e (tx BaseStation.P 0)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
