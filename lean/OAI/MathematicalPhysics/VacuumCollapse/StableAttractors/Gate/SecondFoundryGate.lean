module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHTape
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBase
public import Mathlib.Analysis.SpecialFunctions.Exp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gate.Core.SecondFoundryGateCore

-- internal

/-!
# Gate readings and charts

Maps of finite lists of cylinder metric derivatives, used at interaction
events in the optical geometry. The interface treats them as black boxes.
this variant of Foundry.2 works.

Intended on regular temporal metrics. Readings measure the obstruction,
jet by jet, to flattening the *physical* metric by a change of
coordinates, modulo Ricci.
-/

public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gate

set_option autoImplicit false

abbrev Data (d : ℕ) := Tape (Fin 4) (Mat 4) d

/-- Number of readings through metric derivative order `d`. -/
def rank (d : ℕ) : ℕ := /-impl-/ Fintype.card (Core.Coord d)

/-- Readings as function of cylinder metric derivatives. -/
def readTape (d : ℕ) : Data d → X (rank d) := /-impl-/
  fun t i => Core.atCoord t ((Fintype.equivFin _).symm i)

/-- Gate chart as function of the same derivatives and the offset
from the gate. -/
def chartTape (d : ℕ) : Data d → X 4 → X 4 := /-impl-/
  fun t z => Core.chartNorm d t (t.value.coframe.mv z)

@[expose] section

/-- All readings through order `d` for the gate at `x`, metric `g`. -/
def read (d : ℕ) (g : X 4 → Mat 4) (x : X 4) : X (rank d) :=
  readTape d (tape d g x)

/-- Variation at fixed event in direction of metric variation `h`. -/
def readVar (d : ℕ) (g h : X 4 → Mat 4) (x : X 4) : X (rank d) :=
  fderiv ℝ (readTape d) (tape d g x) (tape d h x)

/-- Polynomial chart from cylinder coordinates to flat coordinates.
The linear part is the orthonormal coframe with temporal first coordinate. -/
def chart (d : ℕ) (g : X 4 → Mat 4) (x y : X 4) : X 4 :=
  chartTape d (tape d g x) (y - x)

/-- Physical metric in gate units. -/
def physical (g : X 4 → Mat 4) (x y : X 4) : Mat 4 :=
  Real.exp (2 * (x 0 - y 0)) • g y

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gate
