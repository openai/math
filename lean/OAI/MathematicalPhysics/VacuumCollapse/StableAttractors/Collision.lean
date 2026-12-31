module

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Plane.FifthScatterPlaneDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthScatterCollision
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Principal row operation (Beam.6) -/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Collision

set_option autoImplicit false

variable {n : ℕ}

/-- Central interaction coefficient, including the normalization for
integration in the ray parameter of `Label.rayAt`. Helicity arguments
`hv` on leaves refer to positive-sheet data (so the test defining this
coefficient conjugates the last polarization). -/
def coeff (c : Collision n) (hv : Fin n → Hel) (ho : Hel) : ℂ :=
  Plane.coefficients c hv ho

@[expose] section

def factor (c : Collision n) (f : Fin n → X 3 → Amp) (z : X 4) (hv : Fin n → Hel) : ℂ :=
  ∏ i, Far.signAct i (f i ((c.leaf i).proj.mv z) (hv i))

/-- Principal row integral (T) for a given coefficient function on events. Does
not include the scattering gain `K^{1-a}`. -/
def scatterWith (c : Collision n) (weight : X 4 → (Fin n → Hel) → Hel → ℂ)
    (phase : X 4 → ℝ) (f : Fin n → X 3 → Amp) (y : X 3) : Amp :=
  fun ho => ∑ hv, ∫ t : ℝ,
    let z := c.out.rayAt y t
    weight z hv ho * Complex.exp (Complex.I * phase z) * c.factor f z hv

/-- Central version of (T). -/
def scatter (c : Collision n) (phase : X 4 → ℝ) (f : Fin n → X 3 → Amp) : X 3 → Amp :=
  c.scatterWith (fun _ => c.coeff) phase f

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Collision
