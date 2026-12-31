module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdTransmitPath
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Lift
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Ideal optics (EBoard.Placement / Kit.3): transport and aperture map

An aperture map models the ray flow in *rescaled* variables:
pose change divided by aperture scale. Through ordinary flights the model
is linear; at bends we use harmonic kicks in physical Jacobi coordinates.
We test only a finite jet, but define the model by plain polynomials
(composition needn't even truncate).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

namespace Transmit

/-- Physical metric, in units at time `t`. -/
def physical (G : X 4 → Mat 4) (t : ℝ) (x : X 4) : Mat 4 :=
  Real.exp (2*(t-x 0)) • G x

def scr (x : X 3) : X 2 := ![x 0, x 1]
def extZ (x : X 2) : X 3 := ![x 0, x 1, 0]

end Transmit

namespace Leg

open Transmit

variable (l : Leg) (G : X 4 → Mat 4)

/-- Transport along the leg in the cylinder. -/
def transport (u θ : ℝ) : Mat 4 :=
  (Ray.transport G 0 l.t u (l.sweep G θ)).mm
    ((l.twist θ).mm (Ray.transport G 0 l.start l.t l.z))

/-- The aperture kick in physical Jacobi coordinates. -/
def impulse (J : ℕ) (θ : ℝ) (w : Ray.Phase 3) : Ray.Phase 3 :=
  (w.1, w.2 + θ • extZ (l.grad J (scr w.1)))

/-- Aperture map through fraction `θ` of the bend itself. -/
def apBend (J : ℕ) (θ : ℝ) (w : Ray.Phase 3) : Ray.Phase 3 :=
  let P := physical G l.t
  Ray.unjcoord P 0 l.t (l.sweep G θ) (l.frame θ)
    (l.impulse J θ (Ray.jcoord P 0 l.t (l.before G) l.F w))

/-- Aperture map at any stage (`Stage`). At pre-bend stages this simply reduces to
the incoming flight differential. -/
def ap (J : ℕ) (u θ : ℝ) (w : Ray.Phase 3) : Ray.Phase 3 :=
  fderiv ℝ (Ray.flow G 0 l.t u) (l.sweep G θ)
    (l.apBend G J θ (fderiv ℝ (Ray.flow G 0 l.start l.t) l.z w))

def apOut (J : ℕ) : Ray.Phase 3 → Ray.Phase 3 := l.ap G J l.stop 1

end Leg

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
