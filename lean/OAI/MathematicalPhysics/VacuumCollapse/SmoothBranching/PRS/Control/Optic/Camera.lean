module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic.OpticFilm

/-!
# Physical-angle evaluation on the exterior

As in PRS III.E: to sample the metric at an exterior point, evaluate its WKB
expression (in reduced variables) on the physical phase. These formulas apply
to film data, i.e. after specifying the small parameter in the histories.
They also give the variation for linear response problems.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic

set_option autoImplicit false

@[expose] public section
noncomputable section

open Cyl

def angle (s : Site) (u : Film) (x : V 4) : ℝ :=
  s.K * (s.carrier x + u.p x)

/-- Reduced variable, relative to the site background. -/
def cam (s : Site) (u : Film) : Fabric :=
  fun x => u.g x + s.K⁻¹ • u.v (x, angle s u x)

/-- Variation, including the phase shift contribution (wavelengths cancel). -/
def dcam (s : Site) (u h : Film) : Fabric :=
  fun x =>
    h.g x + s.K⁻¹ • h.v (x, angle s u x) +
      h.p x • WJ.dTheta u.v (x, angle s u x)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic
