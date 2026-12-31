module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondVenue

/-!
# Exterior of focus boxes

For the matching geometry of the focused construction (K).
`boxes r`: open boxes with temporal radius `r`, spatial radius `4*r`
in axis coordinates. Use radii from `half` to twice that.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job

set_option autoImplicit false
@[expose] public section
noncomputable section

open Veil

variable {c : Source.Config}

/-- Single open focal patch. -/
def spot (j : Job c) (i : j.Id) (r : ℝ) : Set Pt :=
  (j.beam i).a.lab '' {x | |x 0 - j.tv i| < r ∧ radius x < 4*r}

/-- Focus boxes with all echoes. -/
def boxes (j : Job c) (r : ℝ) : Set Pt :=
  {x | ∃ i n, j.echo n x ∈ j.spot i r}

namespace Venue
variable {j : Job c} (v : Venue j)

def half := v.T / 100

/-- Exterior domain for outer expansions: wedge minus source ray and open boxes. -/
def exterior := j.arena \ j.boxes v.half

end Venue

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job
