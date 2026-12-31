module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalPAFDefs

/-!
# AF preparation interfaces
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.AFData

set_option autoImplicit false

@[expose] public section
noncomputable section

/-- Spatial dilation, together with homothety. -/
def scale (c : ℝ) (d : AFData) : AFData where
  data := (fun x => d.data.1 (c⁻¹ • x), fun x => c⁻¹ • d.data.2 (c⁻¹ • x))
  mass := c * d.mass

def ball (r : ℝ) : Set (X 3) := {x | len x ≤ r}

def ballGap (J : ℕ) (d d' : AFData) : ℝ :=
  hNorm J (d.data.1 - d'.data.1) (ball 1) +
    hNorm (J-1) (d.data.2 - d'.data.2) (ball 1)

/-- Reference data: AF with extra regularity on a collar of the unit ball. -/
structure IsRef (J : ℕ) (d : AFData) : Prop where
  valid : d.Valid 1200
  mass_pos : 0 < d.mass
  collar : ∃ r : ℝ, 1 < r ∧ HOn J d.data.1 (ball r) ∧ HOn (J-1) d.data.2 (ball r)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.AFData
