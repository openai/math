module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcX

/-!
# Far region coordinates

For the double-null exterior.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global

set_option autoImplicit false

@[expose] public section
noncomputable section

/-- Retarded time coordinate u: spatial coordinates `(-u)θ`. -/
def ret (x : X 4) : ℝ := -len (X.tail x)

/-- The y coordinate: for u negative, the zeroth rectangular coordinate is yu. -/
def uncY (x : X 4) : ℝ := x 0 / ret x

namespace Q

/-- (u,y,θ) to rectangular far coordinates, θ unit and u negative. -/
def projectBasic (u y : ℝ) (n : X 3) : X 4 :=
  X.cons (u * y) (-u • n)

/-- Region in rectangular coordinates corresponding to a planar domain
in the negative-u half plane. -/
def base (s : Set (ℝ × ℝ)) : Set (X 4) :=
  {x | (ret x, uncY x) ∈ s}

end Q

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global
