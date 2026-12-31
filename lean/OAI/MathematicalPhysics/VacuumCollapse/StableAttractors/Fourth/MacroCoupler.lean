module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.AxialShape
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Twin
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthRegion

/-!
# Optional twin coupling

The main propagation theorem runs matched twin wave systems. Their off-diagonal
coefficients can be supplied by the user as a `Coupler`; see `Coupler.Good` for
admissibility. The zero coupler gives two uncoupled copies.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth

set_option autoImplicit false

@[expose] public section
noncomputable section

/-- Off-diagonal coefficients (wave acceleration convention).
Used by `back` (on host), `op` (on actual), see `Macro.Twin`. -/
structure Coupler (k : Shape) where
  host : Wave.LinearEq k.Idx
  actual : Wave.LinearEq k.Idx

instance {k : Shape} : Zero (Coupler k) := ⟨⟨0, 0⟩⟩

/-- Complex twin shape field. -/
abbrev Shape.Field (k : Shape) := Twin.Field k.Idx ℂ

/-- Growth rate allowed for propagation in cylinder time. -/
def Shape.rate (k : Shape) (R : Region) : ℝ :=
  match k with
    | .red => match R with
      | .exterior => -1
      | _ => 1
    | _ => -49

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth
