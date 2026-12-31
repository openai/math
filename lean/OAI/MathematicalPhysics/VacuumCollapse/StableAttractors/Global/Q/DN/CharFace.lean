module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.DN.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Rect

/-!
# Characteristic face data
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.DN

set_option autoImplicit false

@[expose] public section
noncomputable section

/-- Hypotheses on the two faces of a characteristic rectangle.
`vo` is prescribed on the outgoing face, `vi` on the incoming face.
Only incoming components on each face (A on outgoing, B on incoming)
are used as data to solve; the rest will match as well, by tangential
equations on the faces. -/
structure Faces (R : Rect) (vo vi : Field) : Prop where
  out_smooth : COn 1 vo (tube R.onOut)
  in_smooth : COn 1 vi (tube R.onIn)
  onOut : ∀ x ∈ tube R.onOut, OutAt vo x
  onIn : ∀ x ∈ tube R.onIn, InAt vi x
  agree : Set.EqOn vo vi (tube {R.corner})
  corner : ∀ x ∈ tube {R.corner}, CornerAt vo x

/-- Solution, matching the full data. -/
structure Development (k : ℕ) (R : Rect) (vo vi v : Field) : Prop
    extends Sol k v R.region where
  onOut : Set.EqOn v vo (tube R.onOut)
  onIn : Set.EqOn v vi (tube R.onIn)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.DN
