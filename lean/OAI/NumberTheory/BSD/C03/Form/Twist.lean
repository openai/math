module

public import OAI.NumberTheory.BSD.C03.Form.Basic
public import OAI.NumberTheory.BSD.C03.Tensor

/-!
# Twist by a form of the unit

Use `tw` on bundles, `twist` on forms. See also `TwistMaps` for the relations.
-/

@[expose] public section
noncomputable section
open OAI.NumberTheory.ShaFiniteness Stage Obj

namespace OAI.NumberTheory.BSD.AC.Form

variable {A : AC} [A.Tensor] {X : A.G.Obj} (L : A.Form A.G.unit)

/-- Twist a bundle by a form of the unit. The fiber doesn't change; the
object is tensored on the left with `L.obj`. -/
@[implicit_reducible] def tw (B : A.Bundle) : A.Bundle :=
  (L.bundle ⊗ᵦ B).transport B.fiber.unitLeft

/-- The tautological iso associated to `tw`. -/
def twIso (B : A.Bundle) : L.bundle ⊗ᵦ B ≅ᵦ L.tw B :=
  (L.bundle ⊗ᵦ B).transportIso _

@[simp] theorem twIso_obj (B : A.Bundle) : (L.twIso B).obj = .refl _ := rfl

@[simp] theorem twIso_fiber (B : A.Bundle) :
    (L.twIso B).fiber = B.fiber.unitLeft := rfl

def twist (M : A.Form X) : A.Form X :=
  (L.tw M.bundle).form

end OAI.NumberTheory.BSD.AC.Form
