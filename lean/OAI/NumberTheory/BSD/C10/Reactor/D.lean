module
public import OAI.NumberTheory.BSD.C03.Form.Basic
public import OAI.NumberTheory.BSD.C03.Slope.Defs
public import OAI.NumberTheory.BSD.Prob.Degree.Neutral
import OAI.NumberTheory.BSD.C03.Form.Sub

/-!
# Degree of a form

We use the same degree as for a bundle, but with cuts of the given generic object
rather than the (defeq) fiber of the chosen representative.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.AC
open HeckeWeil.AR ShaFiniteness Stage Obj
variable {A : AC} {X : A.G.Obj}

namespace Form
variable (L : A.Form X)

/-- Degree on generic cuts. -/
protected def D : Degree X.Cut := L.bundle.D

def Neutral : Prop := L.bundle.Neutral

theorem D_eq : L.D = L.bundle.D := rfl
theorem closed_D : L.D.Closed := L.bundle.closed_D
theorem reg_D : L.D.reg = L.Good := rfl
theorem extd_D : L.D.extd = L.deg := rfl
theorem d_top : L.D.d ⊤ = L.mass := L.bundle.price_top

end Form

namespace Bundle
variable (B : A.Bundle)

private theorem neutral_D_local : B.D.Neutral ↔ B.Neutral :=
  B.D.neutral_iff_call_put.trans B.semistable_iff_slopes.symm

theorem form_D : B.form.D = B.D :=
  Degree.extd_ext _ _ fun U => form_deg B U

end Bundle

theorem Form.neutral_D (L : A.Form X) : L.D.Neutral ↔ L.Neutral :=
  L.bundle.neutral_D_local

theorem Bundle.form_neutral (B : A.Bundle) : B.form.Neutral ↔ B.Neutral := by
  rw [← Form.neutral_D, B.form_D, B.neutral_D_local]

end OAI.NumberTheory.BSD.AC
