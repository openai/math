module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.VerticalData
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Actual

/-!
# The vertical model
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common CategoryTheory

namespace BSD.Plate.QP

variable {R S : Type} [CommRing R] [CommRing S]
variable {X Y : QP R}

noncomputable def vertical (X : QP R) : X.VerticalData := by
  exact Actual.packModel X

theorem vertical_d_raw (u : X ⟶ Y) {x : X.space.All} {α : Y.Raw}
    (h : Y.vertical.Fresh α (u.hom.allApp x)) :
    X.vertical.d (u.raw α) x = u.raw (Y.vertical.d α) x := by
  exact Actual.d_raw u h

theorem vertical_d_bc (X : QP R) (a : R →+* S) (α : X.Raw) :
    (X.bc a).vertical.d (X.rawBC a α) = X.rawBC a (X.vertical.d α) := by
  exact Actual.d_bc X a α

theorem vertical_reg_comp (u : X ⟶ Y) {x : X.space.All} {f : Y.space.All → ℂ}
    (h : Y.vertical.FiberReg f (u.hom.allApp x)) :
    X.vertical.FiberReg (f ∘ u.hom.allApp) x := by
  exact Actual.reg_comp u h

end BSD.Plate.QP

end OAI.NumberTheory.BirchSwinnertonDyer
