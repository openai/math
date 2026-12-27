module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Cohomology
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.RGlobal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Boundary.Maps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.Trunc
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Compare

/-!
# GAGA for algebraic log forms on smooth projectives
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open BSD.Common
open scoped BSD.Common.Analytic

namespace Boundary

variable {X : QP ℂ} (D : Boundary X)

theorem formsHol_QI (hx : X.Proj) :
    (D.formsHol (.id ℂ)).RΓ.QI := by
  exact (D.comparison_defect hx).1

theorem formsHol_tail_QI (hx : X.Proj) (p : ℤ) :
    ((D.formsHol (.id ℂ)).tail p).RΓ.QI := by
  exact (D.comparison_defect hx).2 p

end Boundary
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
