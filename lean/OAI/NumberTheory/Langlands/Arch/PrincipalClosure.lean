module

public import OAI.NumberTheory.Langlands.Arch.PrincipalWh.Principal
import OAI.NumberTheory.Langlands.Arch.Rect.Lift
import OAI.NumberTheory.Langlands.Arch.Rect.RectBoundsClosure
import OAI.NumberTheory.Langlands.Arch.CrudeClosure
import OAI.NumberTheory.Langlands.Arch.DetectionClosure
import OAI.RepresentationTheory.Langlands.RecurClosure
import OAI.RepresentationTheory.Langlands.CellClosure
import OAI.NumberTheory.Langlands.MGL.IwasawaWeightClosure

/-!
# Whittaker uniqueness and existence on principal series (closure)
-/

public section

namespace OAI.NumberTheory.Langlands.Arch

open RepresentationTheory.Langlands

theorem principalWh : PrincipalWh := by
  exact @Rect.principalWh_proof hasArchRecur Rect.bounds MGL.iwasawaWeightIntegrable crudeWh
    hasArchCell principalDetect

end OAI.NumberTheory.Langlands.Arch
