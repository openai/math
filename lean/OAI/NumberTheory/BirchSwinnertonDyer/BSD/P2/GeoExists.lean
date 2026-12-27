module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Geo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.Line
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GeoExistsImpl

/-!
# Construction of geometric pencil data
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
open Common
local notation "𝕂" => AlgebraicClosure ℚ

/-- One can choose geometric pencil data whenever `x`, `y` present a finite map. -/
theorem GPencilData.exists (X : Curve 𝕂) (L : LineBundle X.toSch) (x y : L.Section)
    (deg : 0 < L.degree) (h : ∀ p : X.pts 𝕂, x.app p ≠ 0 ∨ y.app p ≠ 0) :
    Nonempty (GPencilData X L x y) := by
  exact GPencilData.exists_impl X L x y deg h

/-- The standard pencil is geometric. -/
theorem Pencil.line_isGeom : Pencil.line.IsGeom := by
  exact Pencil.line_isGeom_impl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
