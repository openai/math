module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Pin.Stencil
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Pin.Cell.Interpolation

/-!
# Pencil interpolation
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common AlgebraicGeometry CategoryTheory Limits

namespace BSD.P6.Spray.Pin

open BSD.Plate Filter Topology
open scoped Analytic

variable {k : Type} [Field k] {X Y Z B : QP k} {v : k →+* ℂ}

theorem exists_stencil (v : k →+* ℂ) (j : Y ⟶ QP.ga k) (hy : Y.Dim 1)
    (fin : IsFinite j.hom.scheme.left)
    (c : Y.space.pt (.id k)) (good : Function.Bijective (j.hom.tangent c)) :
    Nonempty (Stencil v j c) := by
  exact Cell.exists_stencil v j hy fin c good

end BSD.P6.Spray.Pin

end OAI.NumberTheory.BirchSwinnertonDyer
