module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.StatementsAbelianEuler
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point

/-!
# Weierstrass chart

For relating abelian-variety statements to equations.
Use assuming the Weierstrass discriminant is nonzero (elliptic).
As usual, `toAffine.Point` includes the point at infinity.
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points

open scoped Classical

variable {K : Type} [Field K]

/-- Identification on field points, natural in the field. -/
structure CubicChart (A : Points K) (E : WeierstrassCurve K) where
  equiv (F : Type) [Field F] [Algebra K F] :
    A.pts F ≃+ (E.baseChange F).toAffine.Point
  natural {F L : Type} [Field F] [Field L] [Algebra K F] [Algebra K L]
      (g : F →ₐ[K] L) (x : A.pts F) :
    equiv L (A.map g.toRingHom g.comp_algebraMap x) =
      WeierstrassCurve.Affine.Point.map g (equiv F x)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points
