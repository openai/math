module

public import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.EulerBasic
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.Gauge

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

namespace Deformation

structure Base (k : Type) [Field k] where
  S : Scheme.{0}
  β : S ⟶ Sp k
  integral : IsIntegral S
  projective : IsProjective β
  smooth : Smooth β
  dim : Order.krullDim S = 1

namespace Base

attribute [instance] integral projective smooth

variable {k : Type} [Field k] (B : Base k)

instance : IsProper B.β := B.projective.isProper
instance : IsNoetherian B.S := B.β.noetherian_dom

instance relative_dim : SmoothOfRelativeDimension 1 B.β := by
  refine Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mpr ⟨inferInstance, fun x => ?_⟩
  have := B.β.rdim_eq_dim x
  rw [Scheme.topologicalKrullDim_eq, B.dim] at this
  exact_mod_cast this

/-- Rational place on a base curve. -/
structure Place where
  o : Sp k ⟶ B.S
  eq : o ≫ B.β = 𝟙 _

abbrev Place.point {B : Base k} (p : B.Place) : B.S :=
  p.o (IsLocalRing.closedPoint k)

end Base
end Deformation
end OAI.AlgebraicGeometry.FunctionFieldBSD
