module

public import OAI.NumberTheory.Transcendence.Geo.Proj.Ample
public import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

namespace Deformation

/-- Bundling for positioning. -/
structure Surface (k : Type) [Field k] where
  X : Scheme.{0}
  s : X ⟶ Sp k
  integral : IsIntegral X
  projective : IsProjective s
  smooth : SmoothOfRelativeDimension 2 s

namespace Surface

variable {k : Type} [Field k] (S : Surface k)

attribute [instance] integral projective smooth

instance proper : IsProper S.s := S.projective.isProper

instance : Smooth S.s := (Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mp S.smooth).1

theorem rdim (x : S.X) : S.s.rdim x = 2 :=
  (Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mp S.smooth).2 x

theorem dim : Order.krullDim S.X = 2 := by
  rw [← Scheme.topologicalKrullDim_eq, S.s.dim_eq_iSup_rdim]
  simp [S.rdim]

end Surface
end Deformation
end OAI.AlgebraicGeometry.FunctionFieldBSD
