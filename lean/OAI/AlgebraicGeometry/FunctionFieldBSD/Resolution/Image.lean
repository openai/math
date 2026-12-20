module

public import OAI.NumberTheory.Transcendence.Geo.Point.Density

/-! Integrality of scheme-theoretic image. -/

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Resolution

open _root_.AlgebraicGeometry CategoryTheory

public lemma integral_image {X Y : Scheme.{0}} [IsIntegral X] (f : X ⟶ Y)
    [QuasiCompact f] : IsIntegral f.image := by
  have := IsSchemeTheoreticallyDominant.isReduced f.toImage
  have : IrreducibleSpace f.image := by
    rw [irreducibleSpace_def, Set.top_eq_univ, ← f.toImage.denseRange.closure_range, ← Set.image_univ]
    exact (((irreducibleSpace_def X).mp inferInstance).image _ f.toImage.continuous.continuousOn).closure
  exact isIntegral_of_irreducibleSpace_of_isReduced _

end OAI.AlgebraicGeometry.FunctionFieldBSD.Resolution
