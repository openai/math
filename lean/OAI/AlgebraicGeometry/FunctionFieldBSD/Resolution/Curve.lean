module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Resolution.Relative
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.GenericConnected
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.GenericDimension
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.GenericFlat
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth

/-!
# Smooth projective models over a curve
-/

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Resolution

open _root_.AlgebraicGeometry CategoryTheory

/-- Let X be smooth projective geometrically connected over the function
field of a curve. Construct a model with smooth total space. -/
public theorem curve_model [Available] {k K : Type} [Field k] [PerfectField k] [Field K]
    (pos : 0 < ringChar k)
    {X B : Scheme.{0}}
    (s : B ⟶ Sp k) [Smooth s] [IsProjective s] [GeometricallyConnected s]
    (dim : Order.krullDim B = 1)
    (η : Sp K ⟶ B) [Flat η] [Mono η]
    (f : X ⟶ Sp K) [Smooth f] [IsProjective f] [GeometricallyConnected f] :
    ∃ (Y : Scheme.{0}) (p : Y ⟶ B) (i : X ⟶ Y),
      IsPullback i f p η ∧ IsProjective p ∧ Flat p ∧ Surjective p ∧
      Smooth (p ≫ s) ∧ GeometricallyConnected (p ≫ s) ∧ IsIntegral Y ∧
      Order.krullDim Y = 1 + Order.krullDim X := by
  have := GeometricallyConnected.connectedSpace_of_subsingleton s
  have := GeometricallyConnected.connectedSpace_of_subsingleton f
  have := s.isIntegral_of_smooth
  have := f.isIntegral_of_smooth
  obtain ⟨Y, p, i, hi, hp, hs, sq⟩ := smooth_model pos s η f
  have := IsProjective.isProper p
  have := sq.toCommSq.isDominant_generic
  have := s.geomIrreducible_of_smooth
  exact ⟨Y, p, i, sq, hp, p.flat_over_smooth_curve s dim.le,
    inferInstance, hs, sq.geomConnected_generic s, hi,
    by rw [sq.krullDim_generic s, dim]⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.Resolution
