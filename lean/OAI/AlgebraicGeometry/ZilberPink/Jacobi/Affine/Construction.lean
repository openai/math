module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Affine.Basic
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.ConstantFields
import OAI.NumberTheory.Transcendence.Geo.An.Connectivity
import OAI.NumberTheory.Transcendence.Geo.An.SolDense
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth

/-!
# Making a hut
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi
open OAI.NumberTheory.Transcendence AG PeriodBounds.MarkedSystems

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]

open scoped TensorProduct
open _root_.AlgebraicGeometry

variable (A : Type) [CommRing A] [Algebra E A]

omit [FiniteDimensional ℚ E] in
lemma geometric [Algebra.Smooth E A] (h : ConnectedSpace (Sol (algebraMap E ℂ) A))
    (F : Type) [Field F] [Algebra E F] : IsDomain (A ⊗[E] F) := by
  let B := ℂ ⊗[E] A
  let X := SFT.aff ℂ B
  have : Smooth X.π :=
    (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
      (RingHom.smooth_algebraMap.mpr inferInstance)
  let e : Sol (algebraMap E ℂ) A ≃ₜ X.pt (Sp.pt (RingHom.id ℂ)) :=
    (Sol.tensorHomeomorph (σ := RingHom.id ℂ)).symm.trans (Sol.ptHomeo ..)
  have := (X.connected_complex_pt_iff _).mp (e.surjective.connectedSpace e.continuous)
  have d : IsDomain B := (affine_isIntegral_iff _).mp X.π.isIntegral_of_smooth
  exact PeriodBounds.ReturnBounds.Geometric.descend (L := ℂ) .of_algClosed F

/-- Pack a hut. Typically use locally when constructing an existential:
first work abstractly with the ring (e.g. abstract chart or universal
property), show smooth and connected, then give the hut. Avoid carrying
around a `house` term as it could interfere with instance search. -/
abbrev house [Algebra.Smooth E A] (h : ConnectedSpace (Sol (algebraMap E ℂ) A)) :
    AffineChart E where
  A := A
  rat := Algebra.compHom A (algebraMap ℚ E)
  geometric := geometric A h
  a := Classical.ofNonempty

end OAI.AlgebraicGeometry.ZilberPink.Jacobi
