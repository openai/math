module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.Spec
public import OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces.FrobeniusGerm

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

/-- Bridge: positioning and geometric deformation theorem. -/
class GeometricDeformation : Prop where
  move {k : Type} [Field k] [IsAlgClosed k] [OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces.FFAlg k]
      (p : ℕ) [Fact p.Prime] [CharP k p]
      (Y : SchFT k) [IsProjective Y.π] [Smooth Y.π] [IsIntegral Y.X]
      (dim : Order.krullDim Y.X = 2) :
    ∃ (d : ℕ) (U : Panel k d) (f : U.X ⟶ Y.X),
      f ≫ Y.π = U.π ∧ (∃ V : Y.X.Opens, V ≠ ⊥ ∧ IsIso (f ∣_ V)) ∧
      Smooth U.π ∧ Smooth (U.ι 1 ≫ U.π) ∧
      ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ p → ∃ D : DeformationData U, ∀ t : ℕ, D.Sufficient (ℓ ^ t)

end OAI.AlgebraicGeometry.FunctionFieldBSD
