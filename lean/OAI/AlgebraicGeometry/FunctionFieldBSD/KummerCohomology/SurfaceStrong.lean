module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.Strong

/-!
# Strong surface theorem
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Mu

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Function

open OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces

class SurfaceStrong : Prop where
  tate {k : Type} [Field k] [IsAlgClosed k] [FFAlg k]
    (p : ℕ) [Fact p.Prime] [CharP k p] (ℓ : ℕ) [Fact ℓ.Prime] (ne : ℓ ≠ p)
    (X : SchFT k) [Smooth X.π] [IsProjective X.π] (dim : Order.krullDim X.X ≤ 2) :
    StrongTate p ℓ X

end OAI.AlgebraicGeometry.FunctionFieldBSD.Mu
