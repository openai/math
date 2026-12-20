module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.IntersectionTheory.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import OAI.NumberTheory.Transcendence.Geo.Proj.Defs
public import OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces.FrobeniusGerm

/-!
# Numerical triviality implies torsion
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Mu

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Function

open OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces

class Numerical : Prop where
  torsion {k : Type} [Field k] [IsAlgClosed k] [FFAlg k]
      (p : ℕ) [Fact p.Prime] [CharP k p]
      (X : SchFT k) [IsIntegral X.X] [Smooth X.π] [IsProjective X.π]
      (hd : Order.krullDim X.X = 2)
      (L : X.X.Pic)
      (h : ∀ (C : SchFT k) [IsIntegral C.X] [Smooth C.π] [IsProjective C.π],
        Order.krullDim C.X = 1 → ∀ f : C ⟶ X, (f.hom.picMap L).degree C.π = 0) :
    ∃ n : ℕ, 0 < n ∧ n • L = 0

end OAI.AlgebraicGeometry.FunctionFieldBSD.Mu
