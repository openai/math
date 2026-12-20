module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.Chern
public import OAI.NumberTheory.Transcendence.Geo.Proj.Defs
public import OAI.AlgebraicGeometry.FunctionFieldBSD.IntersectionTheory.Defs

/-!
# Degree describes H² on geometric curves
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Mu

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Function

class Curves : Prop where
  prime {k : Type} [Field k] [IsAlgClosed k]
      {X : Scheme.{0}} (s : X ⟶ Sp k) [Smooth s] [IsProjective s]
      [ConnectedSpace X] (hd : Order.krullDim X = 1)
      {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0) :
    (∃ L : X.Pic, L.degree s = 1) ∧
    ∃ e : H ℓ X 2 ≃+ ZMod ℓ, ∀ L : X.Pic,
      e (c1 (.of_field s hℓ) L) = L.degree s

  adic {k : Type} [Field k] [IsAlgClosed k]
      {X : Scheme.{0}} (s : X ⟶ Sp k) [Smooth s] [IsProjective s]
      [ConnectedSpace X] (hd : Order.krullDim X = 1)
      {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0) :
    (∃ L : X.Pic, L.degree s = 1) ∧
    ∃ e : HZ ℓ X 2 ≃ₗ[ℤ_[ℓ]] ℤ_[ℓ], ∀ L : X.Pic,
      e (c1Z (.of_field s hℓ) L) = L.degree s

end OAI.AlgebraicGeometry.FunctionFieldBSD.Mu
