module

public import OAI.NumberTheory.Transcendence.Deep.Et.Adic
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Defs

/-!
# Specification of Gysin long exact sequence with Frobenius action

We record only the properties needed for trace and weight arguments.
Fx etc. here are *semilinear* automorphisms over q-power, so pullback
gives arithmetic Galois action.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Fld

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Function

open Et

namespace Gysin

structure Sequence (ℓ : ℕ) [Fact ℓ.Prime] (c q : ℕ) {X Y U : Scheme.{0}}
    (j : U ⟶ X) (Fx : X ⟶ X) (Fy : Y ⟶ Y) (Fu : U ⟶ U) where
  push (i : ℤ) : cohomQ Y ℓ (i - 2*c) →ₗ[ℚ_[ℓ]] cohomQ X ℓ i
  boundary {i i' : ℤ} (e : i+1=i') :
    cohomQ U ℓ i →ₗ[ℚ_[ℓ]] cohomQ Y ℓ (i' - 2*c)
  left {i i'} (e : i+1=i') : Function.Exact (boundary e) (push i')
  middle (i) : Function.Exact (push i) (pullQ ℓ i j)
  right {i i'} (e : i+1=i') : Function.Exact (pullQ ℓ i j) (boundary e)
  equiv_push (i x) :
    pullQ ℓ _ Fx (push i x) = push i (((q : ℚ_[ℓ])⁻¹ ^ c) • pullQ ℓ _ Fy x)
  equiv_boundary {i i'} (e : i+1=i') (x) :
    ((q : ℚ_[ℓ])⁻¹ ^ c) • pullQ ℓ _ Fy (boundary e x) = boundary e (pullQ ℓ _ Fu x)

class Available : Prop where
  exists_sequence {k : Type} [Field k] [IsAlgClosed k]
    (ℓ : ℕ) [Fact ℓ.Prime] (hl : (ℓ : k) ≠ 0)
    (c q : ℕ) (hq : Nat.Coprime q ℓ)
    {X Y U : Scheme.{0}}
    (π : X ⟶ Sp k) [IsSFT π] [Smooth π]
    (t : Y ⟶ X) [IsClosedImmersion t] [Smooth (t ≫ π)]
    (hc : ∀ y, π.rdim (t y) = (t ≫ π).rdim y + c)
    (j : U ⟶ X) [IsOpenImmersion j]
    (hj : Set.range j = (Set.range t)ᶜ)
    (Fx : X ⟶ X) [IsIso Fx] (Fy : Y ⟶ Y) [IsIso Fy] (Fu : U ⟶ U)
    (wy : t ≫ Fx = Fy ≫ t) (wu : j ≫ Fx = Fu ≫ j)
    (σ : k →+* k) (hs : ∀ x, σ x = x^q) (w : Fx ≫ π = π ≫ Sp.map σ) :
    Nonempty (Sequence ℓ c q j Fx Fy Fu)

end Gysin
end OAI.AlgebraicGeometry.FunctionFieldBSD.Fld
