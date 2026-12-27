module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Pulse
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Flight

/-! # Criteria on geometric meshes -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord
open scoped TensorProduct
open ExtQ Mesh Function

section
variable {X : Cord meshQ}

theorem honest_mk {H}
    {a : ∀ ℓ : Nat.Primes, GalAbs ℚ → Module.End ℚ_[ℓ.val] (ℚ_[ℓ.val] ⊗[ℚ] X.space)}
    (hm : X.MH () H)
    (hg : ∀ ℓ g, X.Flight () () ℓ g (a ℓ g))
    (c : Module.End ℚ X.space)
    (bar : H.Into H.swap (changeV (starRingEnd ℂ)))
    (one : ∀ ℓ, a ℓ 1 = 1)
    (mul : ∀ ℓ g h, a ℓ (g*h) = a ℓ g * a ℓ h)
    (cont : ∀ (ℓ : Nat.Primes) x (e : Module.Dual ℚ_[ℓ.val] _),
      Continuous (fun g => e (a ℓ g x)))
    (gal : ∀ ℓ, c.baseChange _ = a ℓ qbarConj)
    (fil : ∀ i, ∀ ⦃x⦄, x ∈ H.F i →
      c.baseChange ℂ (changeV (starRingEnd ℂ) x) ∈ H.F i) :
    X.Honest := by
  obtain rfl := hm.eq
  obtain rfl : X.gal = a := funext fun ℓ => funext fun g => (hg ℓ g).eq
  exact ⟨hm, bar, hg, one, mul, cont, RealOp.chosen ⟨gal,fil⟩⟩

theorem Honest.gal_inv (hx : X.Honest) (ℓ g x) :
    X.gal ℓ g (X.gal ℓ g⁻¹ x) = x := by
  rw [← Module.End.mul_apply, ← hx.mul, mul_inv_cancel, hx.one, Module.End.one_apply]

theorem Honest.inv_gal (hx : X.Honest) (ℓ g x) :
    X.gal ℓ g⁻¹ (X.gal ℓ g x) = x := by
  simpa only [inv_inv] using hx.gal_inv ℓ g⁻¹ x
end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord
