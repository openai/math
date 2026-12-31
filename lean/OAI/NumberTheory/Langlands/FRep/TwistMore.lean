module

public import OAI.NumberTheory.Langlands.FRep.FRepOp

/-!
# More strict identities about twisting
-/

public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FRep

variable {k : Type} {G : Type*} [Field k] [Group G]

variable (V : Type) [AddCommGroup V] [Module k V] [FiniteDimensional k V] in
/-- Extensionality when the vector space is definitionally the same.
Use `apply FRep.ext_action V`. -/
theorem ext_action {r r' : Representation k G V}
    (h : ∀ g x, r g x = r' g x) : of r = of r' :=
  congrArg of (MonoidHom.ext fun g => LinearMap.ext (h g))

variable (X Y : FRep k G) (χ ψ : G →* k)

open scoped TensorProduct

theorem tensor_twist_twist :
    (X.twist χ).tensor (Y.twist ψ) = (X.tensor Y).twist (χ * ψ) := by
  apply congrArg (of (W := X ⊗[k] Y) (k := k) (G := G))
  apply MonoidHom.ext
  intro g
  apply TensorProduct.ext'
  intro x y
  change (χ g • X.ρ g x) ⊗ₜ[k] (ψ g • Y.ρ g y) =
    (χ g * ψ g) • (X.ρ g x ⊗ₜ[k] Y.ρ g y)
  rw [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, mul_smul]

theorem tensor_twist : X.tensor (Y.twist χ) = (X.tensor Y).twist χ := by
  simpa only [twist_one, one_mul] using tensor_twist_twist X Y 1 χ

theorem twist_tensor : (X.twist χ).tensor Y = (X.tensor Y).twist χ := by
  simpa only [twist_one, mul_one] using tensor_twist_twist X Y χ 1

theorem twist_pi {ι : Type} [Finite ι] (X : ι → FRep k G) (χ : G →* k) :
    (pi X).twist χ = pi fun i => (X i).twist χ := rfl

theorem twist_zero : (0 : FRep k G).twist χ = 0 := by
  apply ext_action (k := k) Unit
  exact fun _ _ => Subsingleton.elim ..

theorem linHom_twist_twist :
    (X.twist χ).linHom (Y.twist ψ) = (X.linHom Y).twist (ψ * invChar χ) := by
  apply ext_action (X →ₗ[k] Y)
  intro g f
  apply LinearMap.ext
  intro x
  change ψ g • Y.ρ g (f (χ g⁻¹ • X.ρ g⁻¹ x)) =
    (ψ g * χ g⁻¹) • Y.ρ g (f (X.ρ g⁻¹ x))
  rw [map_smul, map_smul, mul_smul]

theorem linHom_twist_same :
    (X.twist χ).linHom (Y.twist χ) = X.linHom Y := by
  rw [linHom_twist_twist, mul_invChar, twist_one]

end OAI.NumberTheory.Langlands.FRep
