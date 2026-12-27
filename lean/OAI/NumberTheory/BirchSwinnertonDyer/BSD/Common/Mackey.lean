module

public import Mathlib.RepresentationTheory.Coinduced

/-!
# Restricting a coinduction

A form of Mackey decomposition valid without finite-index assumptions, phrased for a
family of squares of group homomorphisms. We use this for the product over places.

Mathlib's `Representation.coind` uses `f (φ h * g) = ρ h (f g)` with the shift action by
right multiplication. In particular `t i` here is a representative for a double coset
with `H` acting on the *left*.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

variable {H G D : Type*} [Group H] [Group G] [Group D]
variable {ι : Type*} {E : ι → Type*} [∀ i, Group (E i)]

/-- The double-coset data for the Mackey decomposition. No injectivity needed. -/
structure IsMackey (φ : H →* G) (ψ : D →* G) (l : ∀ i, E i →* H)
    (r : ∀ i, E i →* D) (t : ι → G) : Prop where
  comm (i) (e : E i) : φ (l i e) * t i = t i * ψ (r i e)
  cover (g : G) : ∃ h i d, g = φ h * t i * ψ d
  disjoint (h : H) (i j : ι) (d : D) : φ h * t i = t j * ψ d → i = j
  lift (h : H) (i : ι) (d : D) : φ h * t i = t i * ψ d → ∃ e, l i e = h ∧ r i e = d

namespace IsMackey
open Representation

variable {φ : H →* G} {ψ : D →* G} {l : ∀ i, E i →* H} {r : ∀ i, E i →* D}
    {t : ι → G}
variable (sq : IsMackey φ ψ l r t)

variable {k V : Type*} [Semiring k] [AddCommMonoid V] [Module k V]
    (ρ : Representation k H V)

include sq

/-- Restricting to all components of a Mackey decomposition. -/
def restrictLinear :
    coindV φ ρ →ₗ[k] (∀ i, coindV (r i) (ρ.comp (l i))) where
  toFun f i := ⟨fun d ↦ f.1 (t i * ψ d), fun e d ↦ by
    dsimp only
    rw [map_mul, ← mul_assoc, ← sq.comm, mul_assoc]
    exact f.2 _ _⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem restrictLinear_injective : Function.Injective (sq.restrictLinear ρ) := by
  intro f f' he
  ext g
  obtain ⟨h, i, d, rfl⟩ := sq.cover g
  rw [mul_assoc, f.2, f'.2]
  exact congrArg (ρ h) <| congrFun (congrArg Subtype.val (congrFun he i)) d

theorem restrictLinear_surjective : Function.Surjective (sq.restrictLinear ρ) := by
  intro F
  choose hn j dn eqn using sq.cover
  let f : G → V := fun g ↦ ρ (hn g) ((F (j g)).1 (dn g))
  have hf (h i d) (g) (he : g = φ h * t i * ψ d) :
      f g = ρ h ((F i).1 d) := by
    have he' : φ (h⁻¹ * hn g) * t (j g) = t i * ψ (d * (dn g)⁻¹) := by
      rw [map_mul, map_inv, map_mul, map_inv, mul_assoc, inv_mul_eq_iff_eq_mul,
        ← mul_assoc, ← mul_assoc, ← he]
      exact (eq_mul_inv_iff_mul_eq.mpr (eqn g).symm)
    obtain rfl : j g = i := sq.disjoint _ _ _ _ he'
    obtain ⟨e, hl, hr⟩ := sq.lift _ _ _ he'
    have hd : d = r (j g) e * dn g := by simp [hr]
    rw [hd, (F (j g)).2, MonoidHom.comp_apply, ← Module.End.mul_apply, ← map_mul, hl,
      mul_inv_cancel_left]
  refine ⟨⟨f, fun h g ↦ ?_⟩, ?_⟩
  · obtain ⟨h', i, d, rfl⟩ := sq.cover g
    rw [hf (h * h') i d _ (by simp [mul_assoc]), hf h' i d _ rfl, map_mul, Module.End.mul_apply]
  · ext i d
    change f (t i * ψ d) = _
    rw [hf 1 i d _ (by simp), map_one, Module.End.one_apply]

/-- Mackey decomposition (linear equivalence). -/
noncomputable def equiv : coindV φ ρ ≃ₗ[k] (∀ i, coindV (r i) (ρ.comp (l i))) :=
  LinearEquiv.ofBijective (sq.restrictLinear ρ)
    ⟨sq.restrictLinear_injective _, sq.restrictLinear_surjective _⟩

theorem equiv_apply (f : coindV φ ρ) (i) (d) : (sq.equiv ρ f i).1 d = f.1 (t i * ψ d) :=
  rfl

theorem equiv_symm_apply (F) (h i d) :
    ((sq.equiv ρ).symm F).1 (φ h * t i * ψ d) = ρ h ((F i).1 d) := by
  rw [mul_assoc, ((sq.equiv ρ).symm F).2, ← sq.equiv_apply, LinearEquiv.apply_symm_apply]

/-- Mackey decomposition is equivariant. -/
theorem equiv_comm (d) (f) (i) :
    sq.equiv ρ (coind φ ρ (ψ d) f) i =
      coind (r i) (ρ.comp (l i)) d (sq.equiv ρ f i) := by
  ext d'
  change f.1 (t i * ψ d' * ψ d) = f.1 (t i * ψ (d' * d))
  rw [map_mul, mul_assoc]

end IsMackey
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
