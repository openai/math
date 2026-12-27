module

public import Mathlib.RepresentationTheory.Coinduced
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.GroupTheory.Index

/-!
# Right coset decomposition of coinduced representations

Here coinduction uses the convention `f (φ h * g) = ρ h (f g)`.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

variable {H G : Type*} [Group H] [Group G]

namespace BSD.Common

variable {ι : Type*}

/-- Representatives of right cosets of the range of a homomorphism. -/
structure IsTransversal (φ : H →* G) (t : ι → G) : Prop where
  cover (g : G) : ∃ h i, g = φ h * t i
  disjoint (h : H) (i j : ι) : φ h * t i = t j → i = j

namespace IsTransversal

/-- Standard transversal: inverses of representatives for left cosets. -/
theorem standard (φ : H →* G) : IsTransversal φ (fun i : G ⧸ φ.range => i.out⁻¹) where
  cover g := by
    let i : G ⧸ φ.range := ↑(g⁻¹)
    have he : (↑(g⁻¹) : G ⧸ φ.range) = ↑i.out := i.out_eq.symm
    obtain ⟨h, hh⟩ := QuotientGroup.eq.mp he
    exact ⟨h, i, by simp [hh]⟩
  disjoint h i j he := by
    change φ h * i.out⁻¹ = j.out⁻¹ at he
    have hi : (↑(j.out) : G ⧸ φ.range) = ↑(i.out) :=
      QuotientGroup.eq.mpr ⟨h, by rw [← he, inv_mul_cancel_right]⟩
    exact j.out_eq.symm.trans (hi.trans i.out_eq) |>.symm

open Representation

variable {k V : Type*} [Semiring k] [AddCommMonoid V] [Module k V]
    {φ : H →* G} {t : ι → G} (ht : IsTransversal φ t) (ρ : Representation k H V)

def restrictLinear (φ : H →* G) (t : ι → G) (ρ : Representation k H V) :
    coindV φ ρ →ₗ[k] (ι → V) where
  toFun f i := f.1 (t i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

include ht

theorem injective : Function.Injective (restrictLinear φ t ρ) := by
  intro f f' he
  ext g
  obtain ⟨h, i, rfl⟩ := ht.cover g
  rw [f.2, f'.2]
  exact congrArg (ρ h) (congrFun he i)

theorem surjective (hinj : Function.Injective φ) :
    Function.Surjective (restrictLinear φ t ρ) := by
  intro v
  choose hn j eqn using ht.cover
  let f : G → V := fun g ↦ ρ (hn g) (v (j g))
  have hf (g h i) (he : g = φ h * t i) : f g = ρ h (v i) := by
    have hji : j g = i := ht.disjoint (h⁻¹ * hn g) _ _ (by
      rw [map_mul, map_inv, mul_assoc, inv_mul_eq_iff_eq_mul, ← eqn, he])
    have hhn : hn g = h := hinj (mul_right_cancel (b := t i) (by rw [← he, ← hji, ← eqn]))
    simp [f, hji, hhn]
  refine ⟨⟨f, ?_⟩, ?_⟩
  · intro h g
    obtain ⟨h', i, rfl⟩ := ht.cover g
    rw [hf _ (h * h') i (by simp [mul_assoc]), hf _ h' i rfl, map_mul, Module.End.mul_apply]
  · ext i
    change f (t i) = _
    rw [hf _ 1 i (by simp), map_one, Module.End.one_apply]

/-- Linear equivalence by evaluating at the coset representatives. -/
noncomputable def equiv (hinj : Function.Injective φ) : coindV φ ρ ≃ₗ[k] (ι → V) :=
  LinearEquiv.ofBijective (restrictLinear φ t ρ) ⟨ht.injective ρ, ht.surjective ρ hinj⟩

theorem equiv_apply (hinj : Function.Injective φ) (f : coindV φ ρ) (i) :
    ht.equiv ρ hinj f i = f.1 (t i) := rfl

theorem equiv_symm_apply (hinj : Function.Injective φ) (v) (h i) :
    ((ht.equiv ρ hinj).symm v).1 (φ h * t i) = ρ h (v i) := by
  rw [((ht.equiv ρ hinj).symm v).2, ← ht.equiv_apply ρ hinj, LinearEquiv.apply_symm_apply]

end IsTransversal
end BSD.Common

namespace Representation
open _root_.Representation
open BSD.Common

section Module

variable {k V : Type*} [Ring k] [AddCommGroup V] [Module k V]
    (φ : H →* G) (ρ : Representation k H V) [Module.Finite k V] [φ.range.FiniteIndex]

instance [IsNoetherianRing k] : Module.Finite k (coindV φ ρ) :=
  Module.Finite.of_injective _ ((IsTransversal.standard φ).injective ρ)

theorem finrank_coindV [StrongRankCondition k] [Module.Free k V] (hinj : Function.Injective φ) :
    Module.finrank k (coindV φ ρ) = φ.range.index * Module.finrank k V := by
  let := Fintype.ofFinite (G ⧸ φ.range)
  rw [((IsTransversal.standard φ).equiv ρ hinj).finrank_eq, Module.finrank_pi_fintype]
  simp [Subgroup.index, Nat.card_eq_fintype_card]

end Module

variable {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    (φ : H →* G) (ρ : Representation k H V)

/-- Invariants of a coinduction, by evaluation at the identity. -/
def coindInvariantsEquiv : (coind φ ρ).invariants ≃ₗ[k] ρ.invariants where
  toFun f := ⟨f.1.1 1, fun h ↦ by
    rw [← f.1.2, mul_one, ← one_mul (φ h)]
    exact congrFun (congrArg Subtype.val (f.2 (φ h))) 1⟩
  invFun v := ⟨⟨fun _ ↦ v.1, fun h _ ↦ (v.2 h).symm⟩, fun _ ↦ rfl⟩
  left_inv f := by
    ext g
    have hh : f.1.1 (1 * g) = f.1.1 1 := congrFun (congrArg Subtype.val (f.2 g)) 1
    rw [one_mul] at hh
    exact hh.symm
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end Representation

end OAI.NumberTheory.BirchSwinnertonDyer
