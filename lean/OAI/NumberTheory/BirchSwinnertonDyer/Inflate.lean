module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Irr.Fourier

/-!
# Fourier analysis and inflation

Unchanged Fourier blocks (at the trace or pairing level to avoid
model-dependence) under pullback along a finite group quotient map.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Matrix
open scoped ComplexConjugate RepNotation BigOperators

namespace Representation
open _root_.Representation

variable {G H k V : Type*} [Monoid G] [Monoid H] [Field k]
    [AddCommGroup V] [Module k V] (ρ : Representation k G V)
    (φ : H →* G)

@[simp] lemma character_pull (x : H) :
    (ρ.pull φ).character x = ρ.character (φ x) := rfl

/-- Subrepresentations are insensitive to inflation. -/
def subrepresentationPull (hφ : Function.Surjective φ) :
    Subrepresentation ρ ≃o Subrepresentation (ρ.pull φ) where
  toFun P := ⟨P.toSubmodule, fun g => P.apply_mem_toSubmodule (φ g)⟩
  invFun P := ⟨P.toSubmodule, fun g => by
    obtain ⟨x, rfl⟩ := hφ g
    exact P.apply_mem_toSubmodule x⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

theorem irreducible_pull_iff (hφ : Function.Surjective φ) :
    (ρ.pull φ).IsIrreducible ↔ ρ.IsIrreducible :=
  (subrepresentationPull ρ φ hφ).isSimpleOrder_iff.symm

end Representation

namespace BSD.Common

namespace Law

lemma expect_uniform_complex {α : Type*} [Fintype α] [Nonempty α] (f : α → ℂ) :
    (uniform α).expect f = 𝔼 a, f a := by
  rw [expect_uniform, Nat.card_eq_fintype_card, Fintype.expect_eq_sum_div_card]
  simp [Complex.real_smul, div_eq_inv_mul]

end Law

lemma expect_surject_complex {G H : Type*} [Group G] [Group H] [Fintype G] [Fintype H]
    (φ : H →* G) (hφ : Function.Surjective φ) (f : G → ℂ) :
    𝔼 x, f (φ x) = 𝔼 g, f g := by
  rw [← Law.expect_uniform_complex, ← Law.expect_uniform_complex,
    ← Law.expect_map, Law.map_uniform_of_surjective _ hφ]

namespace Irr

variable {G H : Type} [Group G] [Group H] [Finite G]
    (φ : H →* G) (hφ : Function.Surjective φ)

/-- Inflate to an irreducible character on a larger group. -/
def inflate (r : Irr G) : Irr H :=
  of (r.rep.pull φ) ((Representation.irreducible_pull_iff _ _ hφ).mpr inferInstance)

@[simp] lemma char_inflate (r : Irr G) (x : H) :
    (inflate φ hφ r).char x = r.char (φ x) := by simp [inflate]

@[simp] lemma d_inflate (r : Irr G) :
    (inflate φ hφ r).d = r.d := by
  apply Nat.cast_injective (R := ℂ)
  rw [← char_one, char_inflate, map_one, char_one]

theorem inflate_injective : Function.Injective (inflate φ hφ) := by
  intro r s he
  apply Irr.ext
  funext g
  obtain ⟨x, rfl⟩ := hφ g
  rw [← char_inflate φ hφ, he, char_inflate]

@[simp] lemma inflate_one [Finite H] : inflate φ hφ 1 = 1 := by ext; simp

@[simp] lemma inflate_star [Finite H] (r : Irr G) :
    inflate φ hφ (star r) = star (inflate φ hφ r) := by ext; simp

variable [Finite H] (r : Irr G)

theorem trace_inflate (f : G → ℂ) (x : H) :
    ((inflate φ hφ r).fourier (f ∘ φ) * (inflate φ hφ r).matrix x).trace =
      (r.fourier f * r.matrix (φ x)).trace := by
  let := Fintype.ofFinite G
  let := Fintype.ofFinite H
  simp_rw [trace_fourier_mul_matrix, Function.comp_apply, char_inflate, map_mul, map_inv]
  exact expect_surject_complex φ hφ (fun g => f g * r.char (g⁻¹ * φ x))

theorem pairing_inflate (f h : G → ℂ) :
    ((inflate φ hφ r).fourier (f ∘ φ) * ((inflate φ hφ r).fourier (h ∘ φ))ᴴ).trace =
      (r.fourier f * (r.fourier h)ᴴ).trace := by
  let := Fintype.ofFinite G
  let := Fintype.ofFinite H
  simp_rw [trace_mul_fourier_conjTranspose, trace_inflate, Function.comp_apply]
  exact expect_surject_complex φ hφ (fun g => (r.fourier f * r.matrix g).trace * conj (h g))

open scoped ComplexOrder in
lemma fourier_inflate_eq_zero_iff (f : G → ℂ) :
    (inflate φ hφ r).fourier (f ∘ φ) = 0 ↔ r.fourier f = 0 := by
  simp_rw [← Matrix.trace_mul_conjTranspose_self_eq_zero_iff]
  rw [pairing_inflate]

/-- No contribution on new types. Rather than argue directly with
averaging over the kernel, we can use the trace calculation above:
reconstruction from just the inflated types gives back our function,
so all other components vanish by uniqueness of Fourier expansion. -/
theorem fourier_new (f : G → ℂ) {s : Irr H} (hs : s ∉ Set.range (inflate φ hφ)) :
    s.fourier (f ∘ φ) = 0 := by
  classical
  let A (r : Irr H) := if r ∈ Set.range (inflate φ hφ) then r.fourier (f ∘ φ) else 0
  have h : fourierEquiv (f ∘ φ) = A := by
    apply fourierEquiv.symm.injective
    rw [LinearEquiv.symm_apply_apply]
    funext x
    rw [fourierEquiv_symm_apply, Function.comp_apply, ← inversion f]
    apply Fintype.sum_of_injective _ (inflate_injective φ hφ)
    · intro r hr
      simp [show A r = 0 from _root_.ite_eq_right hr]
    · intro r
      simp [A, trace_inflate]
  rw [← fourierEquiv_apply, h]
  exact _root_.ite_eq_right hs

end Irr

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
