module

public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import OAI.NumberTheory.Langlands.HasRank

import OAI.NumberTheory.Langlands.ExteriorMap
import OAI.NumberTheory.Langlands.HasRank.AlgebraBasic
import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-!
# Ranks of exterior powers
-/

public section
namespace OAI.NumberTheory.Langlands

open scoped TensorProduct

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]

lemma Exterior.projective [Module.Projective R M] (n : ℕ) :
    Module.Projective R (⋀[R]^n M) := by
  obtain ⟨i,hi⟩ := Module.Projective.out (R := R) (P := M)
  let p := Finsupp.linearCombination R (id : M → M)
  apply Module.Projective.of_split (exteriorPower.map n i) (exteriorPower.map n p)
  rw [← exteriorPower.map_comp, show p ∘ₗ i = LinearMap.id from LinearMap.ext hi,
    exteriorPower.map_id]

lemma FiniteProjective.exterior (h : FiniteProjective R M) (n : ℕ) :
    FiniteProjective R (⋀[R]^n M) := by
  cases h
  exact ⟨inferInstance, Exterior.projective _⟩

lemma FiniteProjective.rankAtStalk_exterior (h : FiniteProjective R M) (n : ℕ)
    (p : PrimeSpectrum R) :
    Module.rankAtStalk (⋀[R]^n M) p = (Module.rankAtStalk M p).choose n := by
  have := (h.exterior n).projective
  cases h
  rw [Module.rankAtStalk_eq, Module.rankAtStalk_eq]
  let K := p.asIdeal.ResidueField
  change Module.finrank K (K ⊗[R] ↥(⋀[R]^n M)) = (Module.finrank K (K ⊗[R] M)).choose n
  rw [((isBC_extendSL R K M).exterior n).fromTensor.finrank_eq, exteriorPower.finrank_eq]

variable {r : ℕ}
lemma HasRank.exterior (h : HasRank R M r) (n : ℕ) :
    HasRank R (⋀[R]^n M) (r.choose n) :=
  ⟨h.toFiniteProjective.exterior n, fun p => by
    rw [h.toFiniteProjective.rankAtStalk_exterior, h.rank]⟩

lemma HasRank.det (h : HasRank R M r) : HasRank R (⋀[R]^r M) 1 := by
  simpa using h.exterior r

lemma HasRank.exterior_subsingleton (h : HasRank R M r) {n : ℕ} (hn : r < n) :
    Subsingleton (⋀[R]^n M) :=
  (Nat.choose_eq_zero_of_lt hn ▸ h.exterior n : HasRank R _ 0).subsingleton

lemma HasRank.alt_eq_zero {N : Type} [AddCommGroup N] [Module R N]
    (h : HasRank R M r) {n : ℕ} (hn : r < n) (g : M [⋀^Fin n]→ₗ[R] N) : g = 0 := by
  have := h.exterior_subsingleton hn
  apply exteriorPower.alternatingMapLinearEquiv.injective
  apply LinearMap.ext
  intro x
  rw [show x = 0 from Subsingleton.elim .., map_zero, map_zero]

end OAI.NumberTheory.Langlands
