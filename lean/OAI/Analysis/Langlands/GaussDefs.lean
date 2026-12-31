module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-!
# Gaussian-polynomials on a real vector space
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open scoped SchwartzMap Real

namespace OAI.Analysis.Langlands

section algebra
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A positive definite quadratic form on a real vector space. -/
def IsPosQuad (q : E → ℝ) : Prop :=
  ∃ Q : QuadraticForm ℝ E, Q.PosDef ∧ q = Q

/-- A complex-valued polynomial in real coordinates. -/
def IsRealPoly (p : E → ℂ) : Prop :=
  p ∈ Algebra.adjoin ℂ (Set.range fun L : E →ₗ[ℝ] ℂ ↦ ⇑L)

namespace IsRealPoly

variable {p q : E → ℂ}

lemma linear (L : E →ₗ[ℝ] ℂ) : IsRealPoly (⇑L) :=
  Algebra.subset_adjoin ⟨L, rfl⟩

lemma const (c : ℂ) : IsRealPoly (fun _ : E ↦ c) :=
  (Algebra.adjoin ℂ _).algebraMap_mem c

lemma add (hp : IsRealPoly p) (hq : IsRealPoly q) : IsRealPoly (fun x ↦ p x + q x) :=
  (Algebra.adjoin ℂ _).add_mem hp hq

lemma mul (hp : IsRealPoly p) (hq : IsRealPoly q) : IsRealPoly (fun x ↦ p x * q x) :=
  (Algebra.adjoin ℂ _).mul_mem hp hq

end IsRealPoly

end algebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The subspace of Schwartz functions given by a polynomial times
`exp (-π * q x)`, typically with `q` positive definite quadratic. -/
def gaussSubmodule (q : E → ℝ) : Submodule ℂ 𝓢(E, ℂ) where
  carrier := {f | ∃ p, IsRealPoly p ∧ ∀ x, f x = p x * (Real.exp (-π * q x) : ℂ)}
  zero_mem' := ⟨_, IsRealPoly.const 0, by simp⟩
  add_mem' := by
    rintro f g ⟨p, hp, hf⟩ ⟨p', hp', hg⟩
    exact ⟨_, hp.add hp', by simp [hf, hg, add_mul]⟩
  smul_mem' := by
    rintro c f ⟨p, hp, hf⟩
    exact ⟨_, (IsRealPoly.const c).mul hp, by simp [hf, mul_assoc]⟩

lemma mem_gaussSubmodule (q : E → ℝ) (f : 𝓢(E, ℂ)) :
    f ∈ gaussSubmodule q ↔
    ∃ p, IsRealPoly p ∧ ∀ x, f x = p x * (Real.exp (-π * q x) : ℂ) := Iff.rfl

end OAI.Analysis.Langlands
