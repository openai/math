module

public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Finite-dimensional dial selection for master score labels. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open Module

variable {α : Type}

/-- Choose labels `Fin n → ℝ`: named coordinates from `S` spanning `S`.
Extend projection linearly to every real-valued function on `α`. -/
structure Dials (S : Set (α → ℝ)) where
  n : ℕ
  name : Fin n → α → ℝ
  inS (i) : name i ∈ S
  span : S ⊆ Submodule.span ℝ (Set.range name)
  val : (α → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] ℝ
  coord (i) (y) : val (name i) y = y i

theorem Dials.exists (S : Set (α → ℝ)) (h : FiniteDimensional ℝ (Submodule.span ℝ S)) :
    Nonempty (Dials S) := by
  classical
  obtain ⟨b, hb, hs, hi⟩ := exists_linearIndependent ℝ S
  have hs' : Submodule.span ℝ (Set.range (Subtype.val (p := (· ∈ b)))) = Submodule.span ℝ S := by
    simpa using hs
  rw [← hs'] at h
  have := (Basis.span hi).linearIndependent.finite
  let : Fintype b := Fintype.ofFinite _
  let n := Fintype.card b
  let e : Fin n ≃ b := (Fintype.equivFin _).symm
  let name : Fin n → α → ℝ := Subtype.val ∘ e
  have H : LinearIndependent ℝ name := hi.comp _ e.injective
  let p : Fin n → (Fin n → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj
  obtain ⟨v, hv⟩ := ((Basis.span H).constr ℝ p).exists_extend
  refine ⟨n, name, fun i => hb (e i).2, ?_, v, fun i y => ?_⟩
  · unfold name
    rw [Function.Surjective.range_comp e.surjective, hs']
    exact Submodule.subset_span
  · have h := LinearMap.congr_fun hv ((Basis.span H) i)
    rw [Basis.constr_basis, Basis.span_apply] at h
    exact LinearMap.congr_fun h y
