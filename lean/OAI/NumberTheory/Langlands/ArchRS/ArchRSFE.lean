module

public import OAI.RepresentationTheory.Langlands.PrincipalDense.Dense
public import OAI.NumberTheory.Langlands.ArchRS.Factor
public import OAI.NumberTheory.Langlands.Arch.Gauss
public import OAI.NumberTheory.Langlands.Arch.ArchWhittakerBasic
public import OAI.NumberTheory.Langlands.MGL.UnipQ
public import OAI.NumberTheory.Langlands.RS.IntegralFE

/-!
# Rankin–Selberg integral theorem (archimedean)

This file contains **statements** (`IntegralFE`, `OverlapFE`).

Balanced ranks (equal or adjacent); `W` transforms with the standard
Whittaker character and `W'` with the inverse.

The factor in `RS.HasFE` includes the sign: the value on -1 of
the second central character to the (first rank - 1). This results in
the manuscript (Paper 6) sign convention for the
epsilon factor.
-/

public section

namespace OAI.NumberTheory.Langlands.ArchRS

open Filter Arch MGL _root_.MeasureTheory
open scoped SchwartzMap

attribute [local instance low] archAlgebra

/-- Meromorphic continuation of Rankin–Selberg integrals with functional
equation, for K-finite data. Also existence of nonzero zeta integral. -/
class IntegralFE : Prop where
  hasFE {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
      [MeasurableSpace K] [BorelSpace K]
      (b : RS.Balanced) {m : ℕ}
      {π : HilbRep (MGL (b.rank m) K)} {σ : HilbRep (MGL m K)}
      {χ : Fin (b.rank m) → LocalChar K} {τ : Fin m → LocalChar K}
      (hχ : (principal χ).SmoothTo π) (hτ : (principal τ).SmoothTo σ)
      {W : MGL (b.rank m) K → ℂ} (hW : W ∈ KWhittaker (stdCharacter K) π)
      {W' : MGL m K → ℂ} (hW' : W' ∈ KWhittaker (stdCharacter K)⁻¹ σ)
      {φ : 𝓢(Fin m → K, ℂ)} (hφ : φ ∈ vecGauss m K) :
    RS.HasFE b (unipLocalQ m K) W W' φ ((stdCharacter K).fourierVec φ) (factor χ τ)
  far_right {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
      [MeasurableSpace K] [BorelSpace K]
      (b : RS.Balanced) {m : ℕ}
      {π : HilbRep (MGL (b.rank m) K)} {σ : HilbRep (MGL m K)}
      {χ : Fin (b.rank m) → LocalChar K} {τ : Fin m → LocalChar K}
      (hχ : (principal χ).SmoothTo π) (hτ : (principal τ).SmoothTo σ)
      {T : π.Smooth →L[ℂ] ℂ} (hT : T ∈ wh (stdCharacter K) π) (ht : T ≠ 0)
      {S : σ.Smooth →L[ℂ] ℂ} (hS : S ∈ wh (stdCharacter K)⁻¹ σ) (hs : S ≠ 0) :
    ∀ᶠ z in comap Complex.re atTop, ∃ (v : π.Smooth) (v' : σ.Smooth),
      π.KFinite (maxK (b.rank m) K) v ∧ σ.KFinite (maxK m K) v' ∧
      ∃ φ ∈ vecGauss m K, ∃ I : Mer, I z ≠ 0 ∧
        RS.IsFEPair b (unipLocalQ m K) (coeff T v) (coeff S v') φ
          ((stdCharacter K).fourierVec φ) (factor χ τ) I

theorem IntegralFE.exists_ne [self : IntegralFE]
    {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
    [MeasurableSpace K] [BorelSpace K]
    (b : RS.Balanced) {m : ℕ}
    {π : HilbRep (MGL (b.rank m) K)} {σ : HilbRep (MGL m K)}
    {χ : Fin (b.rank m) → LocalChar K} {τ : Fin m → LocalChar K}
    (hχ : (principal χ).SmoothTo π) (hτ : (principal τ).SmoothTo σ)
    {T : π.Smooth →L[ℂ] ℂ} (hT : T ∈ wh (stdCharacter K) π) (ht : T ≠ 0)
    {S : σ.Smooth →L[ℂ] ℂ} (hS : S ∈ wh (stdCharacter K)⁻¹ σ) (hs : S ≠ 0) :
    ∃ (v : π.Smooth) (v' : σ.Smooth),
      π.KFinite (maxK (b.rank m) K) v ∧ σ.KFinite (maxK m K) v' ∧
      ∃ φ ∈ vecGauss m K, ∃ I : Mer, I ≠ 0 ∧
        RS.IsFEPair b (unipLocalQ m K) (coeff T v) (coeff S v') φ
          ((stdCharacter K).fourierVec φ) (factor χ τ) I := by
  have : (comap Complex.re atTop).NeBot := by
    refine comap_neBot fun t ht => ?_
    obtain ⟨x, hx⟩ := nonempty_of_mem ht
    exact ⟨x, hx⟩
  obtain ⟨z, v, w, hv, hw, φ, hφ, I, hn, hI⟩ :=
    (IntegralFE.far_right b hχ hτ hT ht hS hs).exists
  refine ⟨v, w, hv, hw, φ, hφ, I, ?_, hI⟩
  rintro rfl
  exact hn rfl

/-- Functional equation for smooth data in case of an open strip of
overlapping convergence. -/
class OverlapFE : Prop where
  hasFE {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
      [MeasurableSpace K] [BorelSpace K]
      (b : RS.Balanced) {m : ℕ}
      {π : HilbRep (MGL (b.rank m) K)} {σ : HilbRep (MGL m K)}
      {χ : Fin (b.rank m) → LocalChar K} {τ : Fin m → LocalChar K}
      (hχ : (principal χ).SmoothTo π) (hτ : (principal τ).SmoothTo σ)
      {T : π.Smooth →L[ℂ] ℂ} (hT : T ∈ wh (stdCharacter K) π)
      {S : σ.Smooth →L[ℂ] ℂ} (hS : S ∈ wh (stdCharacter K)⁻¹ σ)
      (r : ℝ) (hr : r < 1 / 2)
      (hi : ∀ v v' (φ : 𝓢(Fin m → K, ℂ)) (s : ℂ), r < s.re →
        Integrable (RS.bFn b (coeff T v) (coeff S v') φ s) (unipLocalQ m K) ∧
        Integrable (RS.bFn b (RS.tilde (coeff T v)) (RS.tilde (coeff S v')) φ s)
          (unipLocalQ m K))
      (v : π.Smooth) (v' : σ.Smooth) (φ : 𝓢(Fin m → K, ℂ)) :
    RS.HasFE b (unipLocalQ m K) (coeff T v) (coeff S v') φ
      ((stdCharacter K).fourierVec φ) (factor χ τ)

end OAI.NumberTheory.Langlands.ArchRS
