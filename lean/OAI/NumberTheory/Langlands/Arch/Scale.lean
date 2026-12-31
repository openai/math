module

public import OAI.NumberTheory.Langlands.Arch.ArchWhittakerBasic
public import OAI.NumberTheory.Langlands.WhittakerScale

/-!
# Genericity under change of character
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Arch

open MGL

variable {K : Type} [NontriviallyNormedField K] {n : ℕ} [IsMatrixLie (MGL n K)]
    {π : HilbRep (MGL n K)} {ψ : AddCharacter K}

lemma comp_mem_wh_scale {T : π.Smooth →L[ℂ] ℂ} (hT : T ∈ wh ψ π) (x : Kˣ) :
    T.comp (π.sρ (scaleDiag n x)) ∈ wh (ψ.scale x) π := by
  intro u v
  have hv := (isWhittaker_coeff v hT).scale x u 1
  simp only [mul_one, coeff_mul] at hv
  exact hv

lemma wh_scale_ne_bot (h : wh ψ π ≠ ⊥) (x : Kˣ) :
    wh (ψ.scale x) π ≠ ⊥ := by
  intro e
  apply h
  refine eq_bot_iff.mpr fun T hT => ?_
  have := comp_mem_wh_scale hT x
  rw [e, Submodule.mem_bot] at this
  rw [Submodule.mem_bot]
  refine ContinuousLinearMap.ext fun v => ?_
  have h₁ := DFunLike.congr_fun this (π.sρ (scaleDiag n x)⁻¹ v)
  rw [ContinuousLinearMap.comp_apply, ← mul_apply_eq_comp, ← map_mul,
    mul_inv_cancel, map_one] at h₁
  exact h₁

lemma Generic.wh_ne_bot (h : Generic π)
    (hs : ∀ φ : AddCharacter K, φ ≠ 1 → Function.Surjective φ.scale)
    (hψ : ψ ≠ 1) : wh ψ π ≠ ⊥ := by
  obtain ⟨φ, hφ, h⟩ := h
  obtain ⟨x, rfl⟩ := hs φ hφ ψ
  have hx : x ≠ 0 := by rintro rfl; exact hψ φ.scale_zero
  exact wh_scale_ne_bot h (Units.mk0 x hx)

end OAI.NumberTheory.Langlands.Arch
