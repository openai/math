module

public import OAI.NumberTheory.Langlands.Arch.Rect.RectGeneration
import OAI.NumberTheory.Langlands.Arch.Rect.Gen
import OAI.NumberTheory.Langlands.Arch.PrincipalClosure
import OAI.NumberTheory.Langlands.Arch.Rect.RectBoundsClosure
import OAI.NumberTheory.Langlands.Arch.CrudeClosure
import OAI.RepresentationTheory.Langlands.RecurClosure
import OAI.Analysis.Langlands.GaussDensity
import OAI.Analysis.Langlands.QuadraticGaussians
import OAI.NumberTheory.Langlands.Arch.Quad
import OAI.Analysis.Langlands.GaussOrbit
import OAI.NumberTheory.Langlands.MGL.IwasawaWeightClosure

/-!
# Rectangular kernel K-finite generation (closure)
-/

namespace OAI.NumberTheory.Langlands.Arch.Rect

open Analysis.Langlands RepresentationTheory.Langlands

open scoped Matrix.Norms.Elementwise
attribute [local instance low] archAlgebra LocalFld.finiteDimensional

public theorem hasGeneration : HasGeneration := by
  have := bounds
  have := principalWh
  have := crudeWh
  have := hasArchRecur
  have := MGL.iwasawaWeightIntegrable
  constructor
  intro K _ _ _ _ _ m ψ hψ χ
  apply generates_proof _ hψ χ
  let L (k : MGL.maxK (m+1) K) : Mat m K →ₗ[ℝ] Mat m K :=
    (shift 1 k.val).toLinearMap
  have h k X : matQuad (L k X) = matQuad X := by
    change matQuad (((1 : MGL m K)⁻¹).val * X * k.val.val) = _
    rw [inv_one,Units.val_one,Matrix.one_mul]
    exact matQuad_mul k.property X
  constructor
  · exact dense_gaussSubmodule isPosQuad_matQuad
  · rintro Φ ⟨p,hp,e⟩ k
    refine ⟨_,hp.comp (L k),fun X => ?_⟩
    rw [pull_apply]
    change Φ (L k X) = _
    rw [e,h]
  · intro Φ hΦ
    change Φ ∈ gaussSubmodule matQuad at hΦ
    exact gauss_fg_span_range hΦ L h (fun _ _ => pull_apply ..)

end OAI.NumberTheory.Langlands.Arch.Rect
