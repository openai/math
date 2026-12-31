module

public import OAI.NumberTheory.Langlands.ArchGL.BlockAPI
import OAI.NumberTheory.Langlands.ArchGL.Block
import OAI.NumberTheory.Langlands.ArchGL.Split
import OAI.NumberTheory.Langlands.HilbRepCentral
import OAI.NumberTheory.Langlands.SchurL2
import OAI.NumberTheory.Langlands.ModularCharacter

/-!
# Orthogonality on determinant shells
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArchGL

open _root_.MeasureTheory
open scoped InnerProductSpace ComplexConjugate NNReal

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
  {n : ℕ} [NeZero n]
  {π : HilbRep (MGL n K)} (hu : π.Unitary) (hi : π.Irred)
include hu hi

private lemma irred_shell : (π.res (detShell n K)).Irred := by
  obtain ⟨χ, hχ⟩ := π.exists_central hu hi (split n K).toMonoidHom
    (split n K).continuous split_commute
  change ∀ z x, π.ρ (split n K z) x = _ at hχ
  refine ⟨hi.1, fun S hc hs => hi.2 S hc ?_⟩
  intro g x hx
  obtain ⟨⟨z,g⟩, rfl⟩ := (splitEquiv n K).surjective g
  rw [splitEquiv_apply, π.ρ_mul, hχ]
  exact S.smul_mem _ (hs g hx)

omit [NeZero n] in
private lemma coeff_split (a x : π) (z) (g) :
    ‖⟪a, π.ρ (split n K z * g) x⟫_ℂ‖ = ‖⟪a, π.ρ g x⟫_ℂ‖ := by
  obtain ⟨χ, hχ⟩ := π.exists_central hu hi (split n K).toMonoidHom
    (split n K).continuous split_commute
  change ∀ z x, π.ρ (split n K z) x = _ at hχ
  have := hi.nontrivial
  obtain ⟨e,he⟩ := exists_ne (0 : π)
  have h := hu (split n K z) e
  rw [hχ, norm_smul] at h
  have hz : ‖(χ z : ℂ)‖ = 1 :=
    mul_right_cancel₀ (norm_ne_zero_iff.mpr he) (h.trans (one_mul _).symm)
  rw [π.ρ_mul, hχ, inner_smul_right, norm_mul, hz, one_mul]

variable [MeasurableSpace K] [BorelSpace K]
  {μ : Measure (detShell n K)} [μ.IsHaarMeasure]

theorem shell_orthogonality {e : π} (he : ‖e‖ = 1)
    (h : MemLp (fun g => ⟪e, π.ρ g.val e⟫_ℂ) 2 μ) :
    ∃ d : ℝ, 0 < d ∧ ∀ a b x y : π,
      (∫ g, conj ⟪a, π.ρ g.val x⟫_ℂ * ⟪b, π.ρ g.val y⟫_ℂ ∂μ) =
        d * ⟪b, a⟫_ℂ * ⟪x, y⟫_ℂ := by
  have := detShell.unimodular n K
  have : μ.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  have := Unimodular.right μ
  have := Unimodular.inv μ
  obtain ⟨d, hd, -, heq⟩ := HilbRep.schur_orthogonality (μ := μ)
    (hu.res _) (irred_shell hu hi) he h
  exact ⟨d, hd, heq⟩

private theorem shell_isometry {e : π} (he : ‖e‖ = 1)
    (h : MemLp (fun g => ⟪e, π.ρ g.val e⟫_ℂ) 2 μ) :
    ∃ ℓ : π →L[ℂ] ℂ, ∀ a : ℝ, 0 < a → ∀ v,
      (∫ g in MGL.detNorm ⁻¹' Set.Ico a (2*a),
        ‖ℓ (π.ρ g v)‖ ^ 2 ∂(MGL.localHaar n K)) = ‖v‖ ^ 2 := by
  obtain ⟨d, hd, heq⟩ := shell_orthogonality hu hi he h
  obtain ⟨c, hc, hcq⟩ := shell_integral (MGL.localHaar n K) μ
  let u : π := (Real.sqrt (c*d) : ℂ)⁻¹ • e
  refine ⟨innerSL ℂ u, fun a ha v => ?_⟩
  rw [hcq _ (fun r g => congrArg (· ^ 2) (coeff_split hu hi u v r g)) a ha]
  have hsq : (∫ g, ‖⟪u, π.ρ g.val v⟫_ℂ‖ ^ 2 ∂μ) = d * ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal]
    simpa only [Complex.conj_mul', inner_self_eq_norm_sq_to_K,
      Complex.ofReal_pow, Complex.ofReal_mul] using! heq u u v v
  have hcd : 0 < c * d := mul_pos hc hd
  have hu2 : ‖u‖ ^ 2 = (c*d)⁻¹ := by
    rw [norm_smul, he, mul_one, norm_inv, inv_pow, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, Real.sq_sqrt hcd.le]
  change c * (∫ g, ‖⟪u, π.ρ g.val v⟫_ℂ‖ ^ 2 ∂μ) = _
  rw [hsq, hu2, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hcd.ne', one_mul]

omit hu hi in
theorem haveBlockL2 : BlockL2 where
  shell {K} _ _ _ _ _ b hd hu := by
    have : NeZero b.dim := ⟨by cases b <;> simp [ArchBlock.dim]⟩
    obtain ⟨e, he, h⟩ := block_square b hd Measure.haar
    exact shell_isometry (block_unitary b hd hu) (block_irred b hd) he h

end OAI.NumberTheory.Langlands.ArchGL
