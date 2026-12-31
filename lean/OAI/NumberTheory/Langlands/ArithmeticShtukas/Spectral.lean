module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cusp
public import OAI.NumberTheory.Langlands.SpectralConvention.Dictionary
import OAI.NumberTheory.Langlands.RegularClosure
import OAI.NumberTheory.Langlands.ReductionClosure
import OAI.NumberTheory.Langlands.MGL.QuotBasic
import OAI.NumberTheory.Langlands.GNS
import OAI.NumberTheory.Langlands.HilbRep.SmoothPW
import OAI.NumberTheory.Langlands.HilbRep.PeterWeyl

/-!
# Spectral input to the charge statement

Closure module. Side results to clarify applicability in Papers 5, 6.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open MGL HilbRep _root_.MeasureTheory Set _root_.Filter
open scoped InnerProductSpace ComplexConjugate

variable {n : ℕ} {F : Type} [Field F] [NumberField F]

private theorem exists_k_vector [HaveAutoApprox] (π : HilbRep (MGL n (Adele F)))
    [Nontrivial π] (K : Subgroup (MGL.ArchGL n F)) [CompactSpace K] (r : ℝ) (hr : 0 ≤ r) :
    ∃ v : π.ASmooth, π.arch.KFinite K (π.aVal v) ∧ ‖π.aVal v‖ ^ 2 = r := by
  have : ∃ w, π.aVal w ≠ 0 := by
    by_contra! hf
    obtain ⟨x, hx⟩ := exists_ne (0 : π)
    exact hx (π.denseRange_aVal.induction_on x (isClosed_eq continuous_id continuous_const) hf)
  obtain ⟨w, hw⟩ := this
  obtain ⟨τ, hτ⟩ := (π.arch.res K).exists_proj_ne_zero hw
  let z : π.ASmooth := ⟨π.arch.sProj K τ w.val, by
    apply π.mem_aSub.mpr
    filter_upwards [π.mem_aSub.mp w.property] with k hk
    rw [π.arch.val_sProj, ((π.finite_intertwines k).res K).proj, hk]⟩
  have hz : π.aVal z ≠ 0 := by
    simpa only [aVal_apply, z, val_sProj] using hτ
  refine ⟨(↑(√r / ‖π.aVal z‖) : ℂ) • z, ?_, ?_⟩
  · rw [map_smul]
    exact (π.arch.kFinite_sProj _ _ _).smul _
  · rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hz), Real.sq_sqrt hr]

variable [NeZero n] (π : UCusp F n)

local notation "μ" => spaceMeasure n F

/-- The hypotheses on spectral smooth vectors of norm one for quotient *probability*
can be met in every centered π (even with K-finiteness), in every rank. -/
theorem exists_spectral_input (hc : π.Centered)
    (K : Subgroup (ArchGL n F)) [CompactSpace K] :
    SpectralConvention.Occurs π.rep ∧
    ∃ v : π.rep.ASmooth, π.rep.arch.KFinite K (π.rep.aVal v) ∧
      ‖π.rep.aVal v‖ ^ 2 = (μ).real univ := by
  refine ⟨((spectralConvention n F).centered_iff _).mp ⟨π, hc, rfl⟩, ?_⟩
  have := haveAutoApprox
  exact exists_k_vector _ _ _ measureReal_nonneg

attribute [local instance] hasFiniteVolume

private theorem norm_mark {u : Lp ℂ 2 μ} {f : AutoSpace n F → ℂ}
    (he : u =ᵐ[μ] f) (hv : ‖u‖ ^ 2 = (μ).real univ) :
    ∫ x, conj (f x) * f x ∂((μ univ)⁻¹ • μ) = 1 := by
  have hm : (μ).real univ ≠ 0 :=
    (ENNReal.toReal_pos (isOpen_univ.measure_pos μ univ_nonempty).ne' (measure_ne_top _ _)).ne'
  have h : ∫ x, conj (f x) * f x ∂μ = ⟪u,u⟫_ℂ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [he] with x hx
    rw [hx, RCLike.inner_apply, mul_comm]
  rw [integral_smul_measure, h, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, hv,
    ENNReal.toReal_inv, Complex.real_smul, Complex.ofReal_inv]
  exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hm)

/-- Every smooth vector of the required norm, in *any* spectral embedding,
has a representative satisfying `IsVector`. The hypothesis on the norm
means precisely norm one if using probability. -/
theorem spectral_input {T : π.rep →ₗᵢ[ℂ] Lp ℂ 2 μ}
    (hT : SpectralConvention.Embedding π.rep T) (v : π.rep.ASmooth)
    (hv : ‖π.rep.aVal v‖ ^ 2 = (μ).real univ) :
    ∃ f, T (π.rep.aVal v) =ᵐ[μ] f ∧ IsVector π f := by
  obtain ⟨f, hc, he, hcus, hg⟩ := (spectralConvention n F).smooth _ _ hT v
  exact ⟨f, he, hc, hcus, norm_mark he (by rwa [T.norm_map]), v, hg⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas
