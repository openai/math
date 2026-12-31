module

public import OAI.NumberTheory.Langlands.ArchRS.ArchRSFE
import OAI.NumberTheory.Langlands.ArchRS.Raise.Lie
import OAI.Analysis.Langlands.GaussTensor
import OAI.NumberTheory.Langlands.HilbRep.KFinite.KFiniteAction

/-!
# No common zeros for archimedean equal-rank integrals

We already have nonvanishing somewhere in the test space for each point far enough
to the right. Here we shift by twos, to any point — in other words, we prove a
shifted integral must vanish at z if all the integrals vanish there. The point is
that shifting multiplies the integrand by the determinant volume squared, which
we can do using Lie derivatives and last-row coordinates (`Raise.Lie`), and
Gaussian-polynomial tests absorb any polynomial in these coordinates.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArchRS

open Arch MGL _root_.MeasureTheory Filter
open scoped SchwartzMap

attribute [local instance low] archAlgebra

namespace Raise

open Analysis.Langlands

local notation "𝓡" => comap Complex.re atTop

section
variable {G : Type} [MeasurableSpace G]

/-- Families of integrands with a meromorphically continued integral vanishing at z. -/
private def zeros (μ : Measure G) (z : ℂ) : Submodule ℂ (ℂ → G → ℂ) where
  carrier := {F | ∃ I : Mer, I ∈ Mer.Reg z ∧ I z = 0 ∧
    ∀ᶠ s in 𝓡, Integrable (F s) μ ∧ I ∈ Mer.Reg s ∧ I s = ∫ g, F s g ∂μ}
  zero_mem' := ⟨0, (Mer.Reg z).zero_mem, rfl, .of_forall fun s ↦
    ⟨integrable_zero .., (Mer.Reg s).zero_mem, by simp⟩⟩
  add_mem' := by
    rintro F H ⟨I, hi, h, hI⟩ ⟨J, hj, k, hJ⟩
    refine ⟨I + J, (Mer.Reg z).add_mem hi hj, ?_, ?_⟩
    · rw [Mer.add_apply_reg hi hj, h, k, zero_add]
    · filter_upwards [hI, hJ] with s ⟨hf, hi', e⟩ ⟨hg, hj', e'⟩
      refine ⟨hf.add hg, (Mer.Reg s).add_mem hi' hj', ?_⟩
      rw [Mer.add_apply_reg hi' hj', e, e']
      exact (integral_add hf hg).symm
  smul_mem' := by
    rintro a F ⟨I, hi, h, hI⟩
    refine ⟨a • I, (Mer.Reg z).smul_mem hi a, by simp [h], ?_⟩
    filter_upwards [hI] with s ⟨hf, hi', e⟩
    refine ⟨hf.smul a, (Mer.Reg s).smul_mem hi' a, ?_⟩
    rw [Mer.smul_apply, e]
    exact (integral_smul a _).symm

private lemma shift_zero {μ : Measure G} {z : ℂ}
    (F : ℂ → G → ℂ) (I : Mer)
    (hi : ∀ᶠ s in 𝓡, I s = ∫ g, F s g ∂μ)
    (b : ℂ) (h : (fun s ↦ F (s + b)) ∈ zeros μ z) :
    I (z + b) = 0 := by
  obtain ⟨J, _, h, hj⟩ := h
  have hb : Tendsto (· + b) 𝓡 𝓡 :=
    tendsto_comap_iff.mpr (tendsto_atTop_add_const_right _ b.re tendsto_comap)
  have he : Mer.translate b I = J := by
    apply Mer.ext_right
    filter_upwards [hb.eventually hi, hj] with s e e'
    exact e.trans e'.2.2.symm
  rw [← Mer.translate_apply, he, h]

end

section
variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
  [MeasurableSpace K] [BorelSpace K]

variable {m : ℕ} (W' : MGL m K → ℂ)

/-- Functions whose integral against W' vanishes at z regardless of the
Gaussian-polynomial chosen. -/
private def annihilator (z : ℂ) : Submodule ℂ (MGL m K → ℂ) where
  carrier := {f | ∀ φ ∈ vecGauss m K,
    RS.ieqFn f W' φ ∈ zeros (unipLocalQ m K) z}
  zero_mem' φ _ := by
    have : RS.ieqFn 0 W' φ = 0 := by ext; simp [RS.ieqFn]
    rw [this]
    exact (zeros _ _).zero_mem
  add_mem' {f g} hf hg φ hφ := by
    have : RS.ieqFn (f + g) W' φ = RS.ieqFn f W' φ + RS.ieqFn g W' φ := by
      ext; simp [RS.ieqFn, add_mul]
    rw [this]
    exact (zeros _ _).add_mem (hf φ hφ) (hg φ hφ)
  smul_mem' a {f} hf φ hφ := by
    have : RS.ieqFn (a • f) W' φ = a • RS.ieqFn f W' φ := by
      ext; simp [RS.ieqFn, mul_assoc]
    rw [this]
    exact (zeros _ _).smul_mem a (hf φ hφ)

private lemma stable (z : ℂ) (σ : K →ₐ[ℝ] ℂ) (k : Fin m) (f : MGL m K → ℂ)
    (hf : f ∈ annihilator W' z) :
    (fun g ↦ σ (lastRow g k) * f g) ∈ annihilator W' z := by
  intro φ hφ
  let p : (Fin m → K) →ₗ[ℝ] ℂ := σ.toLinearMap.comp (LinearMap.proj k)
  have hp : IsRealPoly p := .linear p
  have : FiniteDimensional ℝ K := .of_locallyCompactSpace ℝ
  let ψ := SchwartzMap.smulLeftCLM ℂ p φ
  have e : RS.ieqFn (fun g ↦ σ (lastRow g k) * f g) W' φ = RS.ieqFn f W' ψ := by
    funext s g
    simp only [RS.ieqFn, ψ, SchwartzMap.smulLeftCLM_apply_apply hp.hasTemperateGrowth,
      show p (lastRow g) = σ (lastRow g k) from rfl, smul_eq_mul]
    ring
  rw [e]
  exact hf ψ (hp.smulLeftCLM_mem hφ)

end

private lemma tendsto_step (z : ℂ) :
    Tendsto (fun N : ℕ ↦ z + ↑(2 * N)) atTop 𝓡 := by
  simp only [tendsto_comap_iff, Function.comp_def, Complex.add_re, Complex.natCast_re]
  simp only [Nat.cast_mul, Nat.cast_ofNat]
  exact tendsto_atTop_add_const_left _ _
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))

end Raise

open Raise

/-- Equal-rank integrals have no common zeros: at any point some test gives
meromorphic order at most zero (so there could be a pole). -/
public theorem IntegralFE.at_point [IntegralFE]
    {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
    [MeasurableSpace K] [BorelSpace K]
    (hstd : IsStdCharacter (stdCharacter K))
    {m : ℕ} {π σ : HilbRep (MGL m K)}
    {χ τ : Fin m → LocalChar K}
    (hχ : (principal χ).SmoothTo π) (hτ : (principal τ).SmoothTo σ)
    {T : π.Smooth →L[ℂ] ℂ} (hT : T ∈ wh (stdCharacter K) π) (ht : T ≠ 0)
    {S : σ.Smooth →L[ℂ] ℂ} (hS : S ∈ wh (stdCharacter K)⁻¹ σ) (hs : S ≠ 0)
    (z : ℂ) :
    ∃ (v : π.Smooth) (v' : σ.Smooth),
      π.KFinite (maxK m K) v ∧ σ.KFinite (maxK m K) v' ∧
      ∃ φ ∈ vecGauss m K, ∃ I : Mer, meromorphicOrderAt I z ≤ 0 ∧
        RS.IsFEPair .equal (unipLocalQ m K) (coeff T v) (coeff S v') φ
          ((stdCharacter K).fourierVec φ) (factor χ τ) I := by
  -- Integral nonzero at z + 2N for some data (v, v', φ).
  obtain ⟨N, v, v', hv, hv', φ, hφ, I, hi, hI⟩ := ((tendsto_step z).eventually
    (IntegralFE.far_right .equal hχ hτ hT ht hS hs)).exists
  by_contra h
  -- Keep v' fixed. Show all such integrals vanish at z with any K-finite first vector.
  let u := annihilator (coeff S v') z
  let P : Submodule ℂ π.Smooth :=
    (π.res (maxK m K)).finitePart.comap π.sVal.toLinearMap
  have hp : ∀ X, ∀ w ∈ P, π.dρ X w ∈ P :=
    fun X w hw ↦ (show π.KFinite (maxK m K) w from hw).dρ X
  have hall : ∀ w ∈ P, coeff T w ∈ u := by
    intro w hw ψ hψ
    obtain ⟨J, hJ⟩ := IntegralFE.hasFE .equal hχ hτ
      (coeff_mem_K hT w hw) (coeff_mem_K hS v' hv') hψ
    have hj : 0 < meromorphicOrderAt J z :=
      lt_of_not_ge fun hn ↦ h ⟨w, v', hw, hv', ψ, hψ, J, hn, hJ⟩
    refine ⟨J, Mer.mem_Reg_iff.mpr hj.le, not_not.mp ?_, hJ.1⟩
    exact mt (J.nf z).meromorphicOrderAt_eq_zero_iff.mpr hj.ne'
  -- Thus also for shifts of such integrals.
  have hu := Raise.nu_nat hstd hT P hp u (stable _ _) hall N v hv
  refine hi (shift_zero (μ := unipLocalQ m K) (RS.ieqFn (coeff T v) (coeff S v') φ) I
    (hI.1.mono fun _ h ↦ h.2.2) _ ?_)
  suffices (fun s ↦ RS.ieqFn (coeff T v) (coeff S v') φ (s + ↑(2 * N))) =
      RS.ieqFn (fun g ↦ nu (↑(2 * N)) g * coeff T v g) (coeff S v') φ from
    this.symm ▸ hu φ hφ
  funext s g
  simp only [RS.ieqFn, nu_add]
  ring

end OAI.NumberTheory.Langlands.ArchRS
