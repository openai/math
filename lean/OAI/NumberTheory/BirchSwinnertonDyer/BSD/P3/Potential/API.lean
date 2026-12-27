module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.AtomicLog
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.All


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open MeasureTheory InnerProductSpace Filter Real Asymptotics Laplacian Function Metric Set
open scoped Topology ContDiff

noncomputable section

namespace BSD.P3.Potential

/-! ## Harmonic estimates -/

theorem integral_harmonic_closedBall :
    ∀ {f : ℂ → ℝ} {z : ℂ} {r : ℝ}, 0 < r → HarmonicOnNhd f (closedBall z r) →
      (∫ w in closedBall z r, f w) = π * r^2 * f z := by
  exact @integral_harmonic_closedBall_proof

theorem abs_harmonic_le :
    ∀ {f : ℂ → ℝ} {z : ℂ} {r : ℝ}, 0 < r → HarmonicOnNhd f (closedBall z r) →
      |f z| ≤ (∫ w in closedBall z r, |f w|) / (π * r^2) := by
  exact @abs_harmonic_le_proof

theorem exists_fderiv_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ {f : ℂ → ℝ} {z : ℂ} {r : ℝ}, 0 < r → HarmonicOnNhd f (closedBall z r) →
        ‖fderiv ℝ f z‖ ≤ C / r^3 * ∫ w in closedBall z r, |f w| := by
  exact @exists_fderiv_bound_proof

/-! ## Uniqueness and disk tests -/

theorem HasCurvature.eval_eq :
    ∀ {f : ℂ → ℝ} {μ ν : Mass} {s : Set ℂ}, HasCurvature f μ s → HasCurvature f ν s →
      ∀ ⦃K⦄, IsCompact K → K ⊆ s → μ.eval K = ν.eval K := by
  exact @HasCurvature.eval_eq_proof

theorem HasCurvature.congr_eval :
    ∀ {f : ℂ → ℝ} {μ ν : Mass} {s : Set ℂ}, HasCurvature f μ s → ν.FiniteOn s →
      (∀ z r, 0 < r → closedBall z r ⊆ s → μ.eval (closedBall z r) = ν.eval (closedBall z r)) →
      HasCurvature f ν s := by
  exact @HasCurvature.congr_eval_proof

theorem HasCurvature.hasHarmonicRep :
    ∀ {f : ℂ → ℝ} {μ : Mass} {s : Set ℂ}, HasCurvature f μ s →
      (∀ z r, 0 < r → closedBall z r ⊆ s → μ.eval (closedBall z r) = 0) →
      HasHarmonicRep f s := by
  exact @HasCurvature.hasHarmonicRep_proof

theorem HasHarmonicRep.hasCurvature :
    ∀ {f : ℂ → ℝ} {s : Set ℂ}, HasHarmonicRep f s → IsOpen s → HasCurvature f 0 s := by
  exact @HasHarmonicRep.hasCurvature_proof

/-! ## Logarithmic potentials and discrete curvature -/

theorem hasCurvature_log_norm_sub :
    ∀ z : ℂ,
      HasCurvature (fun w => log ‖w - z‖) (.ofMeasure (Measure.dirac z)) := by
  exact @hasCurvature_log_norm_sub_proof

theorem hasCurvature_integral_log :
    ∀ (μ : Measure ℂ) [IsFiniteMeasure μ] {K : Set ℂ}, IsCompact K → μ Kᶜ = 0 →
      HasCurvature (fun z => ∫ a, log ‖z - a‖ ∂μ) (.ofMeasure μ) ∧
      (∀ᵐ z ∂volume, Integrable (fun a => log ‖z - a‖) μ) := by
  exact @hasCurvature_integral_log_proof

theorem HasCurvature.atomicAt :
    ∀ {f : ℂ → ℝ} {μ : Mass} {s : Set ℂ} {z : ℂ}, HasCurvature f μ s →
      z ∈ s → HasHarmonicRep f (s \ {z}) → AtomicAt f z := by
  exact @HasCurvature.atomicAt_proof

theorem HasCurvature.residue_eq :
    ∀ {f : ℂ → ℝ} {μ : Mass} {s : Set ℂ} {z : ℂ}, HasCurvature f μ s →
      z ∈ s → AtomicAt f z → residue f z = μ.eval {z} := by
  exact @HasCurvature.residue_eq_proof

/-- Disk tests off a locally finite set imply discrete curvature. -/
theorem HasCurvature.atomicOn :
    ∀ {f : ℂ → ℝ} {μ : Mass} {s : Set ℂ}, HasCurvature f μ s →
      ∀ E : Set ℂ, (∀ z ∈ s, ∀ᶠ w in 𝓝[≠] z, w ∉ E) →
      (∀ z r, 0 < r → closedBall z r ⊆ s \ E → μ.eval (closedBall z r) = 0) →
      AtomicOn f s ∧ (∀ z ∈ s \ E, residue f z = 0) := by
  exact @HasCurvature.atomicOn_proof

theorem AtomicOn.locallyIntegrableOn :
    ∀ {f : ℂ → ℝ} {s : Set ℂ}, AtomicOn f s → LocallyIntegrableOn f s := by
  exact @AtomicOn.locallyIntegrableOn_proof

theorem Atomic.locallyIntegrable :
    ∀ {f : ℂ → ℝ}, Atomic f → LocallyIntegrable f := by
  exact @Atomic.locallyIntegrable_proof

/-! ## Pullback -/

/-- Pullback by an injective holomorphic map. -/
theorem HasCurvature.pullback :
    ∀ {f : ℂ → ℝ} {μ : Mass} {s t : Set ℂ} {g : ℂ → ℂ}, HasCurvature f μ t →
      IsOpen s → AnalyticOnNhd ℂ g s → (∀ z ∈ s, deriv g z ≠ 0) → InjOn g s → MapsTo g s t →
      ∃ ν : Mass, HasCurvature (f ∘ g) ν s ∧
        (∀ K, IsCompact K → K ⊆ s → ν.pos K = μ.pos (g '' K)) ∧
        (∀ K, IsCompact K → K ⊆ s → ν.neg K = μ.neg (g '' K)) := by
  exact @HasCurvature.pullback_proof

theorem AEOn.comp :
    ∀ {f h : ℂ → ℝ} {s t : Set ℂ} {g : ℂ → ℂ}, AEOn f h t →
      IsOpen s → IsOpen t → AnalyticOnNhd ℂ g s → (∀ z ∈ s, deriv g z ≠ 0) → InjOn g s →
      MapsTo g s t → AEOn (f ∘ g) (h ∘ g) s := by
  exact @AEOn.comp_proof

/-! ## Positive curvature bounds -/

theorem bound_mass_closedBall :
    ∃ C : ℝ, 0 < C ∧
      ∀ {f : ℂ → ℝ} {μ : Measure ℂ} {s : Set ℂ}, HasCurvature f (.ofMeasure μ) s →
        ∀ (z : ℂ) (r : ℝ), 0 < r → closedBall z (2*r) ⊆ s →
          μ.real (closedBall z r) ≤ C / r^2 * ∫ w in closedBall z (2*r), |f w| := by
  exact @bound_mass_closedBall_proof

/-! ## Rigidity -/

theorem Normalized.zero : Normalized 0 := by
  exact @Normalized.zero_proof

theorem Normalized.congr :
    ∀ {f g : ℂ → ℝ}, Normalized f → f =ᵐ[volume] g → Normalized g := by
  exact @Normalized.congr_proof

theorem Normalized.add :
    ∀ {f g : ℂ → ℝ}, Normalized f → Normalized g → Normalized (f + g) := by
  exact @Normalized.add_proof

theorem Normalized.smul :
    ∀ {f : ℂ → ℝ}, Normalized f → ∀ r : ℝ, Normalized (r • f) := by
  exact @Normalized.smul_proof

theorem Normalized.neg :
    ∀ {f : ℂ → ℝ}, Normalized f → Normalized (-f) := by
  exact @Normalized.neg_proof

theorem Normalized.sub :
    ∀ {f g : ℂ → ℝ}, Normalized f → Normalized g → Normalized (f - g) := by
  exact @Normalized.sub_proof

theorem Normalized.sum :
    ∀ {ι : Type*} {I : Finset ι} {F : ι → ℂ → ℝ}, (∀ i ∈ I, Normalized (F i)) → Normalized (∑ i ∈ I, F i) := by
  exact @Normalized.sum_proof

theorem Normalized.rigid :
    ∀ {f : ℂ → ℝ} {μ : Mass}, Normalized f → HasCurvature f μ →
      (∀ z r, 0 < r → μ.eval (closedBall z r) = 0) → f =ᵐ[volume] 0 := by
  exact @Normalized.rigid_proof

theorem Normalized.unique :
    ∀ {f g : ℂ → ℝ} {μ ν : Mass}, Normalized f → Normalized g →
      HasCurvature f μ → HasCurvature g ν →
      (∀ z r, 0 < r → μ.eval (closedBall z r) = ν.eval (closedBall z r)) → f =ᵐ[volume] g := by
  exact @Normalized.unique_proof

end BSD.P3.Potential

end
end OAI.NumberTheory.BirchSwinnertonDyer
