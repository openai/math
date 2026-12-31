module

public import OAI.GroupTheory.Langlands.FourierTrig
import OAI.NumberTheory.Langlands.PeterWeyl
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import OAI.Analysis.Langlands.Integral
import OAI.MeasureTheory.Langlands.ContinuousMap

/-!
# Measure uniqueness by Fourier coefficients
-/

@[expose] public section
noncomputable section

open MeasureTheory Function Filter
open scoped ComplexConjugate
open scoped OAI.Analysis.Langlands.Frobenius

namespace OAI.NumberTheory.Langlands

open GroupTheory.Langlands MeasureTheory.Langlands

variable {G : Type*} [Group G] [TopologicalSpace G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

namespace UDual

open Analysis.Langlands

variable (X : UDual G) (μ : Measure G) [IsFiniteMeasure μ]

lemma integrable_ρ : Integrable X.ρ μ :=
  X.urep.continuous_ρ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma integral_poly (A) :
    ∫ g, X.poly A g ∂μ = X.dim * (A * ∫ g, X.ρ g ∂μ).trace := by
  simp_rw [poly_apply]
  rw [integral_const_mul, integral_matrix_trace (integrable_matrix_mul_left (X.integrable_ρ μ) A),
    integral_matrix_mul_left (X.integrable_ρ μ)]

end UDual

variable [IsTopologicalGroup G] [T2Space G] [SecondCountableTopology G]

lemma measure_ext_of_integral_ρ {μ ν : Measure G} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ X : UDual G, ∫ g, X.ρ g ∂μ = ∫ g, X.ρ g ∂ν) :
    μ = ν := by
  have all (f : C(G, ℂ)) : ∫ g, f g ∂μ = ∫ g, f g ∂ν := by
    let p := fun f : C(G, ℂ) => ∫ g, f g ∂μ = ∫ g, f g ∂ν
    refine closure_minimal (t := {f | p f}) ?_ (isClosed_eq (continuous_integral_continuousMap μ)
      (continuous_integral_continuousMap ν)) (dense_trig G f)
    exact fun f hf => trig_induction (p := p)
      (by intro X A; simp only [p, UDual.integral_poly, h]) (by simp [p])
      (by
        intro f g _ _ hf hg
        simp only [p, ContinuousMap.add_apply]
        rw [integral_add (integrable_continuousMap μ f) (integrable_continuousMap μ g),
          integral_add (integrable_continuousMap ν f) (integrable_continuousMap ν g), hf, hg])
      hf
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, ← integral_complex_ofReal]
  exact all ⟨_, Complex.continuous_ofReal.comp f.continuous⟩

end OAI.NumberTheory.Langlands
