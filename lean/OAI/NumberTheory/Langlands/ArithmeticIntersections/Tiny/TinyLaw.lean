module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tiny.TinyLoeb
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Audience

/-!
# Canonical Loeb laws on the restricted sigma-fields
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tiny


open _root_.MeasureTheory Filter
open scoped Topology

variable {I : Type} (U : UFrame I) [U.CI] {X : I → Type}
variable (σ : ∀ i, MeasurableSpace (X i))

theorem extends_tiny {μ : ∀ i, Mean (X i)} {m : Mean (U.Germ X)}
    (h : m.Extends (U.loeb μ)) : @Mean.Extends _ (mist U σ) m (tinyLaw U σ μ) :=
  fun f hf ae =>
    (h f hf (aemeasurable_of_aemeasurable_trim _ ae)).trans
      (integral_trim_ae _ ae.aestronglyMeasurable)

omit [U.CI] in
lemma mist_mono {σ τ : ∀ i, MeasurableSpace (X i)} (h : ∀ i, σ i ≤ τ i) :
    mist U σ ≤ mist U τ := MeasurableSpace.generateFrom_le (by
  rintro _ ⟨s,hs,rfl⟩
  exact mist_internal U τ (.of_forall fun i => h i _ (hs i)))

variable [∀ i, MeasurableSpace (X i)] {μ : ∀ i, Mean (X i)} {ν : ∀ i, Measure (X i)}

theorem tiny_set [∀ i, IsProbabilityMeasure (ν i)]
    (h : ∀ i, (μ i).Extends (ν i)) (s : ∀ i, Set (X i))
    (hs : ∀ i, MeasurableSet[σ i] (s i))
    (hs' : ∀ i, NullMeasurableSet (s i) (ν i)) :
    Tendsto (fun i => (ν i).real (s i)) U.f
      (𝓝 ((tinyLaw U σ μ).real (U.internalSet s))) := by
  rw [tinyLaw,measureReal_def, trim_measurableSet_eq _ (mist_internal U σ (.of_forall hs))]
  exact Meters.loeb_extends h s hs'

theorem tiny_integral (h : ∀ i, (μ i).Extends (ν i))
    {f : ∀ i, X i → ℝ} {g} (hf : U.ObsLim f g)
    (hm : ∀ᶠ i in U.f, Measurable[σ i] (f i))
    (ha : ∀ᶠ i in U.f, AEMeasurable (f i) (ν i)) :
    Integrable g (tinyLaw U σ μ) ∧
      Tendsto (fun i => ∫ x, f i x ∂(ν i)) U.f
        (𝓝 (∫ x, g x ∂tinyLaw U σ μ)) := by
  have : ∀ i, Nonempty (X i) := fun i => (μ i).nonempty
  have mg := mist_obs U σ hf hm
  obtain ⟨b,ev,all⟩ := hf.bounded
  constructor
  · refine (integrable_const b).mono' mg.aestronglyMeasurable (.of_forall ?_)
    simpa [Real.norm_eq_abs]
  · rw [tinyLaw, ← integral_trim _ mg.stronglyMeasurable]
    exact (hf.integral μ).congr' ((ev.and ha).mono fun i hi => h i _ (.of_abs_le hi.1) hi.2)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tiny
