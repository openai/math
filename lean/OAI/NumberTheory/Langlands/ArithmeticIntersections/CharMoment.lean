module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpectraDefs
public import OAI.MeasureTheory.Langlands.MeasureCentralization
public import OAI.NumberTheory.Langlands.UDual.Schur

/-!
# Normalized character moments
-/

@[expose] public section
noncomputable section

open MeasureTheory Function Filter
open scoped ComplexConjugate

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open MeasureTheory.Langlands

open Multiplicative TimeGroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) (ρ : UDual G)

omit [IsTopologicalGroup G] [BorelSpace G] in
lemma norm_charMoment_le [IsProbabilityMeasure μ] : ‖charMoment μ ρ‖ ≤ 1 := by
  rw [charMoment, norm_div, Complex.norm_natCast,
    div_le_one (by exact_mod_cast ρ.dim_pos : 0 < (ρ.dim : ℝ))]
  simpa using norm_integral_le_of_norm_le_const (μ := μ) (f := fun g => ρ.char g)
    (.of_forall ρ.urep.norm_char_le)

lemma norm_traceCoeff_le (h : Nat.Primes → Measure G) [∀ p, IsProbabilityMeasure (h p)] (q) :
    ‖traceCoeff h ρ q‖ ≤ 1 := by
  have := (Measure.isProbabilityMeasure_map_iff
      (μ := h q.1)
    (show Continuous (fun g : G => g ^ q.2.val) by fun_prop).measurable.aemeasurable).mpr inferInstance
  rw [traceCoeff_eq_charMoment]
  exact norm_charMoment_le _ _

lemma traceCoeff_eq (h : Nat.Primes → Measure G) (q) :
    traceCoeff h ρ q = (∫ g, ρ.char (g ^ q.2.val) ∂h q.1) / ρ.dim := by
  rw [traceCoeff_eq_charMoment, charMoment, integral_map
    (show Continuous (fun g : G => g ^ q.2.val) by fun_prop).measurable.aemeasurable
    ρ.urep.continuous_char.aestronglyMeasurable]

lemma charMoment_map_inv :
    charMoment (μ.map (·⁻¹)) ρ = conj (charMoment μ ρ) := by
  rw [charMoment, integral_map measurable_inv.aemeasurable
    ρ.urep.continuous_char.aestronglyMeasurable, charMoment, map_div₀, map_natCast, ← integral_conj]
  simp_rw [URep.char_inv]

variable [CompactSpace G] [SecondCountableTopology G]

lemma charMoment_centralize [IsFiniteMeasure μ] :
    charMoment (centralize μ) ρ = charMoment μ ρ := by
  rw [charMoment, charMoment,
    integral_centralize (ρ.urep.continuous_char.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))]
  simp [URep.char_conj]

lemma traceCoeff_centralize (h : Nat.Primes → Measure G) [∀ p, IsFiniteMeasure (h p)] :
    traceCoeff (fun p => centralize (h p)) ρ = traceCoeff h ρ := by
  funext q
  rw [traceCoeff_eq_charMoment, map_centralize _ (by fun_prop) (fun _ _ => conj_pow),
    charMoment_centralize, traceCoeff_eq_charMoment]

end OAI.NumberTheory.Langlands.ArithmeticIntersections
