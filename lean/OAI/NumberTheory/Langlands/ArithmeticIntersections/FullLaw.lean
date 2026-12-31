module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Spectrum
import OAI.NumberTheory.Langlands.Beta
import OAI.NumberTheory.Langlands.ArithmeticIntersections.CentralMeasure

/-!
# Full law on positive times
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open MeasureTheory.Langlands

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]

/-- Residual probability kernel filled in at the non-omitted primes. -/
structure HasFullLaw (S : Set Nat.Primes) (h : Nat.Primes → Measure G)
    (ω : Kernel ℝ G) : Prop extends HasResidualLaw S h ω where
  atPrime (m : Nat.Primes × ℕ+) (hm : m.1 ∉ S) :
    ω (primeTime m) = mapOrZero (· ^ m.2.val) (h m.1)

variable {S : Set Nat.Primes} {h : Nat.Primes → Measure G}
  [IsTopologicalGroup G] [BorelSpace G]

lemma IsSpectrum.fullLaw (hs : IsSpectrum S h) :
    ∃ ω, HasFullLaw S h ω := by
  classical
  obtain ⟨v, hv⟩ := hs.residual
  have := hv.prob
  have := hs.prob
  let ι := {m : Nat.Primes × ℕ+ // m.1 ∉ S}
  let t : ι → ℝ := fun m ↦ primeTime m.val
  have inj : Function.Injective t := primeTime_injective.comp Subtype.val_injective
  let H : ι → Measure G := fun m ↦ (h m.val.1).map (· ^ m.val.2.val)
  let W : ℝ → Measure G := fun x ↦ if hx : ∃ m, t m = x then H hx.choose else v x
  have prime (m : ι) : W (t m) = H m := by
    have hx : ∃ m', t m' = t m := ⟨_, rfl⟩
    simp [W, hx, inj hx.choose_spec]
  have off {x} (hx : x ∉ range t) : W x = v x := dite_eq_right hx
  let ω : Kernel ℝ G := ⟨W, v.measurable.measurable_of_countable_ne
    ((countable_range t).mono fun x hne ↦ by_contra fun hx ↦ hne (off hx).symm)⟩
  have hpc (x) : IsProbabilityMeasure (ω x) ∧ IsCentralMeasure (ω x) := by
    change IsProbabilityMeasure (W x) ∧ IsCentralMeasure (W x)
    by_cases hx : x ∈ range t
    · obtain ⟨m, rfl⟩ := hx
      rw [prime]
      exact ⟨(Measure.isProbabilityMeasure_map_iff
          (continuous_pow _).measurable.aemeasurable).mpr inferInstance,
        (hs.central _ m.property).map_pow _⟩
    rw [off hx]
    exact ⟨inferInstance, hv.central x⟩
  refine ⟨ω, ⟨⟨fun x ↦ (hpc x).1⟩, fun x ↦ (hpc x).2, ?_⟩, fun m hm ↦
    (prime ⟨m, hm⟩).trans (mapOrZero_eq_map (continuous_pow _).measurable.aemeasurable).symm⟩
  have hae : ∀ᵐ x ∂betaMeasure S, ∀ m, t m ≠ x := by
    refine ae_all_iff.mpr fun m ↦ ?_
    rw [ae_iff]
    simpa only [not_ne_iff, @eq_comm _ (t m), ofPred_eq_eq_singleton, betaMeasure_singleton]
      using primeMeasure_primeTime_of_notMem m.property
  intro ρ y
  rw [hv.variation ρ y]
  congr 3
  apply integral_congr_ae
  filter_upwards [hae] with x hx
  rw [show ω x = v x from off (by rintro ⟨m, hm⟩; exact hx m hm)]

end OAI.NumberTheory.Langlands.ArithmeticIntersections
