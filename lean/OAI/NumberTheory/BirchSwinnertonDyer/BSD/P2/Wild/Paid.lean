module
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Keeping track of expectations
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild
open MeasureTheory Filter Topology Set
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- An extended nonnegative random variable of given mean. -/
structure Paid (P : Measure Ω) (f : Ω → ℝ≥0∞) (a : ℝ≥0∞) : Prop where
  meas : AEMeasurable f P
  mean : ∫⁻ ω, f ω ∂P = a

/-- A real random variable of mean one. -/
structure UnitPaid (P : Measure Ω) (f : Ω → ℝ) : Prop where
  nonneg : ∀ ω, 0 ≤ f ω
  meas : Measurable f
  paid : Paid P (fun ω => ENNReal.ofReal (f ω)) 1

namespace Paid
variable {P : Measure Ω} {f g : Ω → ℝ≥0∞} {a : ℝ≥0∞}

lemma congr (h : Paid P f a) (he : f =ᵐ[P] g) : Paid P g a :=
  ⟨h.meas.congr he, (lintegral_congr_ae he.symm).trans h.mean⟩

lemma mul (h : Paid P f a) (b : ℝ≥0∞) : Paid P (fun ω => f ω * b) (a * b) :=
  ⟨h.meas.mul_const b, by rw [lintegral_mul_const'' b h.meas, h.mean]⟩

lemma finite (h : Paid P f a) (ha : a ≠ ∞) : ∀ᵐ ω ∂P, f ω < ∞ :=
  ae_lt_top' h.meas (by rwa [h.mean])

lemma saturate (h : Paid P f a) (k : Paid P g a) (ha : a ≠ ∞) (hle : f ≤ᵐ[P] g) :
    f =ᵐ[P] g :=
  ae_eq_of_ae_le_of_lintegral_le hle (by rwa [h.mean]) k.meas (by rw [h.mean,k.mean])

lemma saturate_measure {X ι : Type*} [MeasurableSpace X] [Countable ι]
    (s : ι → Set X) (cover : ⋃ i, s i = univ)
    {μ ν : Ω → Measure X}
    (paid : ∀ i, ∃ b, b ≠ ∞ ∧
      Paid P (fun ω => μ ω (s i)) b ∧ Paid P (fun ω => ν ω (s i)) b)
    (hle : μ ≤ᵐ[P] ν) :
    μ =ᵐ[P] ν := by
  have step (i) : ∀ᵐ ω ∂P, (μ ω).restrict (s i) = (ν ω).restrict (s i) := by
    obtain ⟨b,hb,h,g⟩ := paid i
    filter_upwards [hle, h.finite hb,
      h.saturate g hb (hle.mono fun _ hw => hw _)] with ω hw lt eq
    have : IsFiniteMeasure ((μ ω).restrict (s i)) := isFiniteMeasure_restrict.mpr lt.ne
    exact Measure.eq_of_le_of_measure_univ_eq (Measure.restrict_mono Subset.rfl hw) (by simpa)
  filter_upwards [ae_all_iff.mpr step] with ω hw
  simpa [cover] using Measure.restrict_iUnion_congr.mpr hw

end Paid

lemma UnitPaid.mul {P : Measure Ω} {f} (h : UnitPaid P f) (b : ℝ≥0∞) :
    Paid P (fun ω => ENNReal.ofReal (f ω) * b) b := by
  simpa only [one_mul] using h.paid.mul b

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild
