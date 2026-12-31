module

public import OAI.Analysis.AsymptoticField.Integral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Compatibility of Colombeau integral and interval integral

If representatives of the integrand are interval integrable in complete
spaces, ordinary real interval integration represents Colombeau interval
integration: apply the same raw increment criterion used for mesh sums.

Separate file so that `Integral` does not pull in the measure theory imports.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis

@[expose] public noncomputable section
namespace AsymptoticField

open Filter Set
open scoped Topology

open _root_.MeasureTheory

variable [Scale]
variable {Y : Type} {Y₀ : ℕ → Type}
variable [Model Y Y₀]
variable [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
variable [∀ i, NormedAddCommGroup (Y₀ i)] [∀ i, NormedSpace ℝ (Y₀ i)]
variable [∀ i, CompleteSpace (Y₀ i)] [ModelNorm Y Y₀]
variable {a b : 𝓡} {f : 𝓡 → Y} {g : ∀ i, ℝ → Y₀ i} {r s : RepresentativeSequence ℝ}

/-- Real interval integration represents `intervalIntegral`. -/
theorem RepOn.intervalIntegral_of_integrable (hg : RepOn g f (uIcc a b))
    (ha : Represents r a) (hb : Represents s b)
      (hi : Ev i, IntervalIntegrable (g i) volume (r i) (s i)) :
    Represents (fun i => ∫ x in r i..s i, g i x) (AsymptoticField.intervalIntegral a b f) := by
  have hp : Ev i, DCIncrement (g i) (fun t => ∫ x in r i..t, g i x) (r i) (s i) 0 := by
    filter_upwards [hi] with i hii x hx y hy c R h
    have h' {x y} (hx : x ∈ uIcc (r i) (s i)) (hy : y ∈ uIcc (r i) (s i)) :=
      hii.mono_set (ordConnected_uIcc.uIcc_subset hx hy)
    rw [sub_zero, add_zero] at h
    rw [intervalIntegral.integral_interval_sub_left (h' left_mem_uIcc hy) (h' left_mem_uIcc hx),
      ← intervalIntegral.integral_const,
      ← intervalIntegral.integral_sub (h' hx hy) intervalIntegrable_const, mul_comm]
    exact intervalIntegral.norm_integral_le_of_norm_le_const (fun z hz => h z ⟨hz.1.le, hz.2⟩)
  simpa using (hg.dc_intervalIntegral_of_increment ha hb Represents.zero hp).2

theorem RepOn.intervalIntegral (hg : RepOn g f (uIcc a b))
    (ha : Represents r a) (hb : Represents s b) (hc : Ev i, ContinuousOn (g i) (uIcc (r i) (s i))) :
    Represents (fun i => ∫ x in r i..s i, g i x) (AsymptoticField.intervalIntegral a b f) :=
  hg.intervalIntegral_of_integrable ha hb (hc.mono fun _ h => h.intervalIntegrable)

end AsymptoticField

end

end OAI.Analysis
