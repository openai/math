module

public import OAI.Topology.Langlands.SubgroupSecondCountable
public import OAI.NumberTheory.Langlands.Arch.Crude
public import OAI.MeasureTheory.Langlands.HaarProb
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# From matrix coefficient bounds to Whittaker decay (interface)

An `L¹` estimate on both compact factors suffices, uniform in the Hilbert vectors.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Arch

open MeasureTheory.Langlands

open MGL _root_.MeasureTheory

variable {n : ℕ} {K : Type} [NontriviallyNormedField K] [LocalFld K]

/-- Weight in our decay estimate. -/
def majorant (c : ℝ) (a : Fin n → Kˣ) :=
  Real.sqrt (borelDelta a) * diagWeight a ^ c

lemma majorant_pos (c : ℝ) (a : Fin n → Kˣ) : 0 < majorant c a := by
  unfold majorant
  have := borelDelta_pos a
  have := diagWeight_pos a
  positivity

variable [MeasurableSpace K] [BorelSpace K]

/-- Matrix coefficient bound on average. -/
def AvgCoeff (c : ℝ) (π : HilbRep (MGL n K)) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : Fin n → Kˣ) (ℓ : π →L[ℂ] ℂ) (v : π),
    (∫ k : maxK n K × maxK n K, ‖ℓ (π.ρ (k.1.val * diag a * k.2.val) v)‖ ∂haarProb _) ≤
      C * majorant c a * ‖ℓ‖ * ‖v‖

class WhBridge : Prop where
  decay {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
      [MeasurableSpace K] [BorelSpace K] {n : ℕ}
      {b : ℝ} {π : HilbRep (MGL n K)} (h : ∀ c > b, AvgCoeff c π) : WhDecay b π

end OAI.NumberTheory.Langlands.Arch
