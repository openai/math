module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windows.Measures
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Height
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relative.Plots
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relative.Action
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invariant.Analytic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windows.Landing.Landing

/-!
# Estimates uniformly in invariant coefficients
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Filter
open scoped TensorProduct

namespace BSD.P5.Windows
open P4 Relative OpenPort Invariant Common

/-- For V a low primary and desired decay rate a, here are uniform constants.
At all sufficiently high horizons, all puncture sets as prescribed:
V has entry, and any normalized potential computing the disk Euler characteristic
for the analytic short recurrence with projector gets both estimates.
Constants uniform also in projector and invariant datum. -/
theorem measured_window (B : Basin) {V : Primary} (low : V.Low) {a : ℝ} (ha : 0 < a) :
    ∃ d, ∀ᶠ T in atTop, ∀ S, Window T S →
    ∃ (hs : Guarded S) (hv : Entry S V), ∀ (D : Datum B) (b : ℂ ⊗[ℤ] (V.obj ⟶ V.obj)),
      tcomp b b = b → ∀ φ,
      Plots default (act (analyticY D S hs) ⟨V,hv⟩ ⟨V,hv⟩ b) φ →
      ∃ μ, Measured a d T φ μ := by
  exact Landing.measured_window B low ha

end BSD.P5.Windows

end OAI.NumberTheory.BirchSwinnertonDyer
