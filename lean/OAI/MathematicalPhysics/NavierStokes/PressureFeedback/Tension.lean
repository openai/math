module

public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Schedule
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Guard.Shell
import OAI.Analysis.AsymptoticField.SeparatedParameters.Separated
import OAI.Analysis.AsymptoticField.Representatives

/-!
# Setting the tension

Settings of the stress coefficient and fractional tension change
in Paper II, for the use in Paper III.

* `freq` is the base frequency λ for E.
* `fund` is the multiple Λ paid by the circle reserve,
  so that Λ/λ² is the stress coefficient (Paper II τ) in slot units.
* The modulation fraction for the excursion is Λ⁻¹.

Thus after scaling stresses by λ² we have unit strength for the modulation.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.Tension

open Analysis.AsymptoticField HarmonicTransfer

section
variable [Scale] [p : Params]

abbrev freq : 𝓡 := cpowN (p.B 430)
abbrev fund : 𝓡 := cpowN (p.B 398)

class SetUp [Slot.Stress] [Program.Percent] : Prop where
  tau : Slot.tau = fund / freq ^ 2
  frac : Program.Percent.frac = fund⁻¹
end

theorem choose : WStep (FarApart) (Slot.Stress Program.Percent SetUp : Guard.Gentle) := by
  filter_upwards with p
  intros
  have size : ‖fund / freq ^ 2‖ = Real.exp (p.B 398 - p.B 430 * 2) := by
    rw [norm_div, norm_pow, freq, fund, norm_cpowN, norm_cpowN,
      Real.exp_sub, mul_two, Real.exp_add, sq]
  have hb : ‖fund / freq ^ 2‖ ≤ Slot.tauBound := by
    rw [size]
    exact Real.exp_le_exp.mpr (by separate)
  have hf : ‖fund⁻¹‖ ≤ 1 := by
    rw [norm_inv, fund, norm_cpowN, ← Real.exp_neg, Real.exp_le_one_iff]
    separate
  let x : Slot.Stress := ⟨_, hb⟩
  let y : Program.Percent := ⟨_, hf⟩
  refine ⟨x, y, ⟨rfl, rfl⟩, ⟨?_⟩⟩
  exact size.le.trans (Real.exp_le_exp.mpr (by separate))

end PressureFeedback.Tension

end

end OAI.MathematicalPhysics.NavierStokes
