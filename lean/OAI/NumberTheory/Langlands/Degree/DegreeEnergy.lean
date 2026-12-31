module

public import OAI.NumberTheory.Langlands.Degree.HNDefs
public import OAI.NumberTheory.Langlands.ScoreLaw

/-!
# Slope energy (unhalved second moment)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

namespace Degree

open MeasureTheory
open scoped ENNReal

variable {L : Type*} [CompleteLattice L] [Ranked L] (D : Degree L)

/-- Slope energy, i.e. second moment (**not** half). -/
def energy : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂D.hn.law

theorem energy_lt_top : D.energy < ⊤ ↔ D.hn.L2 := by
  rw [lt_top_iff_ne_top]
  exact lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
    (Filter.Eventually.of_forall fun _ => sq_nonneg _)

theorem energy_ne_top : D.energy ≠ ⊤ ↔ D.hn.L2 := by
  rw [← lt_top_iff_ne_top, energy_lt_top]

theorem energy_real : D.energy.toReal = ∫ x, x ^ 2 ∂D.hn.law :=
  (integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    (by fun_prop)).symm

end Degree

end OAI.NumberTheory.Langlands
