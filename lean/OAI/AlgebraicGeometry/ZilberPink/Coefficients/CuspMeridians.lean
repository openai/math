module

public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.LegendreEquation
public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.AffineMeridian

/-!
# Meridian existence
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Coefficients.LegendreFamily

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems OAI.NumberTheory.Transcendence.MumfordTate.Spec
open Matrix

open Filter
open scoped _root_.Topology Matrix.Norms.Operator

lemma reg_add_q (c : ℂ) : ∀ᶠ z in high, den (c + q z) ≠ 0 := by
  filter_upwards [avoid_q c 0,avoid_q c 1, avoid_q c (-1)] with z h0 h1 hn
  refine mul_ne_zero h0 (sub_ne_zero.mpr ?_)
  exact mt sq_eq_one_iff.mp (not_or.mpr ⟨h1,hn⟩)

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]

lemma meridian (X : Panel 2 (line E).H Ix) (c : ℂ) :
    ∃ a M, Meridian X.toArithmeticSystem a M ∧ ∀ᶠ z in high, coord (a z) = c + q z :=
  plain_meridian (line E) _ (fun w => c+w)
    ((reg_add_q c).mono fun z hz => by simpa [good_iff,den,sub_eq_zero] using hz)
    (.of_forall fun _ => (continuous_const.add continuous_q).continuousAt)

lemma meridian_inf (X : Panel 2 (line E).H Ix) :
    ∃ a M, Meridian X.toArithmeticSystem a M ∧ ∀ᶠ z in high, coord (a z) = (q z)⁻¹ := by
  refine plain_meridian (line E) _ (fun w => w⁻¹) ?_
    (.of_forall fun z => continuous_q.continuousAt.inv₀ (q_ne z))
  filter_upwards [reg_add_q 0] with z hz
  rw [zero_add] at hz
  simpa [good_iff,den,sub_eq_zero] using den_inv hz

end OAI.AlgebraicGeometry.ZilberPink.Coefficients.LegendreFamily
