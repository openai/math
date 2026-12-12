module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Theta.Activation
import all OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.BandIdentification
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.BandIdentification
import OAI.NumberTheory.Transcendence.PeriodBounds.Arena.CalculusProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.LawsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.ThetaInputProofs

/-!
Uniform squared error bound for flyers on one compact.
Adapted from PeriodBounds.CuspComparison.BandIdentification runPoster.

This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid.Theta
open OAI.NumberTheory.Transcendence.PeriodBounds

open CuspComparison CuspComparison.Noon Filter Arena StateSpace
open scoped UpperHalfPlane MatrixGroups Alphabet
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.Arena.Facts.holds
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.StateLaws.holds
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.QueryActionLaws.holds

private lemma error_budget (D C : ℝ) :
    ∃ R : ℝ, ∀ k : ℝ, error .unit D C k ≤ R * (√(Real.log k) + 1) := by
  obtain ⟨R,h,j⟩ := exists_ge_ge (4 * (C^2 + Real.log (Digit.val : ℝ)))
    (4 * (2*C + 4*(|C|+64*(D+1))))
  refine ⟨R,fun k => ?_⟩
  simp only [error,slack,Therm.width_unit]
  linarith only [h,mul_le_mul_of_nonneg_right j (Real.sqrt_nonneg (Real.log k))]

theorem playbill (K : Set ℍ) (hK : IsCompact K) (C : ℝ) (F : ℝ → ℝ) :
    ∃ R : ℝ, ∀ e : Engine, ∀ᶠ n in atTop,
      ∀ τ ∈ K, ∀ x, ActivationEstimate (glass e) e.k C F τ x →
      dist x (plume (activation e) τ n)^2 ≤ R * (√(Real.log e.k) + 1) := by
  obtain ⟨U,b,hb⟩ := beam (g '' K) (hK.image cg)
    (by rintro _ ⟨τ,-,rfl⟩; simp [g])
  obtain ⟨L, Lc⟩ := hK.exists_bound_of_continuousOn cc.continuousOn
  let V := b (L * 16)
  obtain ⟨M,MU,MV,MiddleConvolution,MF⟩ :
      ∃ M : ℝ, U ≤ M ∧ V ≤ M ∧ C ≤ M ∧ F 16 ≤ M :=
    ⟨max (max U V) (max C (F 16)), by simp⟩

  obtain ⟨D₀,hD₀⟩ :=
    hK.exists_bound_of_continuousOn UpperHalfPlane.continuous_coe.continuousOn
  let D := max 0 D₀
  have hD : 0 ≤ D := le_max_left ..
  have dp : 0 ≤ 1 + D := by linarith
  obtain ⟨R,r⟩ := error_budget (1+D) M
  refine ⟨R,fun e => ?_⟩
  filter_upwards [(hb e).2.2 (L * 16), eventually_ge_atTop (seat e.k)]
    with n qn nd τ hτ x fx
  have direct := (pair_blocks (Straddles.radial' nd)
    ((hD₀ τ hτ).trans (le_max_right 0 _))).direct hD
  have ht : g τ ∈ g '' K := ⟨_,hτ,rfl⟩
  refine ((law e).near .unit (seat_ok e.fuel.k_one) dp direct
    fx.lower ((fx.quiet _).mono le_rfl MF) (fx.close.trans (by simpa))
    (caps_restrict ..).lower ?_ ?_).trans (r e.k)
  · have s := (qn _ ht).scale (c τ)
      (mul_le_mul_of_nonneg_right (Lc τ hτ) (show (0:ℝ) ≤ 16 by norm_num))
    simp only [ask, ← tag] at s
    exact s.mono le_rfl MV
  · exact (dist_step ..).trans (((hb e).2.1 _ ht).trans (by simpa))

end OAI.AlgebraicGeometry.ZilberPink.Grid.Theta
