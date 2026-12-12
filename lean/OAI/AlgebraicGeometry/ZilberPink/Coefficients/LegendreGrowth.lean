module

public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.LegendreData
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.LogGrowth
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.Growth

/-!
# Homogeneous-coordinate growth
-/

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Coefficients.LegendreFamily

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems OAI.NumberTheory.Transcendence.MumfordTate.Spec
open Matrix

open Filter
open scoped _root_.Topology Matrix.Norms.Operator
open PurePeriod

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]

public lemma IsLegendre.growth {X : Panel 2 (line E).H Ix} (h : IsLegendre X)
    (a : ℂ → (line E).H.Mark) (x y : ℂ → ℂ) (b : ℂ → ℂˣ)
    (ca : ∀ᶠ z in high, ContinuousAt a z)
    (hx : AnalyticAt ℂ x 0) (hy : AnalyticAt ℂ y 0) (nz : x 0 ≠ 0 ∨ y 0 ≠ 0)
    (e : ∀ᶠ z in high, (b z).val = y (q z) ∧ coord (a z) = x (q z) / y (q z)) :
    Polylog (fun z => X.P (a z) * gauge (b z)) := by
  suffices s : Soft high (fun z => ‖z‖) (fun z => (X.P (a z) * gauge (b z)).val) by
    have w := (s.mono imray_le_high).trans FlagGeneration.LogLattice.ray_axis.norm
    refine ⟨w, inv_soft w (d := (X.P (a 0)).val.det) fun z => ?_⟩
    rw [Units.val_mul,det_mul,gauge_det,mul_one]
    exact h.det _ _
  rcases nz.symm with yn | xn
  · have A := (h.equation ca).soft (hx.div hy yn) (e.mono fun _ p => p.2)
    exact A.mul (gauge_soft_of_tendsto b
      ((hy.continuousAt.tendsto.comp FlagGeneration.LogLattice.qzero).congr' (e.mono fun _ p => p.1.symm)) yn)
  · have A := (h.flip_equation ca).soft (hy.div hx xn) (e.mono fun z p =>
      show (coord (a z))⁻¹ = _ by rw [p.2, inv_div]; rfl)
    let c z := (icoord (a z))⁻¹ * b z
    have tc : Tendsto (fun z => (c z).val) high (𝓝 (x 0)) := by
      refine (hx.continuousAt.tendsto.comp FlagGeneration.LogLattice.qzero).congr' ?_
      filter_upwards [e] with z p
      simp [c,icoord,p.2,← p.1]
    refine (A.mul (gauge_soft_of_tendsto c tc xn)).congr (.of_forall fun z => ?_)
    simp only [Function.comp_apply, flip, ← Units.val_mul]
    rw [mul_assoc, ← map_mul]
    rw [show icoord (a z) * c z = b z from mul_inv_cancel_left ..]

end OAI.AlgebraicGeometry.ZilberPink.Coefficients.LegendreFamily
