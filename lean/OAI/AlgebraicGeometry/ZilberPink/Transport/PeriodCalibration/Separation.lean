module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.PuncturedLines
import all OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.CuspBounds
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.QuotientMetricResults
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.DiskLiftProofs

/-!
Plank with coefficient separated.
Adapts the code from CompactificationBoundary.area, copied here with slight modifications.
-/

noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Transport.PeriodCalibration

open OAI.NumberTheory.Transcendence.PeriodBounds SurfaceMetric CompactificationBoundary
open Set Metric Filter Topology MeasureTheory TopologicalSpace
open scoped UpperHalfPlane ENNReal
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Hull.holds OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Keel.holds

@[expose] public def GeometricPeriods (K : ℝ) : Prop :=
  0 < K ∧ ∀ (N : ℕ), ∀ {U : Opens ℂ}, ((U : Set ℂ)ᶜ).Finite → ((U : Set ℂ)ᶜ).ncard ≤ N →
    ∀ {p : ℍ → U} {g}, Model .hyp p → Fits .hyp p g → g.area.real univ ≤ (N+1:ℝ)^2 * K

public theorem shoreExists : ∃ K, GeometricPeriods K := by
  obtain ⟨K,pos,mass⟩ := kernel_mass
  refine ⟨4^2 * K, by positivity, fun N => ?_⟩
  intro U hU hN p g hp hg
  have : Nonempty U := ⟨p UpperHalfPlane.I⟩
  let c := openTile U
  let A := hU.toFinset
  let f (w : ℂ × ℂ) (z : ℂ) := 4^2 * kernel (Real.log ‖w.2 - w.1‖) ‖z - w.1‖
  have int w : Integrable (f w) := (kernel_int _ _).const_mul _
  have nn w z : 0 ≤ f w z := mul_nonneg (by norm_num) (kernel_nonneg ..)
  let F z := ∑ w ∈ A ×ˢ A, f w z
  have hb : g.area univ ≤ ENNReal.ofReal (∫ z, F z) := by
    rw [← openTile_target U, ← c.image_source_eq_target,
      g.isArea c c.open_source.measurableSet Subset.rfl,
      ofReal_integral_eq_lintegral_ofReal (integrable_finsetSum _ fun _ _ => int _)
        (Eventually.of_forall fun z => Finset.sum_nonneg fun w _ => nn w z)]
    apply le_trans _ (setLIntegral_le_lintegral c.source _)
    refine setLIntegral_mono' c.open_source.measurableSet fun z hz => ENNReal.ofReal_le_ofReal ?_
    obtain ⟨a,ha,b,hb,h⟩ := nearest hU hp hg hz
    refine h.trans (show f (a,b) z ≤ F z from
      Finset.single_le_sum (f := fun w => f w z) (fun w _ => nn w z) ?_)
    exact Finset.mem_product.mpr ⟨hU.mem_toFinset.mpr ha, hU.mem_toFinset.mpr hb⟩
  have eq : (∫ z, F z) = (A.card:ℝ)^2 * (4^2 * K) := by
    unfold F
    rw [integral_finsetSum _ fun _ _ => int _]
    simp only [f, integral_const_mul, mass, Finset.sum_const, Finset.card_product,
      nsmul_eq_mul, Nat.cast_pow, ← sq]
  rw [eq] at hb
  apply le_trans (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb)
  rw [ENNReal.toReal_ofReal (by positivity)]
  have : (A.card:ℝ) ≤ N := by exact_mod_cast ((ncard_eq_toFinset_card _ hU) ▸ hN)
  gcongr
  linarith

public def tide : ℝ := shoreExists.choose
public theorem tide_spec : GeometricPeriods tide := shoreExists.choose_spec

end OAI.AlgebraicGeometry.ZilberPink.Transport.PeriodCalibration
