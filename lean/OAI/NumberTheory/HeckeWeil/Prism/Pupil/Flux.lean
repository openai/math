module
public import OAI.NumberTheory.HeckeWeil.Prism.Pupil.Growth

/-!
# Bose density invariances
-/

@[expose] public section
noncomputable section

open Set Filter Topology
open scoped Classical
namespace OAI.NumberTheory.HeckeWeil.Prism

namespace Pupil

open MeasureTheory Real T OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace ENNReal

theorem volume_site : volume =
    Measure.map (fun z : ℝ × Plane => WithLp.toLp 2 z) (volume.prod volume) := by
  rw [← Measure.volume_eq_prod]
  exact (WithLp.volume_preserving_toLp _ _).map_eq.symm

theorem flux_unit (q) : flux q 1 = bose q := by
  simp [flux, bose, kernel, betaSite]

/-- Exact density split (cap and remainder). -/
theorem flux_split {q : ℕ} (hq : 0 < q) {s} (hs : 0 < s) :
    flux q s + flux 0 (q * s) = flux 0 s := by
  unfold flux
  rw [← withDensity_add_left (by fun_prop)]
  congr 1
  ext x
  rw [Pi.add_apply, ← ENNReal.ofReal_add (kernel_nonneg ..) (kernel_nonneg ..)]
  simp [kernel, split hq hs.ne']

theorem bose_split {q} (hq : 0 < q) :
    bose q + flux 0 q = bose 0 := by
  simpa [flux_unit] using flux_split hq one_pos

theorem bose_radial {e : Site → Site} (q) (m : MeasurePreserving e volume volume)
    (n : ∀ x, ‖e x‖ = ‖x‖) : MeasurePreserving e (bose q) (bose q) := by
  refine ⟨m.measurable, ?_⟩
  ext A hA
  rw [Measure.map_apply m.measurable hA, bose, withDensity_apply _ hA,
    withDensity_apply _ (hA.preimage m.measurable)]
  have h := setLIntegral_map (μ := volume) hA (measurable_betaSite q).ennreal_ofReal m.measurable
  simpa [m.map_eq, betaSite, n] using h.symm

/-- Display scaling pushes flux to `s` times Bose. -/
theorem flux_scale (q) {s} (h : 0 < s) :
    Measure.map (s • ·) (flux q s) = ENNReal.ofReal s • bose q := by
  have m : Measurable (fun x : Site => s • x) := by fun_prop
  ext A hA
  rw [Measure.map_apply m hA, flux, withDensity_apply _ (hA.preimage m),
    Measure.smul_apply, bose, withDensity_apply _ hA]
  have kernel_scale (x : Site) :
      ENNReal.ofReal (kernel q s x) =
        ENNReal.ofReal (s ^ 4) * ENNReal.ofReal (betaSite q (s • x)) := by
    rw [← ENNReal.ofReal_mul (by positivity), kernel, scaled, ite_eq_right h.ne',
      betaSite, norm_smul, Real.norm_of_nonneg h.le]
  simp_rw [kernel_scale]
  rw [lintegral_const_mul _ (by fun_prop),
    ← setLIntegral_map hA (measurable_betaSite q).ennreal_ofReal m,
    Measure.map_addHaar_smul _ h.ne', dim_site, abs_of_pos (by positivity),
    Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), show s ^ 4 * (s ^ 3)⁻¹ = s by field_simp]

end Pupil
end OAI.NumberTheory.HeckeWeil.Prism
