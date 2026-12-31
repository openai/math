module

public import OAI.MeasureTheory.Langlands.InvariantMapOrZero
public import OAI.NumberTheory.Langlands.CubeChart.Cube
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.MeasureTheory.Group.Measure
import OAI.NumberTheory.Langlands.CubeChart.CubeCover
import OAI.NumberTheory.Langlands.CubeChart.Tiling.TilingDensity

/-!
# Volume calibration in mixed charts

Two local charts with unimodular linear transition approximation
have the same small-cube Haar density. We show this here using a
quadratic error hypothesis (given both ways) and the mixed-chart covering theorem.
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.CubeChart

open MeasureTheory.Langlands

open Filter Topology _root_.MeasureTheory

variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [MeasurableSpace H] {ν : Measure H} [hν : IsHaarMeasureForMapOrZero ν]
  {d : ℕ} {C D : CubeChart H d}

private lemma density_le (h : C.Local) (k : D.Local)
    (shape : ∃ L : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ), |LinearMap.det L.toLinearMap| = 1 ∧
      ∃ B > 0, ∀ᶠ g in 𝓝 1, ‖C.coord g - L (D.coord g)‖ ≤ B * ‖D.coord g‖ ^ 2)
    {x y : ℝ} (hx : Tendsto (fun t => ν.real (C.cube t) / t ^ d) (𝓝[>] 0) (𝓝 x))
    (hy : Tendsto (fun t => ν.real (D.cube t) / t ^ d) (𝓝[>] 0) (𝓝 y)) :
    x ≤ y := by
  let := hν.haar
  let := hν.translations
  have small : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have shrink : Tendsto (fun t => t ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using small.pow 2
  have pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ 0 < t ^ 2 := by
    filter_upwards [self_mem_nhdsWithin] with _ ht using ⟨ht, pow_pos ht _⟩
  have ratio : Tendsto (fun t => t ^ 2 / t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine small.congr' (pos.mono fun _ ht => ?_)
    simp [sq, ht.1.ne']
  have lim := hy.comp (tendsto_nhdsWithin_iff.mpr ⟨shrink, pos.mono fun _ ht => ht.2⟩)
  have mod : Tendsto (fun ε => (1 + ε) * y) (𝓝[>] 0) (𝓝 y) := by
    simpa using (small.const_add 1).mul_const y
  refine ge_of_tendsto mod ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  refine le_of_tendsto_of_tendsto hx (lim.const_mul (1 + ε)) ?_
  filter_upwards [pos, pave_cover h k shape _ _ pos small ratio hε,
    shrink.eventually k.compact_cube] with t ht cover compact
  obtain ⟨n, o, count, cov⟩ := cover
  have volume := Tiling.measure_cover ν compact o fun x hx =>
    (cov x hx).imp fun _ hi => Set.mem_smul_set_iff_inv_smul_mem.mpr hi
  rw [Fintype.card_fin] at volume
  rw [Function.comp_apply, ← mul_div_assoc, div_le_div_iff₀ (pow_pos ht.1 _) (pow_pos ht.2 _)]
  refine (mul_le_mul_of_nonneg_right volume (pow_pos ht.2 _).le).trans ?_
  rw [mul_right_comm, mul_right_comm (1 + ε)]
  exact mul_le_mul_of_nonneg_right count measureReal_nonneg

public lemma transferDensity [T2Space H] [BorelSpace H] (h : C.Local) (k : D.OK ν)
    (shape : ∃ L : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ), |LinearMap.det L.toLinearMap| = 1 ∧
      ∃ B > 0, ∀ᶠ g in 𝓝 1, ‖C.coord g - L (D.coord g)‖ ≤ B * ‖D.coord g‖ ^ 2)
    (shape' : ∃ L : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ), |LinearMap.det L.toLinearMap| = 1 ∧
      ∃ B > 0, ∀ᶠ g in 𝓝 1, ‖D.coord g - L (C.coord g)‖ ≤ B * ‖C.coord g‖ ^ 2)
    (hc : C.c = D.c) : C.OK ν := by
  let := hν.haar
  let := hν.translations
  obtain ⟨x, -, lim⟩ := Tiling.density h ν
  refine ⟨h, ?_⟩
  have xy := density_le h k.toLocal shape lim k.calibrated
  have yx := density_le k.toLocal h shape' k.calibrated lim
  rwa [hc, ← le_antisymm xy yx]

end OAI.NumberTheory.Langlands.CubeChart
