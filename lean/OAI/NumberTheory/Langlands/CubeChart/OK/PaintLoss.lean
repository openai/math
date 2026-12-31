module

public import OAI.NumberTheory.Langlands.Tiling
import OAI.NumberTheory.Langlands.CubeChart.Tiling.TilingGlue
import OAI.NumberTheory.Langlands.MaskBounds
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Negligible waste in asymptotically efficient nets

Any cube net covering the arch mask must already have enough centers
lying *inside* to pay for the interior (which has full measure).
-/

public section
namespace OAI.NumberTheory.Langlands.CubeChart

open Set Filter Topology _root_.MeasureTheory
open scoped Pointwise

variable {H : Type} {d : ℕ} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [T2Space H] [LocallyCompactSpace H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H] {C : CubeChart H d} {ν : Measure H}
    [ν.IsHaarMeasure] (ok : C.OK ν)

include ok

open scoped Finset

/-- Cost of all centers minus any collection outside. -/
lemma OK.paintLoss (Ω : Jordan ν) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ ℓ in 𝓝[>] 0, ∀ (ι : Type) (g : ι → H) (s t : Finset ι),
      (∀ x ∈ Ω, ∃ j ∈ s, (g j)⁻¹ * x ∈ C.cube ℓ) →
      t ⊆ s → (∀ j ∈ t, g j ∉ Ω) →
      #t * C.mass ℓ ≤ #s * C.mass ℓ - ν.real Ω + ε := by
  classical
  have eq := Ω.isJordan.interior_mass_eq
  obtain ⟨K,sub,hK,low⟩ := Plaque.inner isOpen_interior.measurableSet
    (eq.trans_ne Ω.finite) (half_pos hε)
  have w : Tendsto (fun x => 2*x : ℝ → ℝ) (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa using (continuous_id.tendsto 0).const_mul (2:ℝ)
  let r (ℓ) := ν.real (C.cube ℓ) / C.mass ℓ
  have hr : Tendsto r (𝓝[>] 0) (𝓝 1) := by
    simpa only [r, mass, div_div, div_self C.pos.ne', mul_comm _ C.c]
      using (ok.calibrated.div_const C.c)
  have tol : ∀ᶠ ℓ in 𝓝[>] 0, (ν.real Ω - ε) * r ℓ < ν.real K := by
    refine (hr.const_mul (ν.real Ω - ε)).eventually (gt_mem_nhds ?_)
    unfold Measure.real at low ⊢
    rw [eq] at low; linarith
  filter_upwards [tol, hr.eventually (lt_mem_nhds zero_lt_one), self_mem_nhdsWithin,
    w.eventually (Tiling.widen ok.toLocal hK isOpen_interior sub),
    ok.toLocal.inv_loose 2 (by norm_num),
    ok.toLocal.compact_cube.filter_mono nhdsWithin_le_nhds]
      with ℓ low pos hl thick inv k ι g s t cov ts out
  have bound : ν.real K ≤ #(s \ t) * ν.real (C.cube ℓ) := by
    rw [← Fintype.card_coe]
    apply Tiling.measure_cover _ k (fun j : ↥(s \ t) => g j)
    intro x hx
    obtain ⟨j,hj,h⟩ := cov x (interior_subset (sub hx))
    have hg : g j ∈ Ω := interior_subset (thick
      ⟨x,hx,_,inv (inv_mem_inv.mpr h),by simp⟩)
    exact ⟨⟨j,Finset.mem_sdiff.mpr ⟨hj, fun hz => out j hz hg⟩⟩,
      mem_smul_set_iff_inv_smul_mem.mpr h⟩
  have b : ν.real Ω - ε ≤ (#s - (#t : ℝ)) * C.mass ℓ := by
    apply (mul_le_mul_iff_left₀ pos).mp
    rw [mul_assoc, show C.mass ℓ * r ℓ = _ from mul_div_cancel₀ _ (C.mass_pos hl).ne']
    rw [Finset.card_sdiff_of_subset ts,Nat.cast_sub (Finset.card_le_card ts)] at bound
    exact low.le.trans bound
  linarith

end OAI.NumberTheory.Langlands.CubeChart
