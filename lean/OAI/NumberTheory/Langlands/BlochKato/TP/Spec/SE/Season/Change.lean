module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE.Climate
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Lambda

/-!
# Intensity in linear coordinates

Two generic tools: write intensity in coordinates up to positive scalar;
use degree-one homogeneity to change packet scale.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE


namespace Season

open ArithmeticIntersections.Measurements MeasureTheory Set Filter Topology

open Measure

theorem chart {D E : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [MeasurableSpace D] [BorelSpace D]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (ν : Measure D) [IsAddHaarMeasure ν]
    (c : D ≃ₗ[ℝ] E) :
    ∃ a > (0:ℝ), ∀ (s : Set E) (f : E → ℝ),
      (∫ x in s, f x ∂Λ E) =
        a * ∫ z in c ⁻¹' s, f (c z) / ‖c z‖ ^ (Module.finrank ℝ E + 1) ∂ν := by
  have : IsAddHaarMeasure (ν.map c) :=
    c.toContinuousLinearEquiv.isAddHaarMeasure_map ν
  have hm : MeasurableEmbedding c :=
    c.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  let a := volume.addHaarScalarFactor (ν.map c)
  have ha : 0 < (a:ℝ) :=
    addHaarScalarFactor_pos_of_isAddHaarMeasure volume (ν.map c)
  have hv : (volume : Measure E) = (a : ENNReal) • ν.map c :=
    isAddLeftInvariant_eq_smul volume (ν.map c)
  let n := Module.finrank ℝ E
  refine ⟨(a:ℝ) * intensityConst n, mul_pos ha (intensityConst_pos _), fun s f => ?_⟩
  rw [Λ_eq_withDensity,
    setIntegral_withDensity_eq_setIntegral_toReal_smul' s measurable_ΛDensity
      (.of_forall fun x => ENNReal.ofReal_lt_top),
    hv, restrict_smul, integral_smul_measure, hm.setIntegral_map,
    ENNReal.coe_toReal, smul_eq_mul, mul_assoc, ← integral_const_mul (intensityConst n)]
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  have := intensityConst_pos (Module.finrank ℝ E)
  rw [ΛDensity, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  dsimp [n]
  ring

variable {ι : Type} [Fintype ι]

omit [Fintype ι] in
private theorem ray_scale (s : ℝ) (ξ : Mom ι) (u : Ray ι) :
    u.val (s • ξ) = s * u.val ξ := by
  have ha (a : Axis ι) : a.val (s • ξ) = s * a.val ξ := by
    cases a with
    | vert => rfl
    | side i p => cases p <;> simp [Axis.val, rad, mul_add, mul_sub]
  simp only [Ray.val, Dir.val, ha, ← mul_div_assoc]
  split <;> simp

private theorem scale_region (e : Aspect) (q : Rect ι) {s a : ℝ} (hs : 0 < s)
    (ha : a ≤ q.lo/s) :
    (block e (fun j => walls q j / s)).region a =
      (fun ξ => s • ξ) ⁻¹' (block e (walls q)).inside := by
  ext ξ
  have h : ξ ∈ (block e (fun j => walls q j / s)).inside ↔
      s • ξ ∈ (block e (walls q)).inside := by
    simp only [inside_block, ray_scale, lt_div_iff₀' hs]
  exact ⟨fun hm => h.mp hm.2, fun hm =>
    ⟨ha.trans_lt ((div_lt_iff₀' hs).mpr (packet_rad hm).1), h.mpr hm⟩⟩

theorem scaling (e : Aspect) (q : Rect ι) {s a : ℝ} (hs : 0 < s)
    (ha : a ≤ q.lo/s) :
    (block e (fun j => walls q j / s)).mass (Λ (Mom ι)) a =
      packetMass (Λ (Mom ι)) e q := by
  have hm : MeasurableEmbedding (fun ξ : Mom ι => s • ξ) :=
    (Homeomorph.smulOfNeZero s hs.ne').measurableEmbedding
  have hrad (ξ : Mom ι) : rad (s • ξ) = s * rad ξ := rfl
  have h := hm.setIntegral_map (μ := Λ (Mom ι)) rad (block e (walls q)).inside
  rw [map_smul_Λ hs.ne', restrict_smul, integral_smul_measure,
    abs_of_pos hs, ENNReal.toReal_ofReal hs.le, smul_eq_mul] at h
  simp_rw [hrad, integral_const_mul] at h
  rw [Plot.mass, packetMass, Plot.mass, packet_region q.pos.le,
    scale_region e q hs ha]
  exact mul_left_cancel₀ hs.ne' h.symm

omit [Fintype ι] in
theorem fee_bound (μ : Measure (Mom ι)) (s : Plot ι)
    {U : Set (Mom ι)} {a k h : ℝ}
    (hh : 0 < h) (hk : k ≤ h) (hs : s.region a ⊆ U)
    (hU : MeasurableSet U) (hfin : μ U < ⊤)
    (hband : ∀ ξ ∈ U, rad ξ ∈ Ioo 0 h) :
    s.fee μ a k ≤ 2 * h * μ.real U := by
  have ha : ∀ᵐ ξ ∂μ.restrict (s.region a), rad ξ ∈ Ioo 0 h :=
    ae_restrict_of_ae_restrict_of_subset hs (ae_restrict_of_forall_mem hU hband)
  have hm : s.mass μ a ≤ h * μ.real (s.region a) := calc
    s.mass μ a ≤ ∫ _ξ in s.region a, h ∂μ := integral_mono_of_nonneg
      (ha.mono fun _ hx => hx.1.le)
      (integrableOn_const ((measure_mono hs).trans_lt hfin).ne)
      (ha.mono fun _ hx => hx.2.le)
    _ = _ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
  unfold Plot.fee
  calc
    _ ≤ h * μ.real (s.region a) + h * μ.real (s.region a) :=
      add_le_add hm (mul_le_mul_of_nonneg_right hk measureReal_nonneg)
    _ = 2 * h * μ.real (s.region a) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (measureReal_mono hs hfin.ne) (by positivity)

end Season
end OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE
