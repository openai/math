module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.SlopeLaw.Density
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.FrequencyDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Frequency


public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.SlopeLaw

open MeasureTheory Set Filter Topology WithLp
open scoped ENNReal RealInnerProductSpace

private abbrev Two := WithLp 2 (ℝ × ℝ)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local instance : SFinite (Lam : Measure ℝ) := by rw [Lam_real]; infer_instance

private lemma fiber {c r : ℝ} (hc : 0 < c) (hr : r ≠ 0) {f : ℝ → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ z, ENNReal.ofReal (c / ‖toLp 2 (r,z)‖ ^ 3) * f z =
      ENNReal.ofReal |r| * (ENNReal.ofReal (2*c / |r|^3) * ∫⁻ y, f (|r| * y) ∂law) := by
  have hnorm (y : ℝ) : ‖toLp 2 (r,|r| * y)‖ = |r| * root y := by
    rw [prod_norm_eq_of_L2]
    change Real.sqrt (‖r‖^2 + ‖|r| * y‖^2) = _
    simp only [Real.norm_eq_abs, sq_abs, mul_pow]
    rw [← Real.sqrt_sq_eq_abs, root, ← Real.sqrt_mul (sq_nonneg _)]
    congr 1
    ring
  rw [← Real.smul_map_volume_mul_left (abs_ne_zero.mpr hr), abs_abs, lintegral_smul_measure,
    lintegral_map (by fun_prop) (by fun_prop), smul_eq_mul]
  rw [law, lintegral_withDensity_eq_lintegral_mul _ d_meas (by fun_prop),
    ← lintegral_const_mul' (ENNReal.ofReal (2*c/|r|^3)) _ ENNReal.ofReal_ne_top]
  congr 1
  refine lintegral_congr fun y => ?_
  rw [hnorm, Pi.mul_apply, ← mul_assoc (ENNReal.ofReal (2*c / |r|^3)),
    ← ENNReal.ofReal_mul (by positivity)]
  simp [density]
  ring_nf

private lemma two_marg {F G : Two → ℝ≥0∞} (hF : Measurable F) (hG : Measurable G)
    (he : ∀ r : ℝ, r ≠ 0 → ∫⁻ y, F (toLp 2 (r, |r| * y)) ∂law =
      ∫⁻ y, G (toLp 2 (r, |r| * y)) ∂law) :
    ∫⁻ x, F x ∂Lam = ∫⁻ x, G x ∂Lam := by
  obtain ⟨c,hc,h⟩ := Lam_density (E := Two)
  have hd : Module.finrank ℝ Two + 1 = 3 := by
    rw [(WithLp.linearEquiv 2 ℝ _).finrank_eq, Module.finrank_prod]; simp
  rw [hd] at h
  let D := fun x : Two => ENNReal.ofReal (c / ‖x‖ ^ 3)
  have hD : Measurable D := by fun_prop
  have exp (v : Two → ℝ≥0∞) (hv : Measurable v) :
      ∫⁻ x, v x ∂Lam = ∫⁻ r : ℝ, ∫⁻ z : ℝ, D (toLp 2 (r,z)) * v (toLp 2 (r,z)) := by
    rw [h, lintegral_withDensity_eq_lintegral_mul _ hD hv,
      ← (volume_preserving_toLp ℝ ℝ).lintegral_comp (hD.mul hv), Measure.volume_eq_prod,
      lintegral_prod]
    · rfl
    · exact (((hD.mul hv).comp (volume_preserving_toLp ℝ ℝ).measurable)).aemeasurable
  rw [exp F hF, exp G hG]
  refine lintegral_congr_ae ?_
  filter_upwards [show ∀ᵐ r : ℝ, r ≠ 0 from by rw [ae_iff]; simp] with r hr
  unfold D
  rw [fiber hc hr (by fun_prop), fiber hc hr (by fun_prop), he r hr]

variable {e f : E}

private lemma projection (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hef : ⟪e,f⟫ = 0) :
    MeasurePreserving (fun q => toLp 2 (⟪e,q⟫,⟪f,q⟫)) Lam Lam := by
  let ι : Two →ₗᵢ[ℝ] E := {
    toFun x := x.fst • e + x.snd • f
    map_add' x y := by simp [add_smul]; abel
    map_smul' t x := by simp [smul_add, mul_smul]
    norm_map' x := by
      change ‖x.fst • e + x.snd • f‖ = _
      rw [prod_norm_eq_of_L2 x, ← Real.sqrt_sq (norm_nonneg _), norm_add_sq_real]
      simp [real_inner_smul_left, real_inner_smul_right, hef, norm_smul, he, hf] }
  have hm : (fun q => toLp 2 (⟪e,q⟫,⟪f,q⟫)) = ⇑(adj ι) := by
    funext q
    refine ext_inner_left ℝ fun x => ?_
    rw [inner_adj, prod_inner_apply]
    change ⟪x.fst,⟪e,q⟫⟫ + ⟪x.snd,⟪f,q⟫⟫ = ⟪x.fst • e + x.snd • f,q⟫
    simp [inner_add_left, real_inner_smul_left, mul_comm]
  rw [hm]
  exact mp_Lam ι

private lemma one (he : ‖e‖ = 1) :
    MeasurePreserving (fun q => ⟪e,q⟫) Lam Lam := by
  simp_rw [← adj_rayIso he]; exact mp_Lam _

private lemma pair_marg (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hef : ⟪e,f⟫ = 0)
    {F : ℝ → ℝ → ℝ≥0∞} (hF : Measurable (Function.uncurry F))
    {g : ℝ → ℝ≥0∞} (hg : Measurable g)
    (h : ∀ r, r ≠ 0 → ∫⁻ y, F r (|r| * y) ∂law = g r) :
    ∫⁻ q, F ⟪e,q⟫ ⟪f,q⟫ ∂Lam = ∫⁻ r, g r ∂Lam := by
  rw [← (one he).lintegral_comp hg]
  have h₁ : Measurable (fun x : Two => F x.fst x.snd) :=
    hF.comp (volume_preserving_ofLp ℝ ℝ).measurable
  have h₂ : Measurable (fun x : Two => g x.fst) :=
    hg.comp (volume_preserving_ofLp ℝ ℝ).measurable.fst
  refine ((projection he hf hef).lintegral_comp h₁).trans (Eq.trans ?_
    ((projection he hf hef).lintegral_comp h₂).symm)
  refine two_marg h₁ h₂ fun r hr => ?_
  change ∫⁻ y, F r (|r| * y) ∂law = ∫⁻ _, g r ∂law
  rw [h r hr, lintegral_const, measure_univ, mul_one]

lemma mp (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hef : ⟪e,f⟫ = 0) :
    MeasurePreserving (fun q => (⟪e,q⟫, ⟪f,q⟫/|⟪e,q⟫|)) Lam (Lam.prod law) := by
  refine ⟨by fun_prop, (Measure.ext_iff_lintegral _).mpr fun φ hφ => ?_⟩
  rw [lintegral_map hφ (by fun_prop), lintegral_prod _ hφ.aemeasurable]
  refine pair_marg he hf hef (F := fun r z => φ (r,z/|r|))
    (hφ.comp (by fun_prop)) hφ.lintegral_prod_right' fun r hr => ?_
  simp [mul_div_cancel_left₀ _ (abs_ne_zero.mpr hr)]

lemma mp' (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hef : ⟪e,f⟫ = 0) :
    MeasurePreserving (fun q => (⟪e,q⟫, ⟪f,q⟫)) Lam
      ((Lam.prod law).map (fun ry => (ry.1, |ry.1| * ry.2))) := by
  refine ⟨by fun_prop, (Measure.ext_iff_lintegral _).mpr fun φ hφ => ?_⟩
  rw [lintegral_map hφ (by fun_prop), lintegral_map hφ (by fun_prop), lintegral_prod]
  · exact pair_marg he hf hef (F := fun r z => φ (r,z)) hφ
      (Measurable.lintegral_prod_right' (f := fun ry => φ (ry.1, |ry.1| * ry.2)) (by fun_prop))
      fun _ _ => rfl
  · fun_prop

lemma horizontal_mp {e f : Axis} (hef : ⟪(e:Base),(f:Base)⟫ = 0) :
    MeasurePreserving (fun q => (horizontal e q, horizontal f q / |horizontal e q|)) Lam
      (Lam.prod law) :=
  mp (e := Base.plane e) (f := Base.plane f) (by simp [e.2]) (by simp [f.2]) (by simpa)

lemma horizontal_mp' {e f : Axis} (hef : ⟪(e:Base),(f:Base)⟫ = 0) :
    MeasurePreserving (fun q => (horizontal e q, horizontal f q)) Lam
      ((Lam.prod law).map (fun ry => (ry.1, |ry.1| * ry.2))) :=
  mp' (e := Base.plane e) (f := Base.plane f) (by simp [e.2]) (by simp [f.2]) (by simpa)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.SlopeLaw
