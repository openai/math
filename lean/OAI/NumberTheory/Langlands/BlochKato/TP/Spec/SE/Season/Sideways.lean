module

import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE.Season.Zoom
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE.Season.Change
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.LambdaProjection

/-!
# Side estimates

Project to the plane of radial and one transverse coordinate; intensity pushes to
plane intensity. In signed coordinates (r,y), density is at most C(e)y⁻³ on y>0.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE


namespace Season

open ArithmeticIntersections.Measurements MeasureTheory Set Filter Topology

open scoped RealInnerProductSpace

namespace Sideways

def cube (x : ℝ) := 1 / x ^ 3

theorem cube_eq : cube = fun x => x ^ (((-3:ℤ):ℝ)) := by
  funext x
  rw [Real.rpow_intCast, cube]
  simp

theorem cube_tail {t : ℝ} (ht : 0 < t) :
    ∫ x in Ioi t, cube x ≤ 1 / t^2 := by
  rw [cube_eq, integral_Ioi_rpow_of_lt (by norm_num) ht,
      show (((-3:ℤ):ℝ)) + 1 = (((-2:ℤ):ℝ)) by norm_num, Real.rpow_intCast]
  norm_num
  positivity

theorem cube_integrable {t : ℝ} (ht : 0 < t) : IntegrableOn cube (Ioi t) := by
  rw [cube_eq]
  exact integrableOn_Ioi_rpow_of_lt (by norm_num) ht

theorem cube_strip {t u : ℝ} (ht : 0 < t) (hu : t ≤ u) :
    ∫ x in Ioo t u, cube x ≤ (u-t) / t^3 := by
  calc
    _ ≤ ∫ _x in Ioo t u, cube t := by
      apply setIntegral_mono_on
      · exact (cube_integrable ht).mono_set Ioo_subset_Ioi_self
      · exact integrableOn_const (by simp)
      · exact measurableSet_Ioo
      · intro x hx
        unfold cube
        gcongr
        exact hx.1.le
    _ = _ := by simp [Real.volume_real_Ioo_of_le hu, cube, div_eq_mul_inv]

def shear (e : Aspect) : (ℝ × ℝ) ≃ₗ[ℝ] ℂ where
  toFun z := ⟨z.1, z.1 - e * z.2⟩
  invFun z := (z.re,(z.re - z.im) / e)
  left_inv z := by ext; rfl; simp [e.pos.ne']
  right_inv z := by apply Complex.ext; rfl; simp [mul_div_cancel₀ _ e.pos.ne']
  map_add' _ _ := by apply Complex.ext; rfl; simp; ring
  map_smul' _ _ := by apply Complex.ext <;> simp; ring

def field (e : Aspect) (r s : Set ℝ) : Set ℂ :=
  (shear e).symm ⁻¹' (r ×ˢ s)

theorem norm_bound (e : Aspect) (z : ℝ × ℝ) (hz : 0 < z.2) :
    1 / ‖shear e z‖ ^ 3 ≤ (2/e)^3 * cube z.2 := by
  have hr : z.1 ≤ ‖shear e z‖ :=
    (le_abs_self _).trans (Complex.abs_re_le_norm (shear e z))
  have hi : -(z.1 - e * z.2) ≤ ‖shear e z‖ :=
    (neg_le_abs _).trans (Complex.abs_im_le_norm (shear e z))
  have := e.pos
  calc
    _ ≤ 1 / (e * z.2 / 2)^3 := by gcongr; linarith
    _ = _ := by simp [cube, div_pow, mul_pow]; ring

theorem measure_bound (e : Aspect) :
    ∃ C > (0:ℝ), ∀ l h : ℝ, l ≤ h → ∀ (s : Set ℝ), MeasurableSet s →
      (∀ x ∈ s, 0 < x) → IntegrableOn cube s →
      (Λ ℂ).real (field e (Ioo l h) s) ≤ C * (h-l) * ∫ x in s, cube x := by
  obtain ⟨a,ha,hc⟩ := chart (volume.prod volume) (shear e)
  have := e.pos
  refine ⟨a * (2/e)^3, by positivity, fun l h hl s hs hp hi => ?_⟩
  have H := hc (field e (Ioo l h) s) (fun _ => 1)
  have heq : shear e ⁻¹' field e (Ioo l h) s = Ioo l h ×ˢ s := by ext; simp [field]
  rw [setIntegral_const, smul_eq_mul, mul_one, heq,
    show Module.finrank ℝ ℂ + 1 = 3 by rw [← (shear e).finrank_eq]; simp] at H
  calc
    _ ≤ a * ∫ z in Ioo l h ×ˢ s, (2/e)^3 * cube z.2 ∂(volume.prod volume) := by
      rw [H]
      apply mul_le_mul_of_nonneg_left _ ha.le
      apply integral_mono_of_nonneg
      · exact Eventually.of_forall fun _ => by simp
      · rw [← Measure.prod_restrict]
        have hc' : IntegrableOn (fun _ => (2/(e:ℝ))^3) (Ioo l h) :=
          integrableOn_const (by simp)
        rw [IntegrableOn] at hi hc'
        exact hc'.mul_prod hi
      · exact ae_restrict_of_forall_mem (measurableSet_Ioo.prod hs)
          fun z hz => norm_bound e z (hp _ hz.2)
    _ = _ := by
      rw [setIntegral_prod_mul (fun _ => (2/(e:ℝ))^3) cube, setIntegral_const,
        Real.volume_real_Ioo_of_le hl, smul_eq_mul]
      ring

variable {ι : Type} [Fintype ι]

def sign (j : Side ι) : ℝ := if j.2 then 1 else -1

def proj (j : Side ι) (ξ : Mom ι) : ℂ :=
  ⟨sign j * rad ξ, sign j * ξ (some j.1)⟩

theorem push (j : Side ι) :
    Measurable (proj j) ∧ Measure.map (proj j) (Λ (Mom ι)) = Λ ℂ := by
  classical
  let v (i : Option ι) : Mom ι := EuclideanSpace.single i (sign j)
  have hv (i) : ‖v i‖ = 1 := by
    simp [v, sign, apply_ite (f := fun x : ℝ => ‖x‖)]
  have ho : ⟪v none, v (some j.1)⟫ = 0 := by
    rw [EuclideanSpace.inner_single_left, PiLp.single_apply]
    simp
  have hp : proj j = fun ξ => Complex.mk ⟪v none, ξ⟫ ⟪v (some j.1), ξ⟫ := by
    funext ξ
    simp [v, proj, rad, EuclideanSpace.inner_single_left]
  rw [hp]
  exact ⟨measurable_inner_pair .., map_Λ_inner_pair (hv _) (hv _) ho⟩

omit [Fintype ι] in
theorem orient (j : Side ι) (e : Aspect) {h : ℝ} (hh : 0 < h) (s : Set ℝ) :
    ∃ l u : ℝ, l ≤ u ∧ u-l = h ∧
      proj j ⁻¹' field e (Ioo l u) s =
      {ξ | rad ξ ∈ Ioo 0 h ∧ (side e j).val ξ ∈ s} := by
  rcases j with ⟨i, _|_⟩
  · refine ⟨-h,0,neg_nonpos.mpr hh.le, by simp, ?_⟩
    ext ξ
    change (-1 * rad ξ ∈ Ioo (-h) 0 ∧
      ((-1) * rad ξ - (-1) * ξ (some i)) / e ∈ s) ↔
      (rad ξ ∈ Ioo 0 h ∧ (-(rad ξ - ξ (some i))) / e ∈ s)
    simp [mem_Ioo, and_comm, sub_eq_add_neg, add_comm]
  · refine ⟨0,h,hh.le, by simp, ?_⟩
    ext ξ
    change (1 * rad ξ ∈ Ioo 0 h ∧
      (1 * rad ξ - 1 * ξ (some i)) / e ∈ s) ↔
      (rad ξ ∈ Ioo 0 h ∧ (rad ξ - ξ (some i)) / e ∈ s)
    simp

/-- Generic side-fee estimate by integrating cube on s. -/
theorem sideways (e : Aspect) :
    ∃ C > (0:ℝ), ∀ (j : Side ι) (P : Plot ι)
      (a k h t : ℝ) (s : Set ℝ), 0 < a → 0 < h → k ≤ h → 0 < t →
      MeasurableSet s → s ⊆ Ioi t →
      (∀ ξ ∈ P.inside, rad ξ < h ∧ (side e j).val ξ ∈ s) →
      P.fee (Λ (Mom ι)) a k ≤ C * h^2 * ∫ x in s, cube x := by
  obtain ⟨C,hC,h⟩ := measure_bound e
  refine ⟨2*C, by positivity, ?_⟩
  intro j P a k H t s ha hh hk ht hs ht' hw
  obtain ⟨l,u,hlu,heq,hor⟩ := orient j e hh s
  have hF : MeasurableSet (field e (Ioo l u) s) :=
    (measurableSet_Ioo.prod hs).preimage
      (shear e).symm.toContinuousLinearEquiv.continuous.measurable
  have hfin : Λ ℂ (field e (Ioo l u) s) < ⊤ := by
    apply Λ_lt_top
    let f := (shear e).symm
    have hc : IsClosed {z | t ≤ (f z).2} :=
      isClosed_le continuous_const f.toContinuousLinearEquiv.continuous.snd
    intro hz
    have hs' : field e (Ioo l u) s ⊆ {z | t ≤ (f z).2} :=
      fun z h => show t ≤ (f z).2 from le_of_lt (ht' h.2)
    have : t ≤ (f 0).2 := closure_minimal hs' hc hz
    simp [ht.not_ge] at this
  have hμ : Λ (Mom ι) (proj j ⁻¹' field e (Ioo l u) s) = Λ ℂ (field e (Ioo l u) s) := by
    rw [← Measure.map_apply (push j).1 hF, (push j).2]
  calc
    _ ≤ 2 * H * (Λ (Mom ι)).real (proj j ⁻¹' field e (Ioo l u) s) := by
      apply fee_bound _ _ hh hk _ (hF.preimage (push j).1) (hμ.trans_lt hfin)
      · rw [hor]
        exact fun _ hx => hx.1
      · rw [hor]
        intro ξ hξ
        obtain ⟨hr,hx⟩ := hw ξ hξ.2
        exact ⟨⟨ha.trans hξ.1,hr⟩,hx⟩
    _ ≤ 2 * H * (C * (u-l) * ∫ x in s, cube x) := by
      rw [measureReal_def, hμ]
      exact mul_le_mul_of_nonneg_left
        (h l u hlu s hs (fun _ hx => ht.trans (ht' hx)) ((cube_integrable ht).mono_set ht'))
        (by positivity)
    _ = _ := by rw [heq]; ring

theorem temperate (e : Aspect) : ∃ C, Temperate (Λ (Mom ι)) e C := by
  obtain ⟨C,hC,h⟩ := sideways (ι := ι) e
  refine ⟨C,hC,?_,?_⟩
  · intro j P a k H t ha hh hk ht hw
    refine (h j P a k H t (Ioi t) ha hh hk ht measurableSet_Ioi Subset.rfl hw).trans ?_
    rw [div_eq_mul_one_div (C * H ^ 2)]
    exact mul_le_mul_of_nonneg_left (cube_tail ht) (by positivity)
  · intro j P a k H t u ha hh hk ht hu hw
    refine (h j P a k H t (Ioo t u) ha hh hk ht measurableSet_Ioo
      Ioo_subset_Ioi_self hw).trans ?_
    rw [mul_div_assoc (C * H ^ 2)]
    exact mul_le_mul_of_nonneg_left (cube_strip ht hu) (by positivity)

end Sideways

theorem climate {ι : Type} [Fintype ι] [Nonempty ι] : Climate (Λ (Mom ι)) :=
  ⟨Sideways.temperate, scaling, zoom⟩

end Season
end OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE
