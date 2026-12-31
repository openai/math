module

public import OAI.NumberTheory.Langlands.LocalWeil.WeilFacts

/-!
# Disintegration in the time coordinate
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.ArchKernel

open MeasureTheory.Langlands NumberTheory.Langlands

open Set _root_.MeasureTheory LocalWeil TimeGroup
open scoped ENNReal

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]

local notation "σ" => haarProb Circle

/-- Combine the two angular integrals on sheet functions at a given time.
At a complex place only the first sheet matters. -/
def mix (d : ℕ) (x : ℝ) (a b : Circle → ℂ) : ℂ :=
  let p := ∫ u, plusDensity x u * a u ∂σ
  let q := ∫ u, minusDensity x * b u ∂σ
  if d = 1 then (p + q) / 2 else p

/-- Density of the arch law weighted by `f`, pushed to the time line. -/
def radialValue (f : LocalWeil K → ℂ) (x : ℝ) : ℂ :=
  mix (absDegree K) x (fun u => f (sheet K (.ofAdd x, u))) (fun u => f (sheetJ K (.ofAdd x, u)))

omit [IsArch K] in
private lemma sheetIntegral
    {p : TimeGroup Circle → ℝ} (hp : Measurable p) (hn : ∀ z, 0 ≤ p z)
    {μ} (hμ : μ = (kappa Circle).withDensity (fun z => ENNReal.ofReal (p z)))
    {g : TimeGroup Circle → LocalWeil K} (hg : Measurable g)
    {f : LocalWeil K → ℂ} (h : Integrable f (μ.map g)) :
    let v (x : ℝ) := ∫ u, p (.ofAdd x, u) * f (g (.ofAdd x, u)) ∂σ
    Integrable v ∧ ∫ w, f w ∂μ.map g = ∫ x, v x := by
  subst μ
  have hi := h.comp_measurable hg
  dsimp only
  rw [integral_map hg.aemeasurable h.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hp.ennreal_ofReal (by simp)]
  rw [integrable_withDensity_iff_integrable_smul' hp.ennreal_ofReal (by simp)] at hi
  simp only [ENNReal.toReal_ofReal (hn _), Complex.real_smul, kappa, Function.comp_def] at hi ⊢
  exact ⟨hi.integral_prod_left, integral_prod _ hi⟩

lemma disintegrate {f : LocalWeil K → ℂ} (h : Integrable f (archLaw K)) :
    Integrable (radialValue f) ∧ ∫ w, f w ∂archLaw K = ∫ x, radialValue f x := by
  have hp := sheetIntegral
    (measurable_plusDensity continuous_fst.toAdd.measurable measurable_snd)
    (fun _ => plusDensity_nonneg _ _) (μ := plus) rfl (measurable_sheet K) (f := f)
  have hm := sheetIntegral ((continuous_minusDensity.comp continuous_fst.toAdd).measurable)
    (fun _ => (minusDensity_pos _).le) (μ := minus) rfl
    (continuous_sheetJ K).measurable (f := f)
  unfold archLaw at h ⊢
  unfold radialValue mix
  dsimp only
  split
  · next hK =>
    simp only [hK, ite_true] at h
    rw [integrable_smul_measure (by simp) (by simp), integrable_add_measure] at h
    rcases hp h.1 with ⟨hp, ep⟩
    rcases hm h.2 with ⟨hm, em⟩
    refine ⟨(hp.add hm).div_const _, ?_⟩
    simp only [Function.comp_def, toAdd_ofAdd] at hp hm ep em
    rw [integral_div, integral_add hp hm, integral_smul_measure, integral_add_measure h.1 h.2,
      ep, em]
    simp [div_eq_mul_inv, mul_comm, Complex.real_smul, ← mul_add]
  · next hK => exact hp (by simpa only [ite_eq_right hK] using h)

lemma mix_mul (d x a b) (c : ℂ) :
    mix d x (fun u => a u * c) (fun u => b u * c) = mix d x a b * c := by
  simp only [mix, ← mul_assoc, integral_mul_const]
  split <;> ring

lemma radialValue_mul (f : LocalWeil K → ℂ) (h : ℝ → ℂ) (x) :
    radialValue (fun w => f w * h (clock K w)) x = radialValue f x * h x := by
  simp [radialValue, clock, mix_mul]

lemma mix_add (d : ℕ) {x : ℝ} (hx : x ≠ 0)
    {a b c e : Circle → ℂ}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) (he : Continuous e) :
    mix d x (fun u => a u + c u) (fun u => b u + e u) = mix d x a b + mix d x c e := by
  have hp : Continuous (fun u => (plusDensity x u : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_plusDensity hx)
  have hi : ∀ {f : Circle → ℂ}, Continuous f → Integrable f σ :=
    fun hf => hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp only [mix, mul_add]
  rw [integral_add, integral_add]
  · split <;> ring
  all_goals apply hi; fun_prop

lemma integral_cut {s : Set ℝ} (hs : MeasurableSet s) (f : LocalWeil K → ℂ) (h : ℝ → ℂ)
    (hi : IntegrableOn (fun w => h (clock K w) * f w) (clock K ⁻¹' s) (archLaw K)) :
    (∫ w in clock K ⁻¹' s, h (clock K w) * f w ∂archLaw K) =
      ∫ x in s, radialValue f x * h x := by
  have hm := (continuous_clock K).measurable hs
  have he : (clock K ⁻¹' s).indicator (fun w => h (clock K w) * f w) =
      (fun w => f w * s.indicator h (clock K w)) := by
    ext w : 1
    by_cases hw : clock K w ∈ s <;> simp [hw, mul_comm]
  rw [← integral_indicator hm, (disintegrate (hi.integrable_indicator hm)).2, he,
      ← integral_indicator hs]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  rw [radialValue_mul]
  by_cases hx : x ∈ s <;> simp [hx]

end OAI.ArithmeticGeometry.Langlands.ArchKernel
