module

public import OAI.ArithmeticGeometry.Langlands.ArchKernel.Sheets
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Logarithmic mass estimate for the singular sheet
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.ArchKernel

open MeasureTheory.Langlands NumberTheory.Langlands

open _root_.MeasureTheory Set
open scoped ENNReal

private def primitive (x : ℝ) := 2 * Real.log (1 - Real.exp (-x / 2))

private def majorant (x : ℝ) := Real.exp (-x / 2) / (1 - Real.exp (-x / 2))

variable {x δ : ℝ}

private lemma den_pos (hx : 0 < x) : 0 < 1 - Real.exp (-x / 2) :=
  sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))

private lemma deriv_primitive (hx : 0 < x) :
    HasDerivAt primitive (majorant x) x := by
  convert ((((hasDerivAt_id' x).neg.div_const 2).exp.const_sub 1).log
    (den_pos hx).ne').const_mul 2 using 1
  all_goals try rfl
  simp [majorant]; ring

private lemma primitive_nonpos (hx : 0 < x) : primitive x ≤ 0 := by
  exact mul_nonpos_of_nonneg_of_nonpos (by norm_num)
    (Real.log_nonpos (den_pos hx).le (sub_le_self _ (Real.exp_pos _).le))

private lemma neg_primitive_le (h : 0 < δ) (h' : δ ≤ 1) :
    -primitive δ ≤ 4 * Real.log (2 / δ) := by
  have hden : δ / 4 ≤ 1 - Real.exp (-δ / 2) := by
    rw [neg_div, Real.exp_neg, le_sub_comm, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
    nlinarith [Real.add_one_le_exp (δ / 2)]
  have hl := Real.log_le_log (by positivity) hden
  unfold primitive
  rw [Real.log_div (by norm_num) h.ne']
  rw [Real.log_div h.ne' (by norm_num), show (4 : ℝ) = 2*2 by norm_num,
      Real.log_mul (by norm_num) (by norm_num)] at hl
  linarith [Real.log_nonpos h.le h']

private lemma majorant_tail (h : 0 < δ) (h' : δ ≤ 1) :
    (∫⁻ x in Ioi δ, ENNReal.ofReal (majorant x)) ≤
      ENNReal.ofReal (4 * Real.log (2 / δ)) := by
  have he : Ioi δ = ⋃ n : ℕ, Ioc δ (δ + n) := by
    ext x
    simp only [mem_Ioi, mem_iUnion, mem_Ioc]
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_gt (x - δ)
      exact ⟨n, hx, by linarith⟩
    · rintro ⟨n, hx, _⟩; exact hx
  have hm : Monotone (fun n : ℕ => Ioc δ (δ + n)) := by
    intro i j hij; apply Ioc_subset_Ioc_right; gcongr
  rw [← withDensity_apply _ measurableSet_Ioi, he, hm.measure_iUnion]
  refine iSup_le fun n => ?_
  rw [withDensity_apply _ measurableSet_Ioc]
  let b : ℝ := δ + n
  have hb : δ ≤ b := by simp [b]
  have hc : ContinuousOn majorant (Icc δ b) := by
    unfold majorant
    fun_prop (disch := first
      | exact fun _ _ => two_ne_zero
      | exact fun _ hx => (den_pos (h.trans_le hx.1)).ne')
  have hp : ∀ᵐ x ∂volume.restrict (Ioc δ b), 0 ≤ majorant x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact div_nonneg (Real.exp_pos _).le (den_pos (h.trans hx.1)).le
  have hi := hc.intervalIntegrable_of_Icc hb (μ := volume)
  have hd : ∀ x ∈ uIcc δ b, HasDerivAt primitive (majorant x) x := by
    rw [uIcc_of_le hb]
    exact fun x hx => deriv_primitive (h.trans_le hx.1)
  rw [← ofReal_integral_eq_lintegral_ofReal hi.1 hp, ← intervalIntegral.integral_of_le hb,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  exact ENNReal.ofReal_le_ofReal
    (by linarith [primitive_nonpos (h.trans_le hb), neg_primitive_le h h'])

local notation "Z" => TimeGroup Circle

private lemma radial_tail {μ : Measure Z} {f : ℝ → ℝ}
    (ht : μ.map (fun z ↦ z.1.toAdd) = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hi : MeasurePreserving (·⁻¹) μ μ) (hf : ∀ x, 0 < x → f x ≤ majorant x)
    (h : 0 < δ) (h' : δ ≤ 1) :
    μ {z | δ < |z.1.toAdd|} ≤ ENNReal.ofReal (8 * Real.log (2 / δ)) := by
  let s : Set Z := (fun z ↦ z.1.toAdd) ⁻¹' Ioi δ
  have hm : Measurable (fun z : Z ↦ z.1.toAdd) := continuous_fst.toAdd.measurable
  have hp : μ s ≤ ENNReal.ofReal (4 * Real.log (2 / δ)) := by
    unfold s
    rw [← Measure.map_apply hm measurableSet_Ioi, ht, withDensity_apply _ measurableSet_Ioi]
    refine le_trans (lintegral_mono_ae ?_) (majorant_tail h h')
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact ENNReal.ofReal_le_ofReal (hf x (h.trans hx))
  have he : {z : Z | δ < |z.1.toAdd|} = s ∪ (·⁻¹) ⁻¹' s := by
    ext z; simp [lt_abs, s]
  rw [he]
  apply (measure_union_le _ _).trans
  rw [← Measure.map_apply hi.measurable (hm measurableSet_Ioi), hi.map_eq]
  have hl : 0 ≤ 4 * Real.log (2 / δ) := by
    apply mul_nonneg (by norm_num)
    exact Real.log_nonneg ((le_div_iff₀ h).mpr (by linarith))
  apply (add_le_add hp hp).trans
  rw [← ENNReal.ofReal_add hl hl]
  exact le_of_eq (by congr 1; ring)

lemma plus_time_tail (h : 0 < δ) (h' : δ ≤ 1) :
    plus {z | δ < |z.1.toAdd|} ≤ ENNReal.ofReal (8 * Real.log (2 / δ)) := by
  refine radial_tail plus_map_time (preserving_plus (Measure.measurePreserving_inv _) (by simp)
    (fun _ ↦ Or.inr rfl)) ?_ h h'
  intro x hx
  rw [plusRadial, abs_of_pos hx, majorant]
  gcongr
  · exact den_pos hx
  · linarith

lemma minus_time_tail (h : 0 < δ) (h' : δ ≤ 1) :
    minus {z | δ < |z.1.toAdd|} ≤ ENNReal.ofReal (8 * Real.log (2 / δ)) := by
  refine radial_tail minus_map_time (preserving_minus (Measure.measurePreserving_inv _) (by simp))
    ?_ h h'
  intro x hx
  rw [minusDensity, majorant]
  gcongr
  · exact den_pos hx
  · linarith [Real.exp_pos (-x / 2), Real.exp_pos (-x)]

private def box (δ : ℝ) : Set Z := {z | |z.1.toAdd| ≤ δ}

private lemma kappa_box : (TimeGroup.kappa Circle) (box δ) = ENNReal.ofReal (2 * δ) := by
  change (volume.prod (haarProb Circle)) {z : ℝ × Circle | |z.1| ≤ δ} = _
  have he : {z : ℝ × Circle | |z.1| ≤ δ} = Icc (-δ) δ ×ˢ univ := by
    ext z; simp [abs_le]
  rw [he, Measure.prod_prod, measure_univ, mul_one, Real.volume_Icc, sub_neg_eq_add, two_mul]

private lemma sheet_le {s : Set Z} (hs : MeasurableSet s) (he : s ⊆ box δ)
    {f : Z → ℝ} {c : ℝ} (hf : ∀ z ∈ s, f z ≤ c) (hc : 0 ≤ c) :
    ((TimeGroup.kappa Circle).withDensity (fun z ↦ ENNReal.ofReal (f z))) s ≤
      ENNReal.ofReal (c * (2 * δ)) := by
  rw [withDensity_apply _ hs, ENNReal.ofReal_mul hc, ← kappa_box]
  apply le_trans _ (mul_le_mul_right (measure_mono he) _)
  rw [← setLIntegral_const s]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem hs] with z hz
  exact ENNReal.ofReal_le_ofReal (hf z hz)

lemma minusDensity_le (x : ℝ) : minusDensity x ≤ 1 := by
  rw [← minusDensity_abs, minusDensity, div_le_one (by positivity)]
  exact (Real.exp_le_one_iff.mpr (by linarith [abs_nonneg x])).trans
    (le_add_of_nonneg_right (Real.exp_pos _).le)

instance : IsFiniteMeasure minus := by
  constructor
  rw [← union_compl_self (box 1)]
  apply lt_of_le_of_lt (measure_union_le _ _)
  rw [ENNReal.add_lt_top]
  constructor
  · apply lt_of_le_of_lt (sheet_le _ (Subset.refl _) (fun _ _ ↦ minusDensity_le _) zero_le_one)
      ENNReal.ofReal_lt_top
    exact (isClosed_le continuous_fst.toAdd.abs continuous_const).measurableSet
  · rw [show (box 1)ᶜ = {z | 1 < |z.1.toAdd|} by ext; simp [box]]
    exact (minus_time_tail zero_lt_one le_rfl).trans_lt ENNReal.ofReal_lt_top

lemma plusDensity_le {u : Circle} (x : ℝ) (h : 0 < δ) (hu : δ ≤ dist u 1) :
    plusDensity x u ≤ 4 / δ^2 := by
  rw [← plusDensity_abs]
  let r := Real.exp (-|x| / 2)
  have hr : 0 < r := Real.exp_pos _
  have hr' : r ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [abs_nonneg x])
  have hl : δ ≤ ‖1 - r * (u : ℂ)‖ + (1 - r) := by
    calc
      δ ≤ dist (1 : ℂ) (u : ℂ) := by rw [dist_comm]; exact hu
      _ ≤ _ := (dist_triangle _ (r * (u : ℂ)) _).trans (by
        rw [dist_comm _ (u : ℂ), dist_eq_norm, dist_eq_norm, ← one_sub_mul, norm_mul,
          Circle.norm_coe, mul_one, ← Complex.ofReal_one, ← Complex.ofReal_sub,
          Complex.norm_real, Real.norm_of_nonneg (by linarith)])
  have hl' : 1 - r ≤ ‖1 - r * (u : ℂ)‖ := by
    simpa [abs_of_pos hr] using norm_sub_norm_le (1 : ℂ) (r * (u : ℂ))
  change r / _ ≤ _
  rw [show (4 / δ^2) = 1 / (δ / 2)^2 by rw [div_pow]; field_simp; ring]
  gcongr; linarith

/-- Mass outside a small closed box. Use the radial bound outside the even thinner
time strip of width `δ²`; within that strip and off the box use an elementary
pointwise density bound costing `4/δ²`. -/
lemma plus_tail :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      plus {z | |z.1.toAdd| ≤ δ ∧ dist z.2 1 ≤ δ}ᶜ ≤ ENNReal.ofReal (C * Real.log (2 / δ)) := by
  refine ⟨16 + 8 / Real.log 2, by positivity, fun δ h h' ↦ ?_⟩
  let s : Set Z := box (δ^2) ∩ {z | δ ≤ dist z.2 1}
  have hd : δ^2 ≤ δ := by nlinarith
  have hm : MeasurableSet s :=
    ((isClosed_le continuous_fst.toAdd.abs continuous_const).inter
      (isClosed_le continuous_const (continuous_snd.dist continuous_const))).measurableSet
  have hs : plus s ≤ ENNReal.ofReal 8 := by
    have he : plus s ≤ ENNReal.ofReal ((4/δ^2) * (2 * δ^2)) := sheet_le hm
      inter_subset_left (fun _ hx ↦ plusDensity_le _ h hx.2) (by positivity)
    rwa [show (4/δ^2) * (2 * δ^2) = 8 by field_simp; ring] at he
  have he : {z : Z | |z.1.toAdd| ≤ δ ∧ dist z.2 1 ≤ δ}ᶜ ⊆
      {z | δ^2 < |z.1.toAdd|} ∪ s := by
    intro z hz
    by_cases hh : |z.1.toAdd| ≤ δ^2
    · exact Or.inr ⟨hh, le_of_not_ge (fun hn ↦ hz ⟨hh.trans hd, hn⟩)⟩
    · exact Or.inl (lt_of_not_ge hh)
  apply (measure_mono he).trans
  apply (measure_union_le _ _).trans
  apply (add_le_add (plus_time_tail (by positivity) (hd.trans h')) hs).trans
  rw [add_mul]
  have hl : Real.log 2 ≤ Real.log (2 / δ) :=
    Real.log_le_log (by norm_num) ((le_div_iff₀ h).mpr (by linarith))
  have hn : 0 < Real.log (2 / δ) := lt_of_lt_of_le (by positivity) hl
  rw [ENNReal.ofReal_add (by positivity) (by positivity)]
  apply add_le_add <;> apply ENNReal.ofReal_le_ofReal
  · rw [Real.log_div (by norm_num) (by positivity), Real.log_div (by norm_num) h.ne',
      Real.log_pow]
    norm_num
    linarith [Real.log_pos (by norm_num : (1:ℝ) < 2)]
  · rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith

end OAI.ArithmeticGeometry.Langlands.ArchKernel
