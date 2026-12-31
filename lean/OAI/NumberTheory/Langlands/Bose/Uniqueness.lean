module

public import OAI.NumberTheory.Langlands.Bose.Tail
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Call uniqueness on the punctured space by Fourier transform -/

noncomputable section
namespace OAI.NumberTheory.Langlands.Bose

open _root_.MeasureTheory Filter Topology Set
open scoped ENNReal RealInnerProductSpace
open Complex

private def jet (x : ℝ) : ℂ := exp (x * I) - 1 - x * I
private def w (x : ℝ) : ℝ := 2 * (1 - Real.cos x)

private theorem jet_bound (x : ℝ) : ‖jet x‖ ≤ 3 * x^2 := by
  have h : ‖(x : ℂ)*I‖ = |x| := by simp
  rcases le_or_gt |x| 1 with hx|hx
  · apply (norm_exp_sub_one_sub_id_le (h.trans_le hx)).trans
    rw [h, sq_abs]
    nlinarith
  unfold jet
  calc
    _ ≤ ‖exp (x*I)‖ + ‖(1:ℂ)‖ + ‖(x:ℂ)*I‖ := (norm_sub_le ..).trans
      (add_le_add_left (norm_sub_le ..) _)
    _ ≤ _ := by
      rw [h, norm_exp_ofReal_mul_I, norm_one]
      nlinarith [sq_abs x]

private theorem w_nonneg (x) : 0 ≤ w x :=
  mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.cos_le_one x))

private theorem w_le (x) : w x ≤ x^2 := by
  unfold w
  linarith [Real.one_sub_sq_div_two_le_cos (x := x)]

private theorem diff (x y : ℝ) :
    w y * exp (x * I) = 2 * jet x - jet (x+y) - jet (x-y) := by
  unfold w jet
  push_cast
  rw [mul_sub, two_cos, sub_eq_add_neg (x : ℂ), add_mul, add_mul, exp_add, exp_add]
  ring

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]

private def weight (v z : E) := ENNReal.ofReal (w ⟪v, z⟫)
private theorem wm (v : E) : Measurable (weight v) := by unfold weight w; fun_prop

private abbrev Moments (μ : Measure E) := ∀ v, Integrable (fun z => ⟪v, z⟫ ^ 2) μ

variable {μ ν : Measure E}

omit [BorelSpace E] in
private theorem finite (hm : Moments μ) (v : E) :
    IsFiniteMeasure (μ.withDensity (weight v)) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have h : ∫⁻ z, ENNReal.ofReal (⟪v, z⟫ ^ 2) ∂μ < ∞ := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hm v)
      (ae_of_all _ fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_lt_top
  exact lt_of_le_of_lt (lintegral_mono fun _ => ENNReal.ofReal_le_ofReal (w_le _)) h

private theorem ijet (hm : Moments μ) (v : E) :
    Integrable (fun z => jet ⟪v, z⟫) μ :=
  ((hm v).const_mul 3).mono' (by unfold jet; fun_prop) (ae_of_all _ fun _ => jet_bound _)

private def χ (μ : Measure E) (v) := ∫ z, jet ⟪v, z⟫ ∂μ

private theorem char (hm : Moments μ) (v t : E) :
    charFun (μ.withDensity (weight v)) t =
      2 * χ μ t - χ μ (t+v) - χ μ (t-v) := by
  rw [charFun_apply, integral_withDensity_eq_integral_toReal_smul (wm v)
    (by unfold weight; simp), χ, χ, χ, ← integral_const_mul,
    ← integral_sub ((ijet hm t).const_mul 2) (ijet hm (t+v)),
    ← integral_sub (by exact ((ijet hm t).const_mul 2).sub (ijet hm (t+v))) (ijet hm (t-v))]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  rw [weight, ENNReal.toReal_ofReal (w_nonneg _), real_smul,
    real_inner_comm t z, diff, inner_add_left, inner_sub_left]

private theorem recover (μ : Measure E) (v : E) :
    (((μ.withDensity (weight v)).restrict (Function.support (weight v))).withDensity
      (fun z => (weight v z)⁻¹)) = μ.restrict (Function.support (weight v)) := by
  have hm := measurableSet_support (wm v)
  rw [restrict_withDensity hm]
  exact withDensity_inv_same (wm v) (ae_restrict_mem hm)
    (ae_of_all _ fun _ => ENNReal.ofReal_ne_top)

open TopologicalSpace

omit [MeasurableSpace E] [BorelSpace E] in
private theorem cover [SeparableSpace E] :
    ({0} : Set E)ᶜ = ⋃ n, Function.support (weight (denseSeq E n)) := by
  ext z
  rw [mem_iUnion, mem_compl_iff, mem_singleton_iff]
  constructor
  · intro hz
    let V := {v : E | weight v z ≠ 0}
    have ho : IsOpen V := isOpen_ne_fun (ENNReal.continuous_ofReal.comp
      (show Continuous (fun v => w ⟪v, z⟫) by unfold w; fun_prop)) continuous_const
    refine (denseRange_denseSeq E).exists_mem_open ho ⟨(Real.pi/‖z‖^2) • z, ?_⟩
    change ENNReal.ofReal (w _) ≠ 0
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ (by positivity),
      w, Real.cos_pi]
    norm_num
  · rintro ⟨n, hn⟩ rfl
    exact hn (by simp [weight, w])

/-- Identification of measures off zero from calls if one has second moments. -/
public theorem Hits.unique [FiniteDimensional ℝ E] {P}
    (h : Hits μ P) (k : Hits ν P)
    (moments : ∀ v : E, Integrable (fun z => ⟪v, z⟫ ^ 2) ν) :
    μ.restrict {0}ᶜ = ν.restrict {0}ᶜ := by
  have hm : Moments μ := by
    intro v
    refine ⟨by fun_prop, ?_⟩
    change (∫⁻ z, ‖⟪v, z⟫ ^ 2‖ₑ ∂μ) < ∞
    rw [h.lintegral k (w := v) (f := fun x => ‖x ^ 2‖ₑ) rfl rfl (by fun_prop) (by simp)]
    exact (moments v).2
  have eq : χ μ = χ ν := funext fun v =>
    h.integral_proj k rfl rfl (by unfold jet; fun_prop) (by simp [jet])
  rw [cover, Measure.restrict_iUnion_congr]
  suffices ∀ v : E, μ.withDensity (weight v) = ν.withDensity (weight v) by
    intro n
    rw [← recover μ, ← recover ν, this]
  intro v
  have := finite hm v
  have := finite moments v
  apply Measure.ext_of_charFun
  ext t
  rw [char hm, char moments, eq]

end OAI.NumberTheory.Langlands.Bose
