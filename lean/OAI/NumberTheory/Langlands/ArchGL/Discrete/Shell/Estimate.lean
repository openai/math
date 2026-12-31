module

public import OAI.NumberTheory.Langlands.ArchGL.Discrete.Shell.Size
public import OAI.NumberTheory.Langlands.ArchGL.Discrete.Rep
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Discrete coefficient estimates
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArchGL.Discrete.Shell

open Set _root_.MeasureTheory Filter

variable (μ : Measure Shell) [μ.IsHaarMeasure]

/-- Volume estimate via contraction. -/
lemma integrable_inv_cube : Integrable (fun g => (size g ^ 3)⁻¹) μ := by
  let S (r : ℝ) := {g | size g ≤ r}
  have ms (r) : MeasurableSet (S r) := (compact_le r).measurableSet
  let f (g) := (size g ^ 3)⁻¹
  have fn (g) : 0 ≤ f g := inv_nonneg.mpr (pow_nonneg (size_pos g).le _)
  have hi (r) : IntegrableOn f (S r) μ :=
    ((continuous_size.pow 3).inv₀ (fun g => pow_ne_zero _ (size_pos g).ne')).continuousOn
      |>.integrableOn_compact (compact_le _)
  let u (r) := (S r).indicator f
  have ui (r) : Integrable (u r) μ := (hi r).integrable_indicator (ms r)
  have un (r g) : 0 ≤ u r g := indicator_nonneg (fun x _ => fn x) g
  have hc : AECover μ atTop S :=
    ⟨.of_forall fun g => eventually_ge_atTop (size g), ms⟩
  refine hc.integrable_of_integral_bounded_of_nonneg_ae
    ((∫ g, u 100 g ∂μ) / (1 - 40002 / 50 ^ 3)) hi (.of_forall fn) (.of_forall fun r => ?_)
  rw [← integral_indicator (ms r), le_div_iff₀ (by norm_num : (0:ℝ) < 1 - 40002 / 50 ^ 3)]
  obtain ⟨ι,_,hcard,c,hc'⟩ := contract
  have pt (g : Shell) : u r g ≤ u 100 g + (∑ i, u r (c i * g)) / 50^3 := by
    have nn : 0 ≤ (∑ i, u r (c i * g)) / 50^3 :=
      div_nonneg (Finset.sum_nonneg fun _ _ => un _ _) (by norm_num)
    conv_lhs => dsimp [u]
    by_cases hx : g ∈ S r
    · rw [indicator_of_mem hx]
      by_cases hy : g ∈ S 100
      · exact (indicator_of_mem hy f).ge.trans (le_add_of_nonneg_right nn)
      refine le_add_of_nonneg_of_le (un _ _) ?_
      obtain ⟨i,hg⟩ := hc' g (le_of_not_ge hy)
      have hg' : c i * g ∈ S r :=
        hg.trans ((div_le_self (size_pos g).le (by norm_num)).trans hx)
      calc
        f g ≤ u r (c i * g) / 50^3 := by
          dsimp [u, f]
          rw [indicator_of_mem hg', ← inv_mul_eq_div, ← mul_inv, ← mul_pow]
          have := size_pos (c i * g)
          gcongr; linarith
        _ ≤ _ := by
          gcongr
          exact Finset.single_le_sum (fun j _ => un r (c j * g)) (Finset.mem_univ i)
    · exact (indicator_of_notMem hx f).le.trans (add_nonneg (un _ _) nn)
  have him (i) := (ui r).comp_mul_left (c i)
  have his := (integrable_finsetSum Finset.univ (fun i _ => him i)).div_const ((50:ℝ)^3)
  have h := integral_mono (ui r) ((ui 100).add his) pt
  simp only [Pi.add_apply] at h
  rw [integral_add (ui 100) his, integral_div, integral_finsetSum _ (fun i _ => him i)] at h
  simp only [integral_mul_left_eq_self, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul,
    Nat.cast_ofNat] at h
  change (∫ g, u r g ∂μ) * _ ≤ _
  linarith

lemma bound (m : ℕ) (g : Shell) :
    ‖discreteCoeff m g‖ ≤ (2 / size g) ^ m := by
  have hp := size_pos g
  rw [discreteCoeff_eq, norm_pow]
  gcongr
  have he : |D g| = 1 := det g
  rcases le_total (D g) 0 with hd | hd
  · rw [Real.sqrt_eq_zero_of_nonpos hd, Complex.ofReal_zero, mul_zero, zero_div, norm_zero]
    positivity
  rw [abs_of_nonneg hd] at he
  rw [he, Real.sqrt_one, Complex.ofReal_one, mul_one, norm_div, Complex.norm_ofNat]
  gcongr
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [size_sq, ← Complex.normSq_eq_norm_sq, normSq_num_add_den, he, add_assoc (_^2+_^2)]
  change _ ≤ row g 0 + row g 1 + _
  exact max_le (by linarith [row_nonneg g 1]) (by linarith [row_nonneg g 0])

lemma integrable {m : ℕ} (hm : 3 ≤ m) :
    Integrable (fun g : Shell => discreteCoeff m g) μ := by
  apply ((integrable_inv_cube μ).const_mul ((2:ℝ)^m)).mono'
    ((continuous_coeff m).comp continuous_subtype_val).aestronglyMeasurable
  refine .of_forall fun g => (bound m g).trans ?_
  rw [div_pow, ← div_eq_mul_inv]
  have := size_pos g
  gcongr
  exact one_le_size g

lemma memLp {m : ℕ} (hm : 2 ≤ m) :
    MemLp (fun g : Shell => discreteCoeff m g) 2 μ := by
  rw [memLp_two_iff_integrable_sq_norm]
  · simpa only [discreteCoeff, pow_mul, norm_pow] using
      (integrable μ (show 3 ≤ m*2 by omega)).norm
  · exact ((continuous_coeff m).comp continuous_subtype_val).aestronglyMeasurable

end OAI.NumberTheory.Langlands.ArchGL.Discrete.Shell
