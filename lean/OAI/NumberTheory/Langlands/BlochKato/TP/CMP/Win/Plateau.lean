module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Fan
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Smooth plateau windows
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Win

open Real MeasureTheory
noncomputable section

variable {δ : ℝ}

private lemma ramp_pos (a b H : ℝ) (hp : 0 < δ) (t)
    (h : 0 < max H 0 * (smoothTransition ((t - a) / δ + 1) *
      smoothTransition ((b - t) / δ + 1))) :
    a-δ < t ∧ t < b+δ := by
  have h₁ : 0 < (t-a) / δ + 1 := by
    by_contra! hn
    simp [smoothTransition.zero_of_nonpos hn] at h
  have h₂ : 0 < (b-t) / δ + 1 := by
    by_contra! hn
    simp [smoothTransition.zero_of_nonpos hn] at h
  rw [← sub_lt_iff_lt_add, lt_div_iff₀ hp] at h₁ h₂
  constructor <;> linarith

/-- Plateau of height H (clipped below at zero), fading over width δ. -/
def plateau (a b H : ℝ) (hp : 0 < δ) : Win where
  f t := max H 0 * (smoothTransition ((t - a) / δ + 1) *
    smoothTransition ((b - t) / δ + 1))
  nonneg _ := mul_nonneg (le_max_right ..)
    (mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _))
  smooth := contDiff_const.mul <|
    (smoothTransition.contDiff.comp (by fun_prop)).mul (smoothTransition.contDiff.comp (by fun_prop))
  compact := by
    apply HasCompactSupport.of_support_subset_isCompact
      (K := Set.Icc (a-δ) (b+δ)) isCompact_Icc
    intro t ht
    exact Set.Ioo_subset_Icc_self <| ramp_pos a b H hp t <|
      lt_of_le_of_ne (mul_nonneg (le_max_right ..) (mul_nonneg
        (smoothTransition.nonneg _) (smoothTransition.nonneg _))) (Ne.symm ht)

variable {a b H : ℝ}

lemma plateau_pos {hp : 0 < δ} {t} (h : 0 < plateau a b H hp t) :
    a-δ < t ∧ t < b+δ :=
  ramp_pos _ _ _ hp t h

lemma plateau_eq (hp : 0 < δ) (hH : 0 ≤ H) {t} (l : a ≤ t) (r : t ≤ b) :
    plateau a b H hp t = H := by
  have left : 1 ≤ (t - a) / δ + 1 := le_add_of_nonneg_left
    (div_nonneg (sub_nonneg.mpr l) hp.le)
  have right : 1 ≤ (b - t) / δ + 1 := le_add_of_nonneg_left
    (div_nonneg (sub_nonneg.mpr r) hp.le)
  simp [plateau, max_eq_left hH, smoothTransition.one_of_one_le left,
    smoothTransition.one_of_one_le right]

lemma plateau_le (hp : 0 < δ) (hH : 0 ≤ H) (t) :
    plateau a b H hp t ≤ H := by
  simp only [plateau, max_eq_left hH]
  apply mul_le_of_le_one_right hH
  exact (mul_le_of_le_one_left (smoothTransition.nonneg _) (smoothTransition.le_one _)).trans (smoothTransition.le_one _)

lemma short_plateau {h : ℝ} (hp : 0 < δ) (lt : (b+δ) - (a-δ) < h) :
    (plateau a b H hp).Short h :=
  ⟨_, _, lt, fun _ ht ↦ Set.Ioo_subset_Icc_self (plateau_pos ht)⟩

lemma plateau_mono {a' b' H'} (hp : 0 < δ) (l : a' ≤ a) (r : b ≤ b') (height : H ≤ H') :
    plateau a b H hp ≤ plateau a' b' H' hp := by
  intro t
  simp only [plateau]
  refine mul_le_mul (max_le_max height le_rfl) ?_
    (mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _)) (le_max_right ..)
  refine mul_le_mul (smoothTransition.monotone ?_) (smoothTransition.monotone ?_)
    (smoothTransition.nonneg _) (smoothTransition.nonneg _)
  · gcongr
  · gcongr

/-- Lower mass bound from a plateau or other lower bound. -/
lemma mass_lower (w : Win) (ab : a ≤ b)
    (ht : ∀ t, a ≤ t → t ≤ b → H ≤ w t) : (b-a)*H ≤ w.mass :=
  calc
    _ = ∫ _t in Set.Icc a b, H := by
      simp [Measure.real, sub_nonneg.mpr ab]
    _ ≤ ∫ t in Set.Icc a b, w t :=
      setIntegral_mono_on (continuous_const.integrableOn_Icc)
        w.integrable.integrableOn measurableSet_Icc (fun t h ↦ ht t h.1 h.2)
    _ ≤ _ := setIntegral_le_integral w.integrable (Filter.Eventually.of_forall w.nonneg)

lemma mass_plateau (hp : 0 < δ) (hH : 0 ≤ H) (ab : a ≤ b) :
    (b-a)*H ≤ (plateau a b H hp).mass :=
  mass_lower _ ab (fun _ l r ↦ (plateau_eq hp hH l r).ge)

lemma pad (lo hi height b h : ℝ) (lt : lo < hi) (ht : 0 < height)
    (mass : b < (hi-lo)*height) (short : hi-lo < h) :
    ∃ w : Win, b < w.mass ∧ w.Short h ∧
      ∀ x, 0 < w x → lo < x ∧ x < hi ∧ w x ≤ height := by
  have gap := (div_lt_iff₀ ht).mpr mass
  obtain ⟨δ,hp,d⟩ := exists_between (lt_min (show 0 < (hi-lo)/2 by linarith)
    (show 0 < ((hi-lo) - b/height)/2 by linarith))
  obtain ⟨d₁,d₂⟩ := lt_min_iff.mp d
  refine ⟨plateau (lo+δ) (hi-δ) height hp,
    lt_of_lt_of_le ?_ (mass_plateau hp ht.le (by linarith)),
    short_plateau hp (by linarith), ?_⟩
  · exact (div_lt_iff₀ ht).mp (by linarith)
  · intro t p
    have r := plateau_pos p
    exact ⟨by linarith, by linarith, plateau_le hp ht.le _⟩

end
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Win
