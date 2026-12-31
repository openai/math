module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Primed
public import OAI.NumberTheory.Langlands.BlochKato.Cal.Mist
import OAI.NumberTheory.Langlands.BlochKato.Eye.Readings
import Mathlib.Algebra.QuadraticDiscriminant
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import OAI.NumberTheory.Langlands.CAT0Ray

/-!
# Fogs in a sparkling eye

All pointwise CAT estimates used to make scenes.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal
open EN Lab _root_.MeasureTheory

namespace Sparkles
variable {X : Geo finiteKit} [IsCone X] {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {e : Eye X Ω} {J : Rotor X} (h : Sparkles e μ J)
    {A : Lab finiteKit}

/-- Solar fog at positive depth t. -/
def fog (h : Sparkles e μ J) {t : ℝ} (ht : 0 < t) (ω : Ω) : Fog X where
  gap x y := e.δ x y t ω / t
  symm x y := by rw [h.toLaw.δ_symm]
  triangle x y z := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (h.toLaw.δ_triangle ..) ht.le
  le x y := by
    rw [div_le_iff₀ ht, mul_comm]
    exact h.toLaw.δ_le x y ht.le _
  iso g x y := by rw [h.toLaw.δ_gate]
  pad x y z := by rw [h.toLaw.δ_prism h.prism]

variable {t : ℝ} (ht : 0 < t) (ω : Ω)

lemma δ_fog (x y : State X A) :
    e.δ x y t ω = t * (h.fog ht ω).gap x y :=
  (mul_div_cancel₀ _ ht.ne').symm

lemma warmed (x y : State X A) (a : ℝ) :
    (h.fog ht ω).gap (warm x a) y ^ 2 =
      (h.fog ht ω).gap x y ^ 2 + (2*a*(lon x - lon y) + a^2 * X.rate A) := by
  have p := h.toLaw.δ_warm_sq x y a ht.le ω
  rw [h.δ_fog ht, h.δ_fog ht] at p
  apply mul_left_cancel₀ (pow_ne_zero 2 ht.ne')
  linear_combination p

lemma lon_le (x y : State X A) :
    |lon x - lon y| ≤ √(X.rate A) * (h.fog ht ω).gap x y := by
  have q := discrim_le_zero (a := X.rate A) (b := 2*(lon x - lon y))
    (c := (h.fog ht ω).gap x y ^ 2) (fun a => by
      have p := sq_nonneg ((h.fog ht ω).gap (warm x a) y)
      rw [h.warmed] at p
      linear_combination p)
  unfold discrim at q
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) ((h.fog ht ω).nonneg _ _))
  rw [sq_abs,mul_pow,Real.sq_sqrt (rate_nonneg ..)]
  linarith only [q]

private lemma lag (x y : State X A) (F : (e.shade ω).Image A) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    dist (F.pt (dilate t (interp x y s))) (interp (F.pt (dilate t x)) (F.pt (dilate t y)) s)
      ≤ t * (h.fog ht ω).wobble x y := by
  apply le_of_sq_le_sq _ (mul_nonneg ht.le (Real.sqrt_nonneg _))
  refine le_trans (dist_interp_sq_le_of_le hs hs' (d := t * dist x y) ?_ ?_) ?_
  · rw [F.dist_pt, ← h.δ_eq]
    refine (h.toLaw.δ_le _ _ ht.le _).trans ?_
    rw [dist_interp_left _ _ hs hs', mul_left_comm]
  · rw [F.dist_pt, ← h.δ_eq]
    refine (h.toLaw.δ_le _ _ ht.le _).trans ?_
    rw [dist_interp_right _ _ hs hs', mul_left_comm]
  · rw [F.dist_pt, ← h.δ_eq,h.δ_fog ht,mul_pow,mul_pow,← mul_sub,mul_pow]
    have e := sq_nonneg t
    have p := (Real.sq_sqrt (sub_nonneg.mpr (pow_le_pow_left₀
      ((h.fog ht ω).nonneg x y) ((h.fog ht ω).le ..) 2))).ge
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left p e)
      (mul_nonneg hs (sub_nonneg.mpr hs'))).trans ?_
    exact mul_le_of_le_one_left (mul_nonneg e (sq_nonneg _)) (by nlinarith)

lemma soft : Fog.Soft J (h.fog ht ω) where
  interp {A} x y z w s hs hs' := by
    obtain ⟨F⟩ := (h.law ω).exists_image A
    have p := dist_interp_interp_le (F.pt (dilate t x)) (F.pt (dilate t y))
      (F.pt (dilate t z)) (F.pt (dilate t w)) hs hs'
    have q := (dist_triangle4 ..).trans (add_le_add
      (add_le_add (h.lag ht ω x y F hs hs') p)
      ((dist_comm ..).le.trans (h.lag ht ω z w F hs hs')))
    simp only [F.dist_pt, ← h.δ_eq, h.δ_fog ht] at q
    rw [← mul_le_mul_iff_right₀ ht]
    linear_combination q
  jitter k x y := congrArg (· / t) (h.jitter ..)
  left _ _ _ _ := div_le_div_of_nonneg_right (h.toLaw.δ_prism_le h.prism ..) ht.le
  longitude := h.lon_le ht ω

lemma gap_mono {u} (l : t ≤ u) (x y : State X A) :
    (h.fog ht ω).gap x y ≤ (h.fog (ht.trans_le l) ω).gap x y := by
  obtain ⟨F⟩ := (h.law ω).exists_image A
  have p := Tits.ratio_mono (F.dir x) (F.dir y) (F.pt 0) ht l
  simp only [(h.law ω).dir_ray _ _ ht.le,
    (h.law ω).dir_ray _ _ (ht.trans_le l).le,F.dist_pt,← h.δ_eq] at p
  exact p

include h ht in
lemma δ_mono {u} (l : t ≤ u) (x y : State X A) :
    e.δ x y t ω / t ≤ e.δ x y u ω / u :=
  h.gap_mono ht ω l x y

lemma duo : Fog.Duo (h.fog (show 0 < 2*t by positivity) ω) (h.fog ht ω) := by
  intro A x y
  have a : (0:ℝ) ≤ 2 := by norm_num
  change e.δ _ _ _ _ / _ ≤ 2 * (e.δ _ _ _ _ / _)
  simp only [h.δ_eq, dilate_dilate _ ht.le a, mul_comm t 2]
  apply le_of_eq
  field_simp

end Sparkles

end OAI.NumberTheory.Langlands.BlochKato.Cal
