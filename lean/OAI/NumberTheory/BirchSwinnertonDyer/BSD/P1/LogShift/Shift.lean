module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.ArchBounds
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.MFunc.Contour
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Euler.Analytic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Vertical
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Integral

/-!
# Contour formula and vertical shifts

Substitute the log derivative expansion on the right into the contour formula and
shift the terms to the central line. Convergence of the resulting
prime sum follows from equality term by term with a sum of integrals on
the right (we do not integrate a prime series on the central line).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.LogShift
open MFunc Common Complex MeasureTheory Set
open scoped ComplexConjugate Real

def region := Icc ((1:ℝ)/2) 2

structure Moderate (G : ℂ → ℂ) : Prop where
  diff (z : ℂ) : z.re ∈ region → DifferentiableAt ℂ G z
  bound : ∃ C : ℝ, 0 < C ∧ ∀ z, z.re ∈ region → ‖G z‖ ≤ C * Real.log (2+|z.im|)

theorem arch_mod (p q : ℕ) (c : ℝ) : Moderate (archLD p q c) where
  diff z hz := (archLD_analytic _ _ _ (by linarith [hz.1])).differentiableAt
  bound := archLD_strip ..

variable {H G : ℂ → ℂ}

private lemma product_bound (h : Test H) (g : Moderate G) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, z.re ∈ region →
      ‖H z * G z‖ ≤ C * (Real.log (2+|z.im|) / (1+|z.im|)^2) := by
  obtain ⟨C,hC,hb⟩ := h.bound
  obtain ⟨D,hD,gb⟩ := g.bound
  refine ⟨C*D, by positivity, fun z hz => ?_⟩
  rw [norm_mul]
  refine (mul_le_mul (hb z ⟨by linarith [hz.1],hz.2⟩) (gb z hz) (norm_nonneg _)
    (by positivity)).trans_eq ?_
  ring

private lemma int (h : Test H) (g : Moderate G) {z : ℝ → ℂ}
    (hc : Continuous z) (hr : ∀ y, (z y).re ∈ region) (hi : ∀ y, (z y).im = y) :
    Integrable (fun y => H (z y) * G (z y)) := by
  obtain ⟨C,_,hb⟩ := product_bound h g
  have hg : Continuous (G ∘ z) := continuous_iff_continuousAt.mpr fun y =>
    (g.diff _ (hr y)).continuousAt.comp hc.continuousAt
  refine (integrable_log_weight.const_mul C).mono'
    (((h.diff.continuous.comp hc).mul hg).aestronglyMeasurable) (ae_of_all _ fun y => ?_)
  simpa only [hi] using hb _ (hr y)

lemma int_center (h : Test H) (g : Moderate G) :
    Integrable (fun y => H (center y) * G (center y)) :=
  int h g (by unfold center; fun_prop) (fun _ => by norm_num [region]) center_im

lemma int_rt (h : Test H) (g : Moderate G) :
    Integrable (fun y => H (rt y) * G (rt y)) :=
  int h g (by unfold rt; fun_prop) (fun _ => by norm_num [region,rt]) (fun _ => by simp [rt])

lemma shift (h : Test H) (g : Moderate G) :
    (∫ y, H (center y) * G (center y)) = ∫ y, H (rt y) * G (rt y) := by
  have h₁ (y) : center y = ((1/2 : ℝ) : ℂ) + I*y := by simp [center]
  have h₂ (y) : rt y = ((2 : ℝ) : ℂ) + I*y := by simp [rt]
  simp_rw [h₁,h₂]
  apply vertical_shift (f := fun z => H z * G z)
  · rw [uIcc_of_le (by norm_num)]
    exact fun z hz => ((h.diff z).mul (g.diff _ hz)).differentiableWithinAt
  · simpa only [h₁] using int_center h g
  · simpa only [h₂] using int_rt h g
  rw [uIcc_of_le (by norm_num)]
  obtain ⟨C,hC,hb⟩ := product_bound h g
  intro ε hε
  refine ⟨C / ε, fun x hx y hy => (hb _ (by simpa [region] using hx)).trans ?_⟩
  have hi : (x + I*y).im = y := by simp
  have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < 2 + |y|)
  rw [hi, ← mul_div_assoc, div_le_iff₀ (by positivity), sq, ← mul_assoc]
  rw [div_le_iff₀ hε] at hy
  calc
    _ ≤ C * (1 + |y|) := mul_le_mul_of_nonneg_left (by linarith) hC.le
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

variable {ι : Type*} [Euler.Base ι] {E : Euler ι}

theorem negDerivTerm_mod (hE : E.Good 0) (v : ι) (n : ℕ) :
    Moderate (E.negDerivTerm v n) where
  diff z _ := by
    unfold Euler.negDerivTerm
    simp_rw [Euler.q_cpow]
    fun_prop
  bound := by
    obtain ⟨d,hd⟩ := hE.degree_bdd
    obtain ⟨C,hC,h⟩ := const_le_log (d * Euler.majorant (1/2) v n)
      (mul_nonneg (by positivity) (Euler.majorant_nonneg ..))
    exact ⟨C,hC,fun z hz => (hE.norm_negDerivTerm_le (by simpa using hz.1) v n (hd v)).trans (h _)⟩

theorem euler_sum (h : Test H) (hE : E.Good 0) :
    Integrable (fun y => H (rt y) * (-logDeriv E.L (rt y))) ∧
    HasSum (fun j : ι × ℕ => ∫ y, H (center y) * E.negDerivTerm j.1 j.2 (center y))
      (∫ y, H (rt y) * (-logDeriv E.L (rt y))) := by
  simp_rw [fun v n => shift h (negDerivTerm_mod hE v n)]
  obtain ⟨d,hd⟩ := hE.degree_bdd
  obtain ⟨C,hC,hb⟩ := h.bound
  refine integrable_hasSum_integral
    (fun j => (int_rt h (negDerivTerm_mod hE j.1 j.2)).1) (ae_of_all _ fun y => ?_)
    ((Euler.summable_majorant (t := 2) (by norm_num)).mul_left (d : ℝ))
    (integrable_weight.const_mul C) (ae_of_all _ fun y j => ?_)
  · have hr : 0 + 1 < (rt y).re := by norm_num [rt]
    rw [hE.logDeriv_L hr]
    exact (hE.hasSum_negDerivTerm hr).mul_left _
  · rw [norm_mul, mul_comm]
    have hy : ‖H (rt y)‖ ≤ C * (1 / (1+|y|)^2) := by
      simpa [rt,div_eq_mul_inv] using hb (rt y) (by norm_num [rt])
    exact mul_le_mul (hE.norm_negDerivTerm_le (by norm_num [rt]) _ _ (hd _)) hy
      (norm_nonneg _) (mul_nonneg (by positivity) (Euler.majorant_nonneg ..))

theorem explicit {f : MFunc} {m : ℂ → ℕ} (n p q : ℕ) (c : ℝ)
    (hf : f.Had) (he : f.FE) (hE : E.Good 0)
    (hld : ∀ s, 1 < s.re →
      logDeriv (f / poleFactor n : MFunc) s = archLD p q c s + logDeriv E.L s)
    (hr : (f / poleFactor n).BoundRight)
    (hl : Light m) (hb : (f / poleFactor n).mass ≤ m)
    (h : Test H) (hs : ∀ z, H (1 - conj z) = conj (H z)) :
    HasSum (fun j : ι × ℕ => (∫ y, H (center y) * E.negDerivTerm j.1 j.2 (center y)).re / π)
      (n * (H 0 + H 1).re +
        (∫ y, H (center y) * archLD p q c (center y)).re / π -
        (∑' a, (f.ord a : ℂ) * H a).re) := by
  have hm := arch_mod p q c
  obtain ⟨ie,se⟩ := euler_sum h hE
  have eq (y : ℝ) :
      H (rt y) * logDeriv (f / poleFactor n : MFunc) (rt y) =
      H (rt y) * archLD p q c (rt y) - H (rt y) * (-logDeriv E.L (rt y)) := by
    rw [hld _ (by norm_num)]
    simp [rt,mul_add]
  rw [shift h hm, hf.contour_clear n he hr hl hb h hs]
  · simp_rw [eq]
    rw [integral_sub (int_rt h hm) ie, sub_re, sub_div, add_sub_add_left_eq_sub,
      sub_sub_cancel]
    exact (hasSum_re se).div_const _
  · simp_rw [eq]
    exact (int_rt h hm).sub ie

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.LogShift
