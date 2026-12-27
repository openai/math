module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Measure
import Mathlib.MeasureTheory.Group.IntegralConvolution

/-!
# Tensor rules assuming slope compatibility
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H

open Filter SharedCat MeasureTheory _root_.CategoryTheory CategoryTheory CategoryTheory.MonoidalCategory

variable {A : Arith} [TensorSlope A]
variable (X Y : A.C) [Bundle X] [Bundle Y]

lemma integral_sigma_tensor (f : ℝ → ℝ)
    (hf : Integrable f (sigma (X ⊗ Y))) :
    ∫ t, f t ∂sigma (X ⊗ Y) = ∫ x, ∫ y, f (x+y) ∂sigma Y ∂sigma X := by
  rw [sigma_tensor] at hf ⊢
  exact integral_conv hf

lemma H0_tensor (b : ℝ) :
    H0 (X ⊗ Y) b = ∫ x, H0 Y (x+b) ∂sigma X := by
  rw [H0_eq_integral, integral_sigma_tensor X Y _ (integrable_sigma_call ..)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [H0_eq_integral]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [add_comm x y, add_assoc]

lemma H1_tensor (b : ℝ) :
    H1 (X ⊗ Y) b = ∫ x, H1 Y (x+b) ∂sigma X := by
  rw [H1_eq_integral, integral_sigma_tensor X Y _ (integrable_sigma_put ..)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [H1_eq_integral]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [add_comm x y, add_assoc]

lemma H0_tensor_le (a b : ℝ) :
    H0 (X ⊗ Y) (a+b) ≤ H0 X a * mass Y + mass X * H0 Y b := by
  rw [H0_tensor, H0_eq_integral X]
  calc
    _ ≤ ∫ x, max (x+a) 0 * mass Y + H0 Y b ∂sigma X := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun x ↦ H0_nonneg ..)
        (((integrable_sigma_call X a).mul_const _).add (integrable_const _))
        (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rcases le_total (x+a) 0 with h|h
      · rw [max_eq_right h, zero_mul, zero_add]
        exact monotone_H0 Y (by linarith)
      · rw [max_eq_left h]
        linarith only [H0_sub_H0_le Y (show b ≤ x+(a+b) by linarith)]
    _ = _ := by
      rw [integral_add ((integrable_sigma_call ..).mul_const _) (integrable_const _),
          integral_mul_const, integral_const, smul_eq_mul, sigma_univ]

lemma H1_tensor_le (a b : ℝ) :
    H1 (X ⊗ Y) (a+b) ≤ H1 X a * mass Y + mass X * H1 Y b := by
  rw [H1_tensor, H1_eq_integral X]
  calc
    _ ≤ ∫ x, max (-(x+a)) 0 * mass Y + H1 Y b ∂sigma X := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun x ↦ H1_nonneg ..)
        (((integrable_sigma_put X a).mul_const _).add (integrable_const _))
        (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rcases le_total (-(x+a)) 0 with h|h
      · rw [max_eq_right h, zero_mul, zero_add]
        exact antitone_H1 Y (by linarith)
      · rw [max_eq_left h]
        linarith only [H1_sub_H1_le Y (show x+(a+b) ≤ b by linarith)]
    _ = _ := by
      rw [integral_add ((integrable_sigma_put ..).mul_const _) (integrable_const _),
          integral_mul_const, integral_const, smul_eq_mul, sigma_univ]

lemma deviation_tensor_le (s t : ℝ) :
    deviation (X ⊗ Y) (s+t) ≤ deviation X s * mass Y + mass X * deviation Y t := by
  unfold deviation
  rw [neg_add]
  linarith only [H0_tensor_le X Y (-s) (-t), H1_tensor_le X Y (-s) (-t)]

variable {X Y} {s t : ℝ}

lemma SlopesLE.tensor (hx : SlopesLE X s) (hy : SlopesLE Y t) :
    SlopesLE (X ⊗ Y) (s+t) := by
  refine le_antisymm ?_ (H0_nonneg ..)
  rw [neg_add]
  unfold SlopesLE at hx hy
  simpa only [hx, hy, zero_mul, mul_zero, add_zero] using H0_tensor_le X Y (-s) (-t)

lemma SlopesGE.tensor (hx : SlopesGE X s) (hy : SlopesGE Y t) :
    SlopesGE (X ⊗ Y) (s+t) := by
  refine le_antisymm ?_ (H1_nonneg ..)
  rw [neg_add]
  unfold SlopesGE at hx hy
  simpa only [hx, hy, zero_mul, mul_zero, add_zero] using H1_tensor_le X Y (-s) (-t)

lemma Semistable.tensor (hx : Semistable X s) (hy : Semistable Y t) :
    Semistable (X ⊗ Y) (s+t) :=
  ⟨hx.le.tensor hy.le,hx.ge.tensor hy.ge⟩

variable (Y)

lemma Semistable.H0_tensor (h : Semistable X s) (b : ℝ) :
    H0 (X ⊗ Y) b = mass X * H0 Y (s+b) := by
  rw [BSD.P2.H.H0_tensor, ← sigma_univ, ← smul_eq_mul, ← integral_const]
  rw [semistable_iff_ae] at h
  exact integral_congr_ae (h.mono fun x hx ↦ by dsimp only; rw [hx])

lemma Semistable.H1_tensor (h : Semistable X s) (b : ℝ) :
    H1 (X ⊗ Y) b = mass X * H1 Y (s+b) := by
  rw [BSD.P2.H.H1_tensor, ← sigma_univ, ← smul_eq_mul, ← integral_const]
  rw [semistable_iff_ae] at h
  exact integral_congr_ae (h.mono fun x hx ↦ by dsimp only; rw [hx])

variable (X)

lemma ae_sigma_tensor_iff {p : ℝ → Prop} (hp : MeasurableSet {x | p x}) :
    (∀ᵐ z ∂sigma (X ⊗ Y), p z) ↔ ∀ᵐ x ∂sigma X, ∀ᵐ y ∂sigma Y, p (x+y) := by
  have hm : Measurable (fun z : ℝ × ℝ ↦ z.1+z.2) := by fun_prop
  rw [sigma_tensor, Measure.conv, ae_map_iff hm.aemeasurable hp]
  exact Measure.ae_prod_iff_ae_ae (hm hp)

lemma integrable_sigma_tensor_inner (f : ℝ → ℝ)
    (hf : Integrable f (sigma (X ⊗ Y))) :
    Integrable (fun x ↦ ∫ y, f (x+y) ∂sigma Y) (sigma X) := by
  rw [sigma_tensor, Measure.conv] at hf
  exact (hf.comp_measurable (by fun_prop)).integral_prod_left

lemma integrable_H0_tensor (b : ℝ) :
    Integrable (fun x ↦ H0 Y (x+b)) (sigma X) := by
  refine (integrable_sigma_tensor_inner X Y _ (integrable_sigma_call _ b)).congr ?_
  simp_rw [H0_eq_integral]
  exact Eventually.of_forall fun x ↦ integral_congr_ae (Eventually.of_forall fun y ↦ by
    dsimp only; rw [add_comm x y, add_assoc])

lemma integrable_H1_tensor (b : ℝ) :
    Integrable (fun x ↦ H1 Y (x+b)) (sigma X) := by
  refine (integrable_sigma_tensor_inner X Y _ (integrable_sigma_put _ b)).congr ?_
  simp_rw [H1_eq_integral]
  exact Eventually.of_forall fun x ↦ integral_congr_ae (Eventually.of_forall fun y ↦ by
    dsimp only; rw [add_comm x y, add_assoc])

lemma le_H0_tensor (a b : ℝ) :
    mass X * H0 Y b ≤ H0 (X ⊗ Y) (a+b) + H1 X a * mass Y := by
  rw [H0_tensor, H1_eq_integral X, ← sigma_univ X, ← smul_eq_mul, ← integral_const,
    ← integral_mul_const,
    ← integral_add (integrable_H0_tensor ..) ((integrable_sigma_put ..).mul_const _)]
  refine integral_mono (integrable_const _)
    ((integrable_H0_tensor ..).add ((integrable_sigma_put ..).mul_const _)) fun x ↦ ?_
  dsimp only
  rcases le_total (-(x+a)) 0 with h|h
  · rw [max_eq_right h, zero_mul, add_zero]
    exact monotone_H0 Y (by linarith)
  · rw [max_eq_left h]
    linarith only [H0_sub_H0_le Y (show x+(a+b) ≤ b by linarith)]

lemma le_H1_tensor (a b : ℝ) :
    mass X * H1 Y b ≤ H1 (X ⊗ Y) (a+b) + H0 X a * mass Y := by
  rw [H1_tensor, H0_eq_integral X, ← sigma_univ X, ← smul_eq_mul, ← integral_const,
    ← integral_mul_const,
    ← integral_add (integrable_H1_tensor ..) ((integrable_sigma_call ..).mul_const _)]
  refine integral_mono (integrable_const _)
    ((integrable_H1_tensor ..).add ((integrable_sigma_call ..).mul_const _)) fun x ↦ ?_
  dsimp only
  rcases le_total (x+a) 0 with h|h
  · rw [max_eq_right h, zero_mul, add_zero]
    exact antitone_H1 Y (by linarith)
  · rw [max_eq_left h]
    linarith only [H1_sub_H1_le Y (show b ≤ x+(a+b) by linarith)]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H
