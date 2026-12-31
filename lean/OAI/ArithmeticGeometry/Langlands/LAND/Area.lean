module

import OAI.Probability.Langlands.CallSquare

public import OAI.Geometry.Langlands.RelativeDisplacement
public import OAI.Probability.Langlands.NormalCall

/-! # Call envelopes and finite-cutoff area comparisons -/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Filter
open scoped Topology Classical

namespace OAI.ArithmeticGeometry.Langlands.LAND

open Geometry.Langlands NumberTheory.Langlands Probability.Langlands


open _root_.MeasureTheory Set ProbabilityTheory

def area (f : ℝ → ℝ) : ℝ := ∫ s in Ioi 0, f s

structure Curve (f : ℝ → ℝ) : Prop where
  nn (t) : 0 ≤ f t
  anti : Antitone f
  int : IntegrableOn f (Ioi 0)

variable {f g : ℝ → ℝ} {T δ : ℝ}

structure CutLe (T δ : ℝ) (f g : ℝ → ℝ) : Prop where
  near (t) (ht : 0 ≤ t) (h : t ≤ T) : f t ≤ g t + δ
  far (t) (ht : T < t) : f t = 0


private lemma bumpInt (a b d : ℝ) :
    IntegrableOn ((Ioc a b).indicator (fun _ ↦ d)) (Ioi 0) := by
  apply Integrable.integrableOn
  exact (integrable_indicator_iff measurableSet_Ioc).mpr (integrable_const _)

private lemma bump {a b : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) (d : ℝ) :
    (∫ t in Ioi 0, (Ioc a b).indicator (fun _ ↦ d) t) = (b-a)*d := by
  rw [setIntegral_indicator measurableSet_Ioc, inter_eq_self_of_subset_right (by
    intro t ht; exact lt_of_le_of_lt ha ht.1)]
  rw [setIntegral_const, Real.volume_real_Ioc, max_eq_left (by linarith)]
  rfl

private lemma area_imp (hf : Curve f) (hg : Curve g) {a b d : ℝ}
    (ha : 0 ≤ a) (hb : a ≤ b) (hT : 0 ≤ T)
    (h : ∀ x ∈ Ioi (0:ℝ),
      f x + (Ioc a b).indicator (fun _ ↦ d) x ≤
        g x + (Ioc 0 T).indicator (fun _ ↦ δ) x) :
    area f + (b-a)*d ≤ area g + T*δ := by
  have hh : (∫ x in Ioi 0, f x + (Ioc a b).indicator (fun _ ↦ d) x) ≤
      ∫ x in Ioi 0, g x + (Ioc 0 T).indicator (fun _ ↦ δ) x :=
    setIntegral_mono_on (hf.int.add (bumpInt ..)) (hg.int.add (bumpInt ..)) measurableSet_Ioi h
  rw [integral_add hf.int (bumpInt ..), integral_add hg.int (bumpInt ..),
    bump ha hb, bump le_rfl hT, sub_zero] at hh
  exact hh

private lemma CutLe.base (hg : Curve g) (h : CutLe T δ f g) (x) (hx : x ∈ Ioi (0:ℝ)) :
    f x ≤ g x + (Ioc 0 T).indicator (fun _ ↦ δ) x := by
  change 0 < x at hx
  by_cases h' : x ≤ T
  · rw [indicator_of_mem (show x ∈ Ioc 0 T from ⟨hx,h'⟩)]
    exact h.near x hx.le h'
  rw [indicator_of_notMem (show x ∉ Ioc 0 T from fun h => h' h.2), h.far x (not_le.mp h'), add_zero]
  exact hg.nn x

lemma CutLe.area_le (h : CutLe T δ f g) (hf : Curve f) (hg : Curve g) (hT : 0 ≤ T) :
    area f ≤ area g + T*δ := by
  simpa using area_imp (d := 0) (δ := δ) hf hg le_rfl le_rfl hT
    (fun x hx ↦ by simpa using h.base hg x hx)

lemma normal_curve (d : ℝ) : Curve (normalCall d) := by
  have i : MemLp id 2 (gaussianReal 0 (d^2).toNNReal) :=
    memLp_id_gaussianReal' _ (by norm_num)
  exact ⟨normalCall_nonneg d, antitone_callPayoff (i.integrable (by norm_num)),
    integrableOn_callPayoff i 0⟩

lemma normal_lower (d : ℝ) {t u : ℝ} (h : t ≤ u) :
    normalCall d t ≤ normalCall d u + (u-t) := by
  have z := (normal_curve d).anti (neg_le_neg h)
  rw [normalCall_reflect, normalCall_reflect] at z
  linarith

lemma normal_area (d : ℝ) : area (normalCall d) = d^2/4 := by
  have i : MemLp id 2 (gaussianReal 0 (d^2).toNNReal) :=
    memLp_id_gaussianReal' _ (by norm_num)
  have z := integral_sq_eq_callPayoff i
  rw [← variance_of_integral_eq_zero (by fun_prop) integral_id_gaussianReal,
    variance_fun_id_gaussianReal, gaussianReal_map_neg, neg_zero,
    Real.coe_toNNReal _ (sq_nonneg _)] at z
  unfold area normalCall
  linarith

lemma CutLe.normal_close {d ε : ℝ} (h : CutLe T δ f (normalCall d))
    (hf : Curve f) (hT : 0 ≤ T) (ha : area f = d^2/4)
    (hd : 0 ≤ δ) (he : δ ≤ ε) (he' : 4*T*δ < ε^2) (t) (ht : 0 ≤ t) :
    |f t - normalCall d t| ≤ ε := by
  rw [abs_le]
  constructor
  · by_contra! ht'
    have z := area_imp (d := ε/2) (δ := δ) hf (normal_curve d) ht
      (show t ≤ t + ε/2 by linarith) hT (fun x hx ↦ ?_)
    · rw [ha, normal_area] at z
      nlinarith
    by_cases hx' : x ∈ Ioc t (t + ε/2)
    · rw [indicator_of_mem hx']
      refine le_trans ?_ (le_add_of_nonneg_right (indicator_nonneg (fun _ _ ↦ hd) _))
      linarith [normal_lower d hx'.1.le, hf.anti hx'.1.le, hx'.2]
    rw [indicator_of_notMem hx', add_zero]
    exact h.base (normal_curve d) x hx
  · rcases le_or_gt t T with z | z
    · linarith [h.near t ht z]
    rw [h.far t z]
    linarith [normalCall_nonneg d t]

def roof (D t : ℝ) := D * Real.exp (-t / D)

lemma roof_curve {D : ℝ} (hd : 0 < D) : Curve (roof D) where
  nn t := by unfold roof; positivity
  anti _ _ h := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_right (neg_le_neg h) hd.le)) hd.le
  int := by
    have : roof D = fun t ↦ D * Real.exp (-D⁻¹ * t) := by
      ext; unfold roof; ring_nf
    rw [this]
    exact (integrableOn_exp_mul_Ioi (neg_neg_of_pos (by positivity)) 0).const_mul D

lemma roof_area {D : ℝ} (hd : 0 < D) : area (roof D) = D^2 := by
  unfold area roof
  simp_rw [show ∀ t : ℝ, -t / D = -D⁻¹ * t by intro; ring]
  rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos (by positivity)),
    mul_zero, Real.exp_zero]
  simp [pow_two]

variable {X : Type} [Lattice X] [Ranked X] [BT X]

def ccall (h : ℝ) (x y : X) (t : ℝ) := gap y (shift x (t*h)) / h

lemma ccall_curve {h : ℝ} (hh : 0 < h) (x y : X) : Curve (ccall h x y) where
  nn _ := div_nonneg (gap_nonneg ..) hh.le
  anti _ _ hs := by
    simp only [ccall, ← callPayoff_displacement]
    exact div_le_div_of_nonneg_right (antitone_callPayoff (integrable_displacement x y)
      (mul_le_mul_of_nonneg_right hs hh.le)) hh.le
  int := by
    unfold ccall
    simp_rw [← callPayoff_displacement]
    apply Integrable.div_const
    exact (integrableOn_Ioi_comp_mul_right_iff _ _ hh).mpr
      (integrableOn_callPayoff (memLp_displacement x y) _)

variable [MetricSpace X] [BTMetric X]

lemma ccall_area {h : ℝ} (hh : 0 < h) (x y : X) :
    (dist x y / h)^2 = 2*(area (ccall h x y) + area (ccall h y x)) := by
  unfold area ccall
  simp_rw [← callPayoff_displacement, integral_div, integral_comp_mul_right_Ioi _ _ hh,
    zero_mul, smul_eq_mul]
  rw [div_pow, dist_eq_d₂, ← integral_sq_displacement,
    integral_sq_eq_callPayoff (memLp_displacement x y), map_neg_displacement]
  ring

lemma ccall_dist_le {h : ℝ} (hh : 0 < h) (x y : X) (hg : Curve g)
    {D ε : ℝ} (hT : 0 ≤ T) (hd : 0 ≤ D) (hg' : area g ≤ D^2)
    (he : 0 ≤ ε) (he' : 4*T*δ ≤ ε^2)
    (h₁ : CutLe T δ (ccall h x y) g) (h₂ : CutLe T δ (ccall h y x) g) :
    dist x y / h ≤ 2*D + ε := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [ccall_area hh]
  nlinarith [h₁.area_le (ccall_curve hh ..) hg hT, h₂.area_le (ccall_curve hh ..) hg hT]

variable {Y : Type} [Lattice Y] [Ranked Y] [BT Y] [MetricSpace Y] [BTMetric Y]

lemma ccall_dist_le_add {h : ℝ} (hh : 0 < h) (x y : X) (u v : Y)
    {ε : ℝ} (hT : 0 ≤ T) (he : 0 ≤ ε) (he' : 4*T*δ ≤ ε^2)
    (h₁ : CutLe T δ (ccall h x y) (ccall h u v))
    (h₂ : CutLe T δ (ccall h y x) (ccall h v u)) :
    dist x y / h ≤ dist u v / h + ε := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [add_sq, ccall_area hh, ccall_area hh]
  have : 0 ≤ dist u v / h := by positivity
  nlinarith [h₁.area_le (ccall_curve hh ..) (ccall_curve hh ..) hT,
    h₂.area_le (ccall_curve hh ..) (ccall_curve hh ..) hT]

end OAI.ArithmeticGeometry.Langlands.LAND

