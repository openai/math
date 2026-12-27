module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.SlopeBasic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Calls
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Cut

/-!
# Slope measures

We characterize the slope measure by its inclusive and strict tails, and
prove finite absolute first moment and the call and put identities. In a
coherent object the slope measure ignores torsion; thus `H0` and `deg`
include an extra torsion term.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H

open Filter SharedCat MeasureTheory Set
open scoped Topology

variable {A : Arith} (X : A.C)

private lemma exists_measure :
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ μ.real univ = mass X ∧
      (∀ s, μ.real (Ici s) = size (geCut X s)) ∧
      (∀ s, μ.real (Ioi s) = size (gtCut X s)) := by
  refine exists_law_of_tail (fun _ _ h ↦
    LengthLattice.isSize.strictMono.monotone (antitone_gtCut X h)) ?_ ?_ ?_ ?_
  · simpa only [LengthLattice.isSize.bot] using!
      (continuous_size.tendsto _).comp (tendsto_gtCut_atTop X)
  · simpa only [size_cut_top] using! (continuous_size.tendsto _).comp (tendsto_gtCut_atBot X)
  · exact fun s ↦ (continuous_size.tendsto _).comp (tendsto_gtCut_left X s)
  · exact fun s ↦ (continuous_size.tendsto _).comp (tendsto_gtCut_right X s)


lemma sigma_Ici (s : ℝ) : (sigma X).real (Ici s) = size (geCut X s) := by
  obtain ⟨μ,fin,_,h,_⟩ := exists_measure X
  unfold sigma
  split
  · rename_i hex
    exact hex.choose_spec.2 s
  · rename_i hn
    exact (hn ⟨μ,fin,h⟩).elim

lemma sigma_eq_of_Ici {μ : Measure ℝ} [IsFiniteMeasure μ]
    (h : ∀ s, μ.real (Ici s) = size (geCut X s)) :
    sigma X = μ := by
  refine Measure.ext_of_Ici _ _ fun s ↦ ?_
  rw [← ofReal_measureReal (μ := μ), ← ofReal_measureReal (μ := sigma X), sigma_Ici, h]

lemma sigma_univ : (sigma X).real univ = mass X := by
  obtain ⟨μ,fin,m,h,_⟩ := exists_measure X
  rw [sigma_eq_of_Ici X h]
  exact m

lemma sigma_Ioi (s : ℝ) : (sigma X).real (Ioi s) = size (gtCut X s) := by
  obtain ⟨μ,fin,_,h,h'⟩ := exists_measure X
  rw [sigma_eq_of_Ici X h]
  exact h' s

lemma sigma_Iic (s : ℝ) : (sigma X).real (Iic s) = mass X - size (gtCut X s) := by
  rw [← compl_Ioi, measureReal_compl measurableSet_Ioi, sigma_univ, sigma_Ioi]

lemma sigma_Iio (s : ℝ) : (sigma X).real (Iio s) = mass X - size (geCut X s) := by
  rw [← compl_Ici, measureReal_compl measurableSet_Ici, sigma_univ, sigma_Ici]

private lemma sigma_call_aux (b : ℝ) :
    Integrable (fun x ↦ max (x + b) 0) (sigma X) ∧
    ∫ x, max (x + b) 0 ∂sigma X = H0 X b - cutDeg (⊥ : Cut X) := by
  let k := cutDeg (⊥ : Cut X)
  let f := fun s ↦ H0 X (-s) - k
  have ht : Tendsto f atTop (𝓝 0) := by
    simpa only [k, sub_self] using!
      ((lim_H0_tors X).comp tendsto_neg_atTop_atBot).sub_const k
  have h (s t : ℝ) :
      (t-s) * -(sigma X).real (Ici s) ≤ f t - f s := by
    rw [sigma_Ici]
    dsimp only [f]
    linarith only [H0_support_ge X s (-t)]
  simpa only [f, neg_neg, sub_neg_eq_add] using!
    integral_call_eq measurable_id' h ht (-b)

private lemma sigma_put_aux (b : ℝ) :
    Integrable (fun x ↦ max (-(x+b)) 0) (sigma X) ∧
    ∫ x, max (-(x+b)) 0 ∂sigma X = H1 X b := by
  have h (s t : ℝ) :
      (t-s) * -(sigma X).real {x | s ≤ -x} ≤ H1 X t - H1 X s := by
    have eq : {x | s ≤ -x} = Iic (-s) := by
      ext x
      change s ≤ -x ↔ x ≤ -s
      constructor <;> intro hx <;> linarith
    rw [eq, sigma_Iic]
    unfold H1 chi
    have := H0_support_gt X (-s) t
    rw [neg_neg] at this
    linarith only [this]
  simpa only [Pi.neg_apply, sub_eq_add_neg, neg_add] using
    integral_call_eq measurable_id'.neg h (lim_H1 X) b

lemma integrable_sigma_call (b : ℝ) :
    Integrable (fun x ↦ max (x+b) 0) (sigma X) :=
  (sigma_call_aux X b).1

lemma integrable_sigma_put (b : ℝ) :
    Integrable (fun x ↦ max (-(x+b)) 0) (sigma X) :=
  (sigma_put_aux X b).1

lemma H0_eq_tors_add (b : ℝ) :
    H0 X b = cutDeg (⊥ : Cut X) + ∫ x, max (x+b) 0 ∂sigma X := by
  rw [(sigma_call_aux X b).2, add_sub_cancel]

lemma H0_eq_integral [Bundle X] (b : ℝ) :
    H0 X b = ∫ x, max (x+b) 0 ∂sigma X := by
  rw [H0_eq_tors_add, cutDeg_bot, zero_add]

lemma H1_eq_integral (b : ℝ) :
    H1 X b = ∫ x, max (-(x+b)) 0 ∂sigma X :=
  (sigma_put_aux X b).2.symm

private lemma pos_neg (x : ℝ) : max (x+0) 0 - max (-(x+0)) 0 = x := by
  rw [add_zero]
  rcases le_total 0 x with h|h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]

lemma integrable_sigma : Integrable (fun x ↦ x) (sigma X) :=
  ((integrable_sigma_call X 0).sub (integrable_sigma_put X 0)).congr
    (Eventually.of_forall pos_neg)

lemma deg_eq_tors_add : deg X = cutDeg (⊥ : Cut X) + ∫ x, x ∂sigma X := by
  have hd : deg X = H0 X 0 - H1 X 0 := by rw [H0_sub_H1, chi, zero_mul, add_zero]
  rw [hd, H0_eq_tors_add, H1_eq_integral, add_sub_assoc,
      ← integral_sub (integrable_sigma_call ..) (integrable_sigma_put ..)]
  simp only [pos_neg]

lemma deg_eq_integral [Bundle X] : deg X = ∫ x, x ∂sigma X := by
  rw [deg_eq_tors_add, cutDeg_bot, zero_add]

lemma sigma_eq_of_call [Bundle X] {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hi : Integrable (fun x ↦ x) μ)
    (h : ∀ b, H0 X b = ∫ x, max (x+b) 0 ∂μ) :
    sigma X = μ := by
  refine ext_of_integral_call (integrable_sigma X) hi fun t ↦ ?_
  simp only [sub_eq_add_neg, ← H0_eq_integral, h]

lemma slopesLE_iff_ae [Bundle X] (s : ℝ) :
    SlopesLE X s ↔ ∀ᵐ x ∂sigma X, x ≤ s := by
  rw [SlopesLE, H0_eq_integral, integral_eq_zero_iff_of_nonneg
    (by intro x; exact le_max_right _ _) (integrable_sigma_call ..)]
  simp only [EventuallyEq, Pi.zero_apply, max_eq_right_iff, ← sub_eq_add_neg, sub_nonpos]

lemma slopesGE_iff_ae (s : ℝ) :
    SlopesGE X s ↔ ∀ᵐ x ∂sigma X, s ≤ x := by
  rw [SlopesGE, H1_eq_integral, integral_eq_zero_iff_of_nonneg
    (by intro x; exact le_max_right _ _) (integrable_sigma_put ..)]
  simp only [EventuallyEq, Pi.zero_apply, max_eq_right_iff,
    neg_nonpos, ← sub_eq_add_neg, sub_nonneg]

lemma semistable_iff_ae [Bundle X] (s : ℝ) :
    Semistable X s ↔ ∀ᵐ x ∂sigma X, x = s := by
  simp only [le_antisymm_iff, eventually_and, ← slopesLE_iff_ae, ← slopesGE_iff_ae]
  exact ⟨fun h ↦ ⟨h.le,h.ge⟩, fun h ↦ ⟨h.1,h.2⟩⟩

/-- Total absolute deviation of slopes from a point `s`, in mass units.
Defined by transforms to avoid integral overhead where possible.
Includes torsion degree in `H0`. -/
def deviation (s : ℝ) : ℝ := H0 X (-s) + H1 X (-s)

lemma H0_le_deviation (s : ℝ) : H0 X (-s) ≤ deviation X s :=
  le_add_of_nonneg_right (H1_nonneg ..)

lemma H1_le_deviation (s : ℝ) : H1 X (-s) ≤ deviation X s :=
  le_add_of_nonneg_left (H0_nonneg ..)

lemma deviation_nonneg (s : ℝ) : 0 ≤ deviation X s :=
  add_nonneg (H0_nonneg ..) (H1_nonneg ..)

lemma abs_deg_sub_le_deviation (s : ℝ) :
    |deg X - s * mass X| ≤ deviation X s := by
  rw [deviation, abs_le]
  have := H0_sub_H1 X (-s)
  unfold chi at this
  constructor <;> linarith only [this, H0_nonneg X (-s), H1_nonneg X (-s)]

lemma deviation_eq_integral [Bundle X] (s : ℝ) :
    deviation X s = ∫ x, |x - s| ∂sigma X := by
  rw [deviation, H0_eq_integral, H1_eq_integral,
      ← integral_add (integrable_sigma_call ..) (integrable_sigma_put ..)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [← sub_eq_add_neg]
  rcases le_total 0 (x-s) with h|h
  · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (neg_nonpos.mpr h), add_zero]
  · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_add]

lemma integrable_sigma_abs (s : ℝ) :
    Integrable (fun x ↦ |x - s|) (sigma X) :=
  ((integrable_sigma X).sub (integrable_const s)).abs

lemma deviation_eq_zero_iff (s : ℝ) :
    deviation X s = 0 ↔ Semistable X s := by
  rw [deviation, add_eq_zero_iff_of_nonneg (H0_nonneg ..) (H1_nonneg ..)]
  exact ⟨fun h ↦ ⟨h.1,h.2⟩, fun h ↦ ⟨h.le,h.ge⟩⟩

lemma deviation_triangle (s t : ℝ) :
    deviation X s ≤ deviation X t + |s - t| * mass X := by
  unfold deviation
  rcases le_total s t with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    linarith only [H0_sub_H0_le X (neg_le_neg h), antitone_H1 X (neg_le_neg h)]
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith only [H1_sub_H1_le X (neg_le_neg h), monotone_H0 X (neg_le_neg h)]

lemma deviation_le_of_band [Bundle X] {a b : ℝ} (ha : SlopesGE X a) (hb : SlopesLE X b) :
    deviation X a ≤ (b-a)*mass X := by
  rw [deviation_eq_integral]
  have hae : ∀ᵐ x ∂sigma X, |x - a| ≤ b - a := by
    rw [slopesGE_iff_ae] at ha
    rw [slopesLE_iff_ae] at hb
    filter_upwards [ha, hb] with x h₁ h₂
    rw [abs_of_nonneg (sub_nonneg.mpr h₁)]
    exact sub_le_sub h₂ le_rfl
  have le := integral_mono_ae (integrable_sigma_abs X a) (integrable_const (b-a)) hae
  rwa [integral_const, smul_eq_mul, sigma_univ, mul_comm] at le

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H
