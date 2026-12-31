module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Masks.Relocal
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Thin.SparseSet

/-!
# Finite notch products
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Real (exp)
open scoped ContDiff

namespace Masks

open Complex hiding exp

/-- Simple-pole multiplier, on either side. -/
def Simple : Prop :=
  ∀ (U : Set ℝ) (p : ℂ), ((∀ x ∈ U, p.re < x) ∨ (∀ x ∈ U, x < p.re)) →
    Multiplier U (fun z => (z-p)⁻¹)

/-- One notch kills one frequency. -/
def notch (L u : ℝ) (z : ℂ) : ℂ :=
  let v := z - vert 0 u
  v / (v + L)

variable {L : ℝ}

theorem notch_ne (hL : 1 ≤ L) (u : ℝ) (z : ℂ) (hz : |z.re| = 1/8) :
    notch L u z ≠ 0 := by
  refine div_ne_zero (sub_ne_zero.mpr ?_) ?_
  · rintro rfl
    norm_num at hz
  · intro e
    have := congrArg re e
    simp at this
    linarith [neg_abs_le z.re]

theorem notch_zero (L u : ℝ) : notch L u (vert 0 u) = 0 := by simp [notch]

private theorem notch_le (u : ℝ) (z : ℂ) (h : 2 * |z.re| ≤ L) :
    ‖notch L u z‖ ≤ 1 := by
  dsimp only [notch]
  rw [norm_div]
  apply div_le_one_of_le₀ _ (norm_nonneg _)
  apply le_of_sq_le_sq _ (norm_nonneg _)
  have ha : |z.re| ≤ |z.re + L| := by
    apply le_trans _ (le_abs_self _)
    linarith [neg_abs_le z.re]
  rw [Complex.sq_norm, Complex.sq_norm]
  simpa [Complex.normSq_apply, ← sq] using (sq_le_sq.mpr ha)

private def bill (L : ℝ) := 64 * (|L| + L^2)

private theorem bill_nonneg (L : ℝ) : 0 ≤ bill L := by unfold bill; positivity

private theorem inv_le (hL : 1 ≤ L) (u : ℝ) (z : ℂ) (hz : |z.re| = 1/8) :
    ‖(notch L u z)⁻¹‖ ≤ exp (bill L * (1 / (1+(z.im-u)^2))) := by
  apply le_trans (le_self_pow₀ (by
    rw [norm_inv]
    exact (one_le_inv₀ (norm_pos_iff.mpr (notch_ne hL u z hz))).mpr
      (notch_le _ _ (by linarith))) (by decide : (2:ℕ) ≠ 0))
  apply le_trans _ (Real.add_one_le_exp _)
  dsimp only [notch]
  rw [inv_div, norm_div, div_pow, Complex.sq_norm, Complex.sq_norm]
  simp only [Complex.normSq_apply, add_re, sub_re, vert_re, add_im, sub_im, vert_im,
    ofReal_re, ofReal_im, add_zero, sub_zero, ← sq]
  let d := (z.im-u)^2
  have hz' : z.re^2 = (1/8)^2 := by rw [← sq_abs, hz]
  change ((z.re+L)^2 + d) / (z.re^2+d) ≤ bill L * (1/(1+d)) + 1
  have pos : 0 < z.re^2 + d := by rw [hz']; unfold d; positivity
  rw [← sub_le_iff_le_add, div_sub_one pos.ne', ← mul_div_assoc, mul_one]
  calc
    _ ≤ (|L| + L^2) / (z.re^2 + d) := by
      refine div_le_div_of_nonneg_right ?_ pos.le
      rw [abs_of_nonneg (by linarith : 0 ≤ L)]
      nlinarith [le_abs_self z.re]
    _ ≤ _ := by
      rw [div_le_div_iff₀ pos (by unfold d; positivity), bill,
        mul_comm (64 : ℝ), mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith [show 0 ≤ d from sq_nonneg _]) (by positivity)

variable {B : ℝ}

private theorem notch_m (simple : Simple) (h : B+1 ≤ L) (u : ℝ) :
    Multiplier (Set.Ioi (-(B+1))) (notch L u) := by
  have p := simple (Set.Ioi (-(B+1))) (vert 0 u - L) (.inl (fun x hx => by
    simp; linarith [Set.mem_Ioi.mp hx]))
  refine ((Multiplier.coord.sub (.const (vert 0 u))).mul p).congr (fun z _ => ?_)
  simp [notch, div_eq_mul_inv, ← sub_add]

private theorem inv_m (simple : Simple) (L u : ℝ) (b : Bool) :
    Multiplier {a | 0 < sign b * a ∧ |a| < 1} (fun z => (notch L u z)⁻¹) := by
  have p : Multiplier {a | 0 < sign b * a ∧ |a| < 1} (fun z => (z - vert 0 u)⁻¹) := by
    apply simple
    cases b
    · exact .inr (fun x hx => by simpa [sign] using hx.1)
    · exact .inl (fun x hx => by simpa [sign] using hx.1)
  refine (((Multiplier.coord.sub (.const (vert 0 u))).add (.const L)).mul p).congr
    (fun z _ => ?_)
  dsimp only [notch]
  rw [inv_div, div_eq_mul_inv]

theorem masks (simple : Simple) {X : Set ℝ} (h : Thin X) (hB : 1 ≤ B) :
    ∃ (k : ℕ) (M : ℝ), 0 ≤ M ∧ ∀ S : Finset ℝ, ↑S ⊆ X →
      ∃ m, Mask B k M m ∧ ∀ u ∈ S, m (vert 0 u) = 0 := by
  obtain ⟨C, hC, count⟩ := h
  let L := 2*B
  have hL : 1 ≤ L := by dsimp [L]; linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (bill L * C)
  refine ⟨k, 3^k, by positivity, fun S hs => ⟨fun z => ∏ u ∈ S, notch L u z,
    ⟨hB, by positivity,
      Multiplier.prod S (notch_m simple (by dsimp [L]; linarith)), ?_, ?_, ?_⟩, ?_⟩⟩
  · intro z hz
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
      (fun u _ => notch_le u z (by dsimp [L]; linarith))
  · intro b
    exact (Multiplier.prod S (fun u => inv_m simple L u b)).congr
      (fun _ _ => Finset.prod_inv_distrib _)
  · intro z hz
    refine ⟨Finset.prod_ne_zero_iff.mpr (fun u _ => notch_ne hL u z hz), ?_⟩
    rw [← Finset.prod_inv_distrib, norm_prod]
    let d := 2+|z.im|
    have d1 : 1 ≤ d := by unfold d; linarith [abs_nonneg z.im]
    calc
      _ ≤ exp (∑ u ∈ S, bill L * (1 / (1+(z.im-u)^2))) := by
        rw [Real.exp_sum]
        exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun _ _ => inv_le hL _ _ hz)
      _ ≤ exp (bill L * C * Real.log d) := by
        rw [← Finset.mul_sum, mul_assoc]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (count S hs _) (bill_nonneg L))
      _ ≤ exp (k * Real.log d) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hk.le (Real.log_nonneg d1))
      _ ≤ _ := by
        rw [Real.exp_nat_mul, Real.exp_log (by linarith), ← mul_pow]
        apply pow_le_pow_left₀ (by linarith)
        dsimp [d]
        linarith [le_max_left (1:ℝ) ‖z‖, le_max_right (1:ℝ) ‖z‖, Complex.abs_im_le_norm z]
  · intro u hu
    exact Finset.prod_eq_zero hu (notch_zero L u)

end Masks
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
