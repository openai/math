module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Fan.Quad
import Mathlib.Analysis.Calculus.FDeriv.Mul

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Fan

open MeasureTheory Complex Filter Set FP
open scoped Real Topology

variable {α : Type} [Code α]

def ReadAxis (g : α → ℂ → ℂ) : Prop :=
  ∀ {β : Type} [Code β] {a : β → α} {t : β → ℝ},
      F a → AR t → AC (fun y => g (a y) (t y))

/-- Integrate a test along an affine segment of the real line. -/
theorem quad_strip {g : α → ℂ → ℂ}
    (he : ReadAxis g) {b : α → ℕ} (hb : F b)
    (hd : ∀ x z, |z.im| ≤ 1/2 → DifferentiableAt ℂ (g x) z ∧ ‖g x z‖ ≤ Real.exp (b x))
    {c d : α → ℝ} (hc : AR c) (hd' : AR d)
    (hw : ∃ w : α → ℕ, F w ∧ ∀ x, |d x| ≤ w x) :
    AC (fun x => ∫ t : ℝ in 0..1, g x ↑(d x * t + c x)) := by
  obtain ⟨w,hw,h⟩ := hw
  push_cast
  refine quad (g := fun x z => g x (d x*z + c x)) ?_
    (b := fun x => 2*w x + b x) (by with_reducible_and_instances fun_prop) ?_
  · intro β _ a t ha ht _
    simp_rw [← ofReal_mul, ← ofReal_add]
    apply he ha
    with_reducible_and_instances fun_prop
  · intro x t _ z hz
    have zi : |z.im| ≤ dist z t := by
      simpa [dist_eq_norm] using abs_im_le_norm (z-t)
    have hx := hd x (d x*z + c x) (by
      simp only [add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, abs_mul]
      refine (mul_le_mul (h x) (zi.trans hz) (abs_nonneg _) (by positivity)).trans ?_
      push_cast
      rw [← mul_div_assoc]
      apply (div_le_iff₀ (by positivity)).mpr
      linarith [Nat.cast_nonneg (α := ℝ) (b x)])
    have hf : DifferentiableAt ℂ (fun z : ℂ => d x*z + c x) z := by fun_prop
    exact ⟨hx.1.comp z hf, hx.2.trans (Real.exp_le_exp.mpr (by simp))⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Fan
