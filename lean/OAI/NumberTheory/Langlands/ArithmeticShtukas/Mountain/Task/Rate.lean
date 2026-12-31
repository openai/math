module

public import OAI.NumberTheory.Langlands.LatticeModifications.Price
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Gift
import OAI.NumberTheory.Langlands.LatticeModifications.ClockBasic

/-!
# Measurement normalization

Normalization at a slot's mask. Includes both angular/skylight scale and
physical mask mass, so the task used to measure a rate carries its own
mask and aperture parameters.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Task

open LatticeModifications

variable {F : Type} [Field F] [NumberField F]
variable (S : FieldSetup F) (τ : Task (Worth.Mask S))
variable (r t : S.Leg → ℝ) (w : S.clock.Panel → ℝ)

def rate : ℝ :=
  (Worth.mass τ.mask τ.mask * S.clock.kappa r w * (τ.a : ℝ)^S.clock.totalDim)⁻¹

lemma rate_pos (m : 0 < Worth.mass τ.mask τ.mask)
    (hw : ∀ i, 0 < w i) (ha : 0 < τ.a) : 0 < τ.rate S r w := by
  have ha' : 0 < (τ.a : ℝ) := by exact_mod_cast ha
  exact inv_pos.mpr <| mul_pos (mul_pos m (S.clock.kappa_pos r hw)) (pow_pos ha' _)

lemma rate_add : τ.rate S (r+t) w = τ.rate S r w * S.clock.vol t := by
  unfold rate
  rw [S.clock.kappa_add, div_eq_mul_inv]
  simp only [mul_inv_rev, inv_inv]
  ring

lemma rate_shift :
    τ.rate S (r+t) (fun i => w i / Real.exp (S.clock.extend t i)) = τ.rate S r w := by
  unfold rate
  rw [S.clock.kappa_shift]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Task
