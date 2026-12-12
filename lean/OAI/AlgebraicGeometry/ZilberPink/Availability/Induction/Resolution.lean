module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.ScaleHierarchy
public import OAI.AlgebraicGeometry.ZilberPink.Availability.Case
public import OAI.AlgebraicGeometry.ZilberPink.Transport.Specialization

/-! Measurement scale-resolution estimates. -/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Transport.Scale.Good

open Nonstandard RealAPI Availability

variable [M : World] [Arith M] {S : Scale} (h : S.Good)

lemma inv_price {k} (g : Huge k) : Cost k (-1) (k⁻¹) := by
  simpa [rpow_neg g.nonneg,rpow_one] using cost_rpow_rat g (-1)

include h
variable {v : ℕ}

lemma hush {z : ★ℂ} (b : cnorm z ≤ sExp (-S.C * S.k)) :
    Holds S.Error z :=
  have := h.starboard_giant
  Holds.of_le ((inv_price h.stern_gap.upper).mono (by norm_num)) (by
    rw [starboard,← exp_neg,← neg_mul]; exact b)

lemma sharpens (d : 8*v ≤ S.C) : BoundLE S.Error (sharp S.k v) := by
  intro x _ e
  have p : Cost (sExp S.k) (-(v : ℝ)) (sExp S.k ^ (-(v : ★ℝ))) := by
    simpa using cost_rpow_rat h.k.exp (-(v : ℚ))
  refine p.of_le ((e (-1/8) (by norm_num)).trans ?_)
  push_cast
  rw [starboard,rpow_def_of_pos (exp_pos _),log_exp,
      rpow_def_of_pos (exp_pos _),log_exp,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right d h.k.nonneg]

variable {β : ★ℝ} (w : β ∈ Set.Icc S.b₀ S.b₁)
include w

lemma vagueOne (x : S.Phase β) : Holds (vague S.k β 1) x.s := by
  change Cost (S.puff _) _ (cnorm _)
  rw [x.radius,rs,exp_neg]
  exact inv_price (h.puff_gap w).upper

lemma pales : BoundLE S.Error (vague S.k β 1) := by
  intro x n e
  have g := h.puff_end w
  exact (inv_price g.lower).of_le
    (by rw [← one_div,le_div_iff₀ g.lower.pos]
        exact ((g.drop (show (-1/4:ℝ) < 0 by norm_num)) n e g.lower.nonneg .self).le)

lemma risk : Mist S.Soft (S.radius β) := by
  have g := h.puff_gap w
  refine g.drop (show ((-4/5 : ℚ) : ℝ) < 0 by norm_num) (exp_pos _).le ?_
  have t := cost_rpow_rat g.upper (-4/5)
  rw [puff,rpow_def_of_pos (exp_pos _),log_exp] at t
  rw [radius,show -4 * S.k ^ β / 5 = S.k ^ β * ((-4/5 : ℚ) : ★ℝ) by push_cast; ring]
  exact t

end OAI.AlgebraicGeometry.ZilberPink.Transport.Scale.Good
