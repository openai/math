module
public import OAI.NumberTheory.BSD.C11.B.Bounded
public import OAI.NumberTheory.BSD.Prob.Penalty.Degree

/-! # Bounded slopes after penalties -/

@[expose] public section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.Degree
open HeckeWeil.AR

variable {L : Type*} [RankLat L] {D : Degree L} {C C' : ℝ}

/-- Bound after subtracting penalties and shifting scores. The two constants
controlling the change are the shift and the total penalty mass minus the shift. -/
lemma Bounded.penalize_shift (h : D.Bounded C) (p : Penalty L) {t : ℝ}
    (hlo : p.mass - t ≤ C') (hhi : t ≤ C') :
    ((D.penalize p).shift t).Bounded (C + C') := by
  refine h.addError (by linarith [p.mass_nonneg]) (fun _ => id) ?_ ?_
  · intro x hx
    rw [d_shift (D.penalize p) hx, d_penalize D hx]
    linarith [p.cost_nonneg x, mul_le_mul_of_nonneg_right hhi (len_nonneg x)]
  · intro x hx
    rw [d_shift (D.penalize p) hx, d_shift (D.penalize p) D.reg_top,
      d_penalize D hx, d_penalize D D.reg_top, len_top]
    have hh := p.cost_sub_cost_le ⊤ x
    rw [gap_of_ge le_top, len_top] at hh
    linarith [mul_le_mul_of_nonneg_right hlo (sub_nonneg.mpr (len_le_total x))]

lemma Bounded.penalize (h : D.Bounded C) (p : Penalty L) :
    (D.penalize p).Bounded (C + p.mass) := by
  have e (F : Degree L) : F.shift 0 = F :=
    Degree.ext _ _ (fun _ => .rfl) fun _ hx => by rw [F.d_shift hx, zero_mul, add_zero]
  simpa only [e] using h.penalize_shift p (by simp) p.mass_nonneg

end OAI.NumberTheory.BSD.Degree
