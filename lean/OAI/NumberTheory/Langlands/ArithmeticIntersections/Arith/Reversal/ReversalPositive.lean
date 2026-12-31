module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalPlace
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Twist
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TwistDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormMap

/-!
# Reversing budgeted generic maps

The induced action on *budgets* is order-preserving: reverse and negate.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal

open scoped Ac

variable {R S : Arith} (r : Reversal R S)

/-- Twist with same orientation. -/
def positive (D : R.Twist) : S.Twist where
  form := r.scalar (-D).form
  anti := r.scalar D.form
  cancel := by rw [← scalar_add, ← Twist.form_add, neg_add_cancel, Twist.form_zero, scalar_zero]

theorem positive_mono : Monotone r.positive :=
  fun D E h => r.scalar_antitone (show (-E).form ≤ (-D).form from neg_le_neg h)

theorem positive_add (D E : R.Twist) :
    r.positive (D + E) = r.positive D + r.positive E := by
  apply Twist.ext
  change r.scalar (-(D + E)).form = r.scalar (-D).form + r.scalar (-E).form
  rw [neg_add, Twist.form_add, scalar_add]

theorem positive_deg (D : R.Twist) : (r.positive D).deg = D.deg := by
  change (r.scalar (-D).form).deg = _
  rw [scalar, Form.deg_reframe, deg_form]
  change -(-D).deg = _
  rw [Twist.deg_neg, neg_neg]

theorem budget_positive {A B : R.Bundle} {f D} (h : A.Budget B f D) :
    (r.bundle B).Budget (r.bundle A) (r.g.map f) (r.positive D) := by
  have low : (A.twist (-D)).Integral B f :=
    Bundle.budget_zero.mp (Bundle.budget_twist_left.mpr (by rwa [zero_sub, neg_neg]))
  apply Bundle.budget_form_iff.mpr
  rw [← form_form, ← form_form]
  change (r.form B.form).Integral (r.scalar (-D).form +ᵥ r.form A.form) _
  rw [← form_vadd, integral_form, ← Bundle.form_twist]
  exact (Bundle.integral_form _ _ _).mpr low

theorem Reflects.positive_twist {r : Reversal R S} {v : R.Place} {w : S.Place}
    (h : r.Reflects v w) (t : ℝ) :
    r.positive (v.twist t) = w.twist t :=
  Twist.ext (h.path_eq (neg_add_cancel t))

theorem scalar_glb {x y z : R.UnitForm} (h : IsGLB {x,y} z) :
    IsLUB {r.scalar x, r.scalar y} (r.scalar z) := by
  constructor
  · rintro p (rfl|hp)
    · exact r.scalar_antitone (h.1 (Set.mem_insert _ _))
    · obtain rfl := Set.mem_singleton_iff.mp hp
      exact r.scalar_antitone (h.1 (Set.mem_insert_of_mem _ rfl))
  · intro q hq
    rw [← r.symm.symm_scalar_scalar q]
    apply r.scalar_antitone
    apply h.2
    rintro p (rfl|hp)
    · rw [← r.symm_scalar_scalar p]; exact r.symm.scalar_antitone (hq (Set.mem_insert _ _))
    · obtain rfl := Set.mem_singleton_iff.mp hp
      rw [← r.symm_scalar_scalar p]
      exact r.symm.scalar_antitone (hq (Set.mem_insert_of_mem _ rfl))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal
