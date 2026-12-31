module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.StripFlag
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Twist

/-!
# Testing budgets on strip offers
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization

open scoped Ac
open Place

variable {R : Arith} {v : R.Place} (s : Specialization v) [s.Good]
  {A B : R.Bundle}

theorem strip_twist (a b : ℝ) (A : R.Bundle) (D : R.Twist) (X : A.Cut) :
    (s.strip a b (A.twist D) X).form = D.form +ᵥ (s.strip a b A X).form := by
  have g := s.reframe_strip a b (A.tensor D.form.rep) (A.twist D) (tRUnit A.gen)
    (Bundle.reframe_form ..) (X.tensor ⊤)
  erw [← s.strip_tensor_zero, Sb.runit_push_tensor] at g
  rw [← g, Lat.form_tensor, Lat.form_zero, Form.form_rep, Form.vadd_def']


variable {s}

/-- Checking a budget on strip offers, with local level increase k
(hence local budget decreases by k). -/
theorem Offered.budget {x : v.Lat A} {y : v.Lat B} {ox : ℝ → A.Cut → Prop}
    {f : Mor A.gen B.gen} {D : R.Twist} {b k : ℝ}
    (hx : s.Offered x ox) (h : A.Budget B f D)
    (step : ∀ t X, ox t X → t ≤ b ∧ s.Wins y (t+k) (f.push X)) :
    x.form.rep.Budget y.form.rep f (D + v.twist (-k)) := by
  rw [Bundle.budget_form_iff, Form.form_rep, Form.form_rep, Twist.form_add, add_vadd]
  let z := BT.shift y (-k)
  change x.form.Integral (D.form +ᵥ z.form) f
  obtain ⟨a,ha⟩ := z.exists_scalar_le
  refine hx (fun w => w.form.Integral (D.form +ᵥ z.form) f)
    (fun u v huv hv => ?_) (fun _ _ => Form.Integral.of_lub (Lat.isLUB_form ..))
    (b-a) ?_
  · simpa only [Mor.aid_seq] using Form.Integral.seq ((Form.le_iff ..).mp huv) hv
  intro t X ho
  obtain ⟨ht,w⟩ := step t X ho
  have wz : s.Wins z t (f.push X) := by simpa using w.shift (-k)
  have le := wz.strip_le (a := t-(b-a)) ((Lat.scalar_mono (by linarith)).trans ha)
  have h₀ := s.integral_strip_generic (t-(b-a)) t A (B.twist D) (X := X) h le_rfl
  rw [strip_twist] at h₀
  simpa only [Mor.seq_aid] using h₀.seq ((Form.le_iff ..).mp (Form.vadd_mono le_rfl le))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization
