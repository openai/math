module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PrintMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PrintZero
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.BundleMove

/-!
# Sharpening a budget when printable to a smaller target
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

namespace Bundle
variable {R : Arith} {A B : R.Bundle} {f : Mor A.gen B.gen} {v : R.Place}
  {a b : ℝ} {D : R.Twist}

lemma Budget.sharpen (h : A.Budget B f D) (hab : a ≤ b)
    (k : v.printMap a b A (B.twist D) f = 0) :
    A.Budget B f (D - v.twist (b - a)) := by
  let C := B.twist D
  have e : (v.reduce a b).map h.lift = 0 := by
    rw [← Place.print_map v a b A _, h.map_lift]
    exact k
  have sq := v.proj_nat a b h.lift
  rw [e, Mor.seq_zero] at sq
  have m := v.proj_short hab C.obj
  have i : (A.shift v b).Integral (C.shift v a) f := by
    refine ⟨m.exact.lift m.monic _ sq, ?_⟩
    let x := m.exact.lift m.monic _ sq
    have e' := (A.shift v b).map_seq (C.shift v a) (C.shift v b) x (v.trans a b _)
    rw [v.map_trans hab C, Mor.seq_aid] at e'
    rw [← e', ExactA.lift_seq, v.map_shift_map b A C]
    exact h.map_lift
  change (A.twist (v.twist b)).Budget (B.twist D) f (v.twist a) at i
  rw [budget_twist_left, budget_twist_right] at i
  rw [show D - v.twist (b - a) = _ from ?_]
  · exact i
  · rw [sub_eq_add_neg b, v.twist_add, v.twist_neg]
    abel

lemma Budget.trim {t : ℝ} (h : A.Budget B f (D + v.twist t))
    (p : v.Printable A (B.twist D) f) :
    A.Budget B f D := by
  rcases le_total t 0 with ht | ht
  · exact h.mono (add_le_of_nonpos_right ((v.twist_mono ht).trans_eq v.twist_zero))
  rcases p with ⟨E,e,g⟩
  have g' : A.Budget (B.twist (D + v.twist t)) f (E - v.twist t) := by
    rw [budget_twist_right, show E - _ + _ = E + D by abel, ← budget_twist_right]
    exact g
  have s : (E - v.twist t).Split v (-t) := by
    simpa only [sub_eq_add_neg, zero_add] using e.split.add (Twist.split_path t).neg
  have := h.sharpen ht (g'.print_eq_zero s (by simp [width, ht]))
  simpa only [sub_zero, add_sub_cancel_right] using this

lemma printable_twist_of_le {D' : R.Twist}
    (p : v.Printable A (B.twist D) f) (k : D ≤ D') :
    v.Printable A (B.twist D') f := by
  have := p.seq ((B.integral_twist_mono k).printable v)
  rwa [show _ = f from Mor.seq_aid f] at this

lemma Budget.trim_sum {ι : Type*} {v : ι → R.Place} {t : ι → ℝ} {S : Finset ι}
    (h : A.Budget B f (D + ∑ i ∈ S, (v i).twist (t i))) (ht : ∀ i ∈ S, 0 ≤ t i)
    (p : ∀ i ∈ S, (v i).Printable A (B.twist D) f) :
    A.Budget B f D := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty, add_zero] using h
  | @insert i S ni ih =>
    rw [Finset.sum_insert ni, add_comm ((v i).twist _), ← add_assoc] at h
    simp only [Finset.forall_mem_insert] at ht p
    refine ih (h.trim (printable_twist_of_le p.left ?_)) ht.right p.right
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun j hj =>
      (v j).twist_nonneg (ht.right j hj))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
