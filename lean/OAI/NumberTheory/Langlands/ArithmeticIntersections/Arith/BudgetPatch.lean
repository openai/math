module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Printable
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ManyTwist
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.PrintSharpen
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TwistAway
import Mathlib.Data.Fintype.Order

/-!
# Patching budgets on two (not necessarily nested) sector partitions
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R : Arith} {ι : Type*}

namespace Twist
variable {v : R.Place}

lemma split_sum {S : Finset ι} {d : ι → R.Twist} {t : ι → ℝ}
    (h : ∀ i ∈ S, (d i).Split v (t i)) :
    (∑ i ∈ S, d i).Split v (∑ i ∈ S, t i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact split_zero
  | @insert i S ni ih =>
    rw [Finset.sum_insert ni, Finset.sum_insert ni]
    rw [Finset.forall_mem_insert] at h
    exact h.left.add (ih h.right)

lemma Split.sub {D E : R.Twist} {s t : ℝ} (h : D.Split v s) (k : E.Split v t) :
    (D - E).Split v (s - t) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact h.add k.neg
end Twist

lemma split_manyTwist [Finite ι] {v : ι → R.Place}
    (h : Pairwise fun i j => (v i).Coprime (v j)) (x) (i) :
    (manyTwist v x).Split (v i) (x i) := by
  classical
  let := Fintype.ofFinite ι
  have e : ∑ j, (if i = j then x j else 0) = x i := by simp
  rw [manyTwist_apply, ← e]
  apply Twist.split_sum
  intro j _
  split
  · subst j; exact Twist.split_path _
  · exact (h ‹_›).twist_split _

namespace Bundle
variable {A B : R.Bundle} {f : Mor A.gen B.gen}
  {κ : Type*} [Finite ι] [Finite κ]
  {v : ι → R.Place} {w : κ → R.Place} {x y : ι → ℝ}

lemma Budget.print_at {D E : R.Twist} {u : R.Place}
    (h : A.Budget B f (D + E)) (he : E.Split u 0) :
    u.Printable A (B.twist D) f :=
  (budget_twist_right.mpr (by rwa [add_comm E])).printable he

lemma Budget.patch_manyTwist (h : A.Budget B f (manyTwist v x))
    (c : ∀ t, manyTwist v (fun _ => t) = manyTwist w (fun _ => t))
    (p : ∀ j, (w j).Printable A (B.twist (manyTwist v y)) f) :
    A.Budget B f (manyTwist v y) := by
  obtain ⟨t,ht⟩ := Finite.exists_le (x - y)
  let := Fintype.ofFinite κ
  refine Budget.trim_sum (v := w) (t := fun _ => max t 0) (S := Finset.univ)
    ?_ (fun _ _ => le_max_right ..) (fun j _ => p j)
  apply h.mono
  rw [← manyTwist_apply, ← c, ← _root_.map_add]
  apply manyTwist_mono
  exact fun i => sub_le_iff_le_add'.mp ((ht i).trans (le_max_left ..))

/-- Budget certificates with good enough numbers at each pair give a
single good budget on the first partition. An initial budget supported
on that partition is assumed. -/
lemma Budget.patch_rectangle (h : A.Budget B f (manyTwist v x))
    (hv : Pairwise fun i j => (v i).Coprime (v j))
    (hw : Pairwise fun i j => (w i).Coprime (w j))
    (c : ∀ t, manyTwist v (fun _ => t) = manyTwist w (fun _ => t))
    (k : ∀ i j, ∃ z E t, A.Budget B f (E + manyTwist v z) ∧ E.Split (w j) t ∧
      z i + t ≤ y i) :
    A.Budget B f (manyTwist v y) := by
  classical
  apply h.patch_manyTwist (w := v) (fun _ => rfl)
  intro i
  choose z E t H s g using k i
  obtain ⟨M,hm⟩ := Finite.exists_le (fun p : κ × ι => z p.1 p.2 + t p.1)
  let u i' := if i = i' then y i' else M
  have hu : u i = y i := ite_eq_left rfl
  have out : A.Budget B f (manyTwist v u) := by
    apply h.patch_manyTwist c
    intro j
    let D := manyTwist v (fun _ => t j)
    apply Budget.print_at (E := E j - D)
    · apply (H j).mono
      rw [← add_sub_assoc, le_sub_iff_add_le, add_comm _ (E j), add_assoc, add_le_add_iff_left]
      unfold D
      rw [← _root_.map_add]
      apply manyTwist_mono
      intro i'
      unfold u
      split
      · subst i'; exact g j
      · exact hm (j,i')
    · unfold D; rw [c, ← sub_self (t j)]
      exact (s j).sub (split_manyTwist hw _ j)
  apply Budget.print_at (E := manyTwist v u - manyTwist v y)
  · rwa [add_sub_cancel]
  · simpa only [hu, sub_self] using (split_manyTwist hv u i).sub (split_manyTwist hv y i)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
