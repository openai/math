module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Protocol
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Elementary finite probability for compression

Work with distributions of full support.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Classical Finset

namespace BSD.P2.Protocol

structure Dist (α : Type) [Fintype α] where
  mass : α → ℝ
  pos : ∀ a, 0 < mass a
  total : ∑ a, mass a = 1

namespace Dist
variable {α β : Type} [Fintype α] (p : Dist α)

def pr (P : α → Prop) : ℝ := event p.mass P

lemma pr_congr {P Q : α → Prop} (h : ∀ x, P x ↔ Q x) : p.pr P = p.pr Q := by
  rw [show P = Q from funext fun x => propext (h x)]

lemma pr_mono {P Q : α → Prop} (h : ∀ x, P x → Q x) : p.pr P ≤ p.pr Q := by
  apply sum_le_sum
  intro x _
  split
  · rw [_root_.ite_eq_left (h x ‹_›)]
  · split
    · exact (p.pos x).le
    · exact le_rfl

@[simp] lemma pr_true : p.pr (fun _ => True) = 1 := by simp [pr, event, total]

@[simp] lemma pr_false : p.pr (fun _ => False) = 0 := by simp [pr, event]

@[simp] lemma pr_single (x : α) : p.pr (· = x) = p.mass x := by
  unfold pr event
  -- handle Decidable equality
  rw [sum_eq_single x]
  · rw [_root_.ite_eq_left rfl]
  · exact fun _ _ ne => _root_.ite_eq_right ne
  · simp

lemma pr_nonneg (P : α → Prop) : 0 ≤ p.pr P := by
  rw [← p.pr_false]
  exact p.pr_mono fun _ => False.elim

lemma pr_le_one (P : α → Prop) : p.pr P ≤ 1 := by
  rw [← p.pr_true]
  exact p.pr_mono fun _ _ => trivial

lemma mass_le_one (x : α) : p.mass x ≤ 1 := by
  rw [← pr_single]
  exact pr_le_one ..

lemma pr_pos {P : α → Prop} (x : α) (h : P x) : 0 < p.pr P := by
  refine (p.pos x).trans_le ?_
  rw [← pr_single]
  exact p.pr_mono fun _ e => e.symm ▸ h

lemma pr_exists [Fintype β] (P : β → α → Prop) :
    p.pr (fun x => ∃ b, P b x) ≤ ∑ b, p.pr (P b) := by
  unfold pr event
  rw [sum_comm]
  refine sum_le_sum fun x _ => ?_
  split
  · next h =>
    obtain ⟨b,hb⟩ := h
    refine le_trans ?_ (single_le_sum (fun _ _ => ite_nonneg (p.pos x).le le_rfl) (mem_univ b))
    rw [_root_.ite_eq_left hb]
  · exact sum_nonneg fun _ _ => ite_nonneg (p.pos x).le le_rfl

lemma sum_pr_fiber (s : Finset β) (f : α → β) (P : α → Prop) :
    ∑ b ∈ s, p.pr (fun x => P x ∧ f x = b) =
      p.pr (fun x => P x ∧ f x ∈ s) := by
  unfold pr event
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : P x
  · simp [h]
  · simp [h]

lemma pr_map [Fintype β] (f : α → β) (q : Dist β)
    (h : ∀ b, p.pr (fun x => f x = b) = q.mass b)
    (P : β → Prop) :
    p.pr (fun x => P (f x)) = q.pr P := by
  calc
    _ = ∑ b, p.pr (fun x => P (f x) ∧ f x = b) := by
      rw [sum_pr_fiber]
      simp
    _ = _ := by
      refine sum_congr rfl fun b _ => ?_
      split <;> rename_i hb
      · rw [← h]
        exact p.pr_congr fun x => and_iff_right_of_imp (fun e => e.symm ▸ hb)
      · rw [← p.pr_false]
        exact p.pr_congr fun x => iff_false_intro fun ⟨hx,e⟩ => hb (e ▸ hx)

def avg (f : α → ℝ) : ℝ := ∑ x, p.mass x * f x

lemma avg_const (r : ℝ) : p.avg (fun _ => r) = r := by
  rw [avg, ← sum_mul, total, one_mul]

lemma avg_sub (f g : α → ℝ) :
    p.avg (fun x => f x - g x) = p.avg f - p.avg g := by
  simp only [avg, mul_sub, sum_sub_distrib]

lemma avg_sum [Fintype β] (f : β → α → ℝ) :
    p.avg (fun x => ∑ b, f b x) = ∑ b, p.avg (f b) := by
  unfold avg
  simp_rw [mul_sum]
  exact sum_comm

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type}
  [∀ i, Fintype (X i)] (P : ∀ i, Dist (X i))

def pi : Dist (∀ i, X i) where
  mass x := ∏ i, (P i).mass (x i)
  pos x := prod_pos fun i _ => (P i).pos _
  total := by
    rw [← Fintype.prod_sum]
    simp [total]

lemma pr_pi (Q : ∀ i, X i → Prop) :
    (pi P).pr (fun x => ∀ i, Q i (x i)) = ∏ i, (P i).pr (Q i) := by
  unfold pr event
  rw [Fintype.prod_sum]
  simp [prod_ite_zero, pi]

lemma pr_apply (j : ι) (Q : X j → Prop) :
    (pi P).pr (fun x => Q (x j)) = (P j).pr Q := by
  let R (i : ι) (x : X i) : Prop := ∀ h : i = j, Q (h ▸ x)
  have r (x : ∀ i, X i) : Q (x j) ↔ ∀ i, R i (x i) := by
    constructor
    · rintro h i rfl
      exact h
    · exact fun h => h j rfl
  rw [pr_congr _ r, pr_pi, prod_eq_single j]
  · simp [R]
  · intro i _ h
    simp [R, h]
  · simp

def block (n : ℕ) : Dist (Fin n → α) := pi fun _ => p

end Dist
end BSD.P2.Protocol

end OAI.NumberTheory.BirchSwinnertonDyer
