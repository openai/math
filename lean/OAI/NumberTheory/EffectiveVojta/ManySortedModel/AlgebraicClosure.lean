module

public import OAI.NumberTheory.EffectiveVojta.ManySortedModel.Arithmetic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Algebra.Polynomial.Inductions
public import OAI.NumberTheory.EffectiveVojta.ManySortedModel.Translation

/-!
# Algebraic closedness of the interpreted field

A polynomial of positive degree has an internal representative with the same
evaluation. Transfer then gives a root.
-/

namespace OAI.NumberTheory.EffectiveVojta.ManySortedModel

open Polynomial
universe u

@[expose] public noncomputable def isAlgClosed {D : Type u} (F : Fam D)
    [∀ d, Field (F d)] [∀ d, IsAlgClosed (F d)] :
    Event fun M : ManySortedModel D =>
      ∀ [M.Basic] [M.FieldLaws F], IsAlgClosed (M.ty F) := by
  let P : Fam D :=
    { tag := .join (tag% "acf.P") F.tag
      ty := fun d => {p : Polynomial (F d) // 0 < p.degree}
      nonempty := fun d => ⟨⟨X, by rw [degree_X]; exact zero_lt_one⟩⟩ }
  at_generic M =>
  intro _ _
  let ev (q : M.ty P) (x : M.ty F) :=
    M.fn (P ⟶ₛ F ⟶ₛ F) (tag% "acf.ev") (fun d (p : P d) (x : F d) => p.1.eval x) q x
  have hC : ∀ a : M.ty F, a ≠ 0 → ∃ q, ∀ x, ev q x = a * x := by
    unfold ev
    transfer
    intro d a ha
    exact ⟨⟨C a * X, by rw [degree_C_mul_X ha]; exact zero_lt_one⟩, fun x => by simp⟩
  have hX : ∀ q, ∃ q', ∀ x, ev q' x = ev q x * x := by
    unfold ev
    transfer
    intro d p
    refine ⟨⟨p.1 * X, ?_⟩, ?_⟩
    · rw [degree_mul, degree_X]
      exact p.2.trans_le (le_add_of_nonneg_right zero_le_one)
    · simp
  have hadd : ∀ q a, ∃ q', ∀ x, ev q' x = ev q x + a := by
    unfold ev
    transfer
    intro d p a
    refine ⟨⟨p.1 + C a, ?_⟩, ?_⟩
    · rw [degree_add_eq_left_of_degree_lt (degree_C_le.trans_lt p.2)]
      exact p.2
    · simp
  have hroot : ∀ q, ∃ x, ev q x = 0 := by
    unfold ev
    transfer
    intro d q
    exact IsAlgClosed.exists_root q.1 q.2.ne'
  have lift (p : Polynomial (M.ty F)) (hp : 0 < p.degree) :
      ∃ q, ∀ x, ev q x = p.eval x := by
    refine degree_pos_induction_on p hp ?_ ?_ ?_
    · intro a ha
      simpa only [eval_mul, eval_C, eval_X] using hC a ha
    · rintro p _ ⟨q, hq⟩
      simpa only [eval_mul, eval_X, hq] using hX q
    · rintro p a _ ⟨q, hq⟩
      simpa only [eval_add, eval_C, hq] using hadd q a
  apply IsAlgClosed.of_exists_root
  intro p _ hirr
  obtain ⟨q, hq⟩ := lift p hirr.degree_pos
  simpa only [hq] using hroot q

end OAI.NumberTheory.EffectiveVojta.ManySortedModel
