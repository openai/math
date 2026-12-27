module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed.Couple
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed

variable {R : Type*} [Ring R] {A B : Set R} {x y : R} {k l : ℕ}

/-- Sum of at most 2^k words of length at most k in the given generators. -/
def Cost (A : Set R) (x : R) (k : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (w : I → List R), x = ∑ i, (w i).prod ∧
    Fintype.card I ≤ 2^k ∧ (∀ i, (w i).length ≤ k) ∧ (∀ i, ∀ r ∈ w i, r ∈ A)

namespace Cost

theorem mono (h : Cost A x k) (hk : k ≤ l) : Cost A x l := by
  obtain ⟨I, iF, w, rfl, h₁, h₂, h₃⟩ := h
  exact ⟨I, iF, w, rfl, h₁.trans (Nat.pow_le_pow_right (by decide) hk),
    fun i => (h₂ i).trans hk, h₃⟩

theorem enlarge (h : Cost A x k) (hAB : A ⊆ B) : Cost B x k := by
  obtain ⟨I, iF, w, rfl, h₁, h₂, h₃⟩ := h
  exact ⟨I, iF, w, rfl, h₁, h₂, fun i r hr => hAB (h₃ i r hr)⟩

theorem zero : Cost A 0 0 := by
  refine ⟨Empty, inferInstance, Empty.elim, ?_⟩
  simp

theorem one : Cost A 1 0 := by
  refine ⟨Unit, inferInstance, fun _ => [], ?_⟩
  simp

theorem gen (hx : x ∈ A) : Cost A x 1 := by
  refine ⟨Unit, inferInstance, fun _ => [x], ?_⟩
  simp [hx]

theorem add (hx : Cost A x k) (hy : Cost A y l) :
    Cost A (x+y) (max k l + 1) := by
  obtain ⟨I, iF, u, rfl, h₁, h₂, h₃⟩ := hx.mono (le_max_left k l)
  obtain ⟨J, jF, v, rfl, g₁, g₂, g₃⟩ := hy.mono (le_max_right k l)
  refine ⟨I ⊕ J, inferInstance, Sum.elim u v, ?_, ?_, ?_, ?_⟩
  · rw [Fintype.sum_sum_type]
    rfl
  · rw [Fintype.card_sum, pow_succ, Nat.mul_two]
    exact Nat.add_le_add h₁ g₁
  · rintro (i|j)
    · exact Nat.le_succ_of_le (h₂ i)
    · exact Nat.le_succ_of_le (g₂ j)
  · rintro (i|j)
    · exact h₃ i
    · exact g₃ j

theorem mul (hx : Cost A x k) (hy : Cost A y l) :
    Cost A (x*y) (k+l) := by
  obtain ⟨I, iF, u, rfl, h₁, h₂, h₃⟩ := hx
  obtain ⟨J, jF, v, rfl, g₁, g₂, g₃⟩ := hy
  refine ⟨I × J, inferInstance, fun ij => u ij.1 ++ v ij.2, ?_, ?_, ?_, ?_⟩
  · rw [Fintype.sum_mul_sum, Fintype.sum_prod_type]
    simp only [List.prod_append]
  · rw [Fintype.card_prod, pow_add]
    exact Nat.mul_le_mul h₁ g₁
  · intro ij
    rw [List.length_append]
    exact Nat.add_le_add (h₂ _) (g₂ _)
  · intro ij r hr
    exact (List.mem_append.mp hr).elim (h₃ _ _) (g₃ _ _)

theorem neg (hx : Cost A x k) (hm : -1 ∈ A) : Cost A (-x) (k+1) := by
  rw [← mul_neg_one]
  exact hx.mul (gen hm)

theorem sub (hx : Cost A x k) (hy : Cost A y l) (hm : -1 ∈ A) :
    Cost A (x-y) (max k l + 2) := by
  rw [sub_eq_add_neg]
  exact (hx.add (hy.neg hm)).mono (by omega)

theorem pow (hx : Cost A x k) (n : ℕ) : Cost A (x^n) (n*k) := by
  induction n with
  | zero => rw [pow_zero, zero_mul]; exact one
  | succ n ih => rw [pow_succ, Nat.succ_mul]; exact ih.mul hx

theorem in_subring (hx : Cost A x k) {U : Subring R} (hu : A ⊆ (U : Set R)) :
    x ∈ U := by
  obtain ⟨I, iF, w, rfl, _, _, h⟩ := hx
  exact sum_mem fun i _ => list_prod_mem fun r hr => hu (h i r hr)

theorem update {p s : R} (hp : Cost A p 1) (hx : Cost A x k) (hs : Cost A s 0)
    (hm : -1 ∈ A) : Cost A (upd p x s) (k+5) :=
  ((hs.mul hp).add ((hp.mul hx).mul (one.sub hp hm))).mono (by omega)

end Cost

theorem cost_prep {T : ℕ → R} (hm : -1 ∈ A) {n : ℕ} (h : ∀ i ≤ n, T i ∈ A) :
    Cost A (prep T n) (5*n+1) := by
  induction n with
  | zero => exact Cost.gen (h 0 le_rfl)
  | succ n ih =>
    rw [prep]
    have h' := ih (fun i hi => h i (Nat.le_succ_of_le hi))
    exact ((Cost.gen (h _ le_rfl)).update h' Cost.one hm).mono (by omega)

theorem Couple.cost_G (S : Couple R) (hm : -1 ∈ A) {n : ℕ}
    (hp : ∀ i ≤ n, S.P i ∈ A) (hh : ∀ i ≤ n, S.H i ∈ A) :
    Cost A (S.G n) (8*n+13) := by
  have hyz : Cost A (S.Y n) (8*n+1) ∧ Cost A (S.Z n) (8*n+1) := by
    induction n with
    | zero => exact ⟨Cost.gen (hh 0 le_rfl), Cost.zero.mono (by omega)⟩
    | succ n ih =>
      obtain ⟨hy, hz⟩ := ih (fun i hi => hp i (Nat.le_succ_of_le hi))
        (fun i hi => hh i (Nat.le_succ_of_le hi))
      rw [Y_succ, Z_succ]
      constructor
      · have h := fun i hi => (Cost.gen (hp i hi)).update hz Cost.zero hm
        exact (hy.add ((h _ le_rfl).sub (h _ (Nat.le_succ n)) hm)).mono (by omega)
      · have h := fun i hi => (Cost.gen (hh i hi)).update hy Cost.one hm
        exact (hz.add ((h _ le_rfl).sub (h _ (Nat.le_succ n)) hm)).mono (by omega)
  have h₁ := (Cost.gen (hh n le_rfl)).update hyz.1 Cost.one hm
  exact ((Cost.gen (hp n le_rfl)).update (h₁.sub hyz.2 hm) Cost.one hm).mono (by omega)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed
