module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Greedy.Maximize

/-!
# Greedy products
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Greedy

open Finset
open scoped Classical

namespace Cost

variable {I J : Type} [Fintype I] [Fintype J]

def full (S : Finset I) : Finset (I × J) := S ×ˢ univ

structure Pair (A : Cost I) (B : Cost J) (C : Cost (I × J)) : Prop where
  meet (S T) : C.cap (S ×ˢ T) = A.cap S * B.cap T
  join (S T) : C.cap (full S ∪ univ ×ˢ T) =
    A.cap S + B.cap T - A.cap S * B.cap T

variable {A : Cost I} {B : Cost J} {C : Cost (I × J)} (g : Pair A B C)
variable {p : I → ℝ} {q : J → ℝ}

/-! ### Event splitting -/

lemma Pair.full_cost (g : Pair A B C) (S) : C.cap (full S) = A.cap S := by
  simp [full, g.meet]

def mask (T : I → Finset J) (S : Finset I) : Finset (I × J) :=
  univ.filter (fun x => x.1 ∈ S ∧ x.2 ∈ T x.1)

omit [Fintype I] in
lemma cap_nn (A : Cost I) S : 0 ≤ A.cap S :=
  (A.const 0).symm.trans_le (A.mono (fun i => by dsimp [bit]; split <;> simp))

def slices (E : Finset (I × J)) (i : I) : Finset J :=
  univ.filter (fun j => (i, j) ∈ E)

@[simp] lemma whole (E : Finset (I × J)) : mask (slices E) univ = E := by
  ext; simp [mask, slices]

lemma row_sum (p : I → ℝ) (q : J → ℝ) E :
    ∑ i ∈ E, grid p q i = ∑ i, p i * ∑ j ∈ slices E i, q j := by
  rw [← bit_mass, dotProduct, Fintype.sum_prod_type]
  simp [bit, slices, grid, mul_sum, sum_filter]

include g

lemma Pair.increment (T : I → Finset J) (S) (i) :
    (A.cap (insert i S) - A.cap S) * B.cap (T i) ≤
      C.cap (mask T (insert i S)) - C.cap (mask T S) := by
  let E := mask T (insert i S)
  have l := C.cap_sub (full S) E
  have e : full S ∩ E = mask T S := by
    ext; simp [E, full, mask]; tauto
  rw [e, g.full_cost] at l
  have m := C.cap_sub (full S ∪ E) (univ ×ˢ T i)
  have u : full S ∪ E ∪ univ ×ˢ T i = full S ∪ univ ×ˢ T i := by
    ext; simp [E, full, mask]; grind
  have v : (full S ∪ E) ∩ (univ ×ˢ T i) = insert i S ×ˢ T i := by
    ext; simp [E, full, mask]; grind
  rw [u, v, g.join, g.meet, g.meet, cap_univ] at m
  unfold E at *
  linarith

lemma Pair.lower (h : A.Feasible p) (T : I → Finset J) S :
    ∑ i ∈ S, p i * B.cap (T i) ≤ C.cap (mask T S) := by
  suffices ∀ c : ℝ, (∀ i ∈ S, c ≤ B.cap (T i)) →
      ∑ i ∈ S, p i * B.cap (T i) + c * (A.cap S - ∑ i ∈ S, p i) ≤ C.cap (mask T S) by
    simpa using this 0 (fun _ _ => B.cap_nn _)
  refine S.strongInductionOn ?_
  intro s ih c lo
  rcases s.eq_empty_or_nonempty with rfl|hne
  · simpa using C.cap_nn (mask T ∅)
  obtain ⟨i, hi, least⟩ := s.exists_min_image (fun i => B.cap (T i)) hne
  refine le_trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (lo i hi) (sub_nonneg.mpr (h.event s)))) ?_
  have l := ih _ (erase_ssubset hi) _ (fun j hj => least j (mem_of_mem_erase hj))
  rw [← insert_erase hi, sum_insert (notMem_erase _ _), sum_insert (notMem_erase _ _)]
  linarith [g.increment T (s.erase i) i]

lemma Pair.product (h : A.Feasible p) (k : B.Feasible q) : C.Feasible (grid p q) := by
  apply feasible_of_event
  · exact fun _ => mul_nonneg (h.nn _) (k.nn _)
  · simp [Fintype.sum_prod_type, grid, ← mul_sum, h.one, k.one]
  · intro E
    have l := g.lower h (slices E) univ
    rw [whole] at l
    rw [row_sum]
    exact le_trans (sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (k.event _) (h.nn i)) l

variable [LinearOrder I] [Preorder J]

omit [Preorder J] in
lemma Pair.upper (b : A.Best p) (h : A.Feasible p) (T : I → Finset J) (m : Monotone T)
    (S) (upper : Upper S) :
    C.cap (mask T S) ≤ ∑ i ∈ S, p i * B.cap (T i) := by
  induction S using induction_on_min with
  | empty =>
    rw [show mask T ∅ = ∅ by ext; simp [mask], cap_empty, sum_empty]
  | insert i S gt ih =>
    have up : Upper S := by
      intro x y le a
      have t := upper le (mem_insert_of_mem a)
      exact (mem_insert.mp t).resolve_left (ne_of_gt ((gt _ a).trans_le le))
    have l := C.cap_sub (mask T S) ((insert i S) ×ˢ T i)
    have u : mask T S ∪ ((insert i S) ×ˢ T i) = mask T (insert i S) := by
      ext ⟨x, y⟩
      have aux (h : x ∈ S) (a : y ∈ T i) : y ∈ T x := m (gt _ h).le a
      simp [mask]
      grind
    have v : mask T S ∩ ((insert i S) ×ˢ T i) = S ×ˢ T i := by
      ext ⟨x, y⟩
      have aux (h : x ∈ S) (a : y ∈ T i) : y ∈ T x := m (gt _ h).le a
      simp [mask]
      grind
    have eq S (hS : Upper S) := (b S hS).antisymm (h.event S)
    have n : i ∉ S := fun a => lt_irrefl i (gt _ a)
    rw [u, v, g.meet, g.meet, eq _ upper, eq _ up, sum_insert n] at l
    rw [sum_insert n]
    linarith [ih up]

lemma Pair.best (h : A.Feasible p) (b : A.Best p) (c : B.Best q) : C.Best (grid p q) := by
  intro E up
  have m : Monotone (slices E) := by
    intro i j le k
    simp only [slices, mem_filter, mem_univ, true_and]
    exact up ⟨le, le_rfl⟩
  have s i : Upper (slices E i) := by
    intro j k le
    simp only [slices, mem_filter, mem_univ, true_and]
    exact up ⟨le_rfl, le⟩
  rw [row_sum]
  have l := g.upper b h _ m univ (fun _ _ _ _ => mem_univ _)
  rw [whole] at l
  exact l.trans (sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (c _ (s i)) (h.nn _))

end Cost

end OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Greedy
