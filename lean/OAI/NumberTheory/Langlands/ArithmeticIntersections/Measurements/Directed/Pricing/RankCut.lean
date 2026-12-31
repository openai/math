module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Label

/-!
# Rank-cut estimates
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

open Filter Real
open scoped Ac Topology

variable {C : Ac.{0}} [Tensor C] {k : Kit C}

section
variable {W X Y Z : C}

/-- Rank bound witnessed by an explicit intermediate object. -/
def Through (k : Kit C) (f : Mor X Y) (r : ℝ) : Prop :=
  ∃ Z : C, k.rank Z ≤ r ∧ ∃ i : Mor X Z, ∃ j : Mor Z Y, f = i ≫ₐ j

lemma through_middle (k : Kit C) (f : Mor X Y) (g : Mor Y Z) :
    Through k (f ≫ₐ g) (k.rank Y) :=
  ⟨_,le_rfl,f,g,rfl⟩

lemma through_src (k : Kit C) (f : Mor X Y) : Through k f (k.rank X) := by
  simpa using through_middle k (aid X) f

lemma through_tgt (k : Kit C) (f : Mor X Y) : Through k f (k.rank Y) := by
  simpa using through_middle k f (aid Y)

lemma through_zero (k : Kit C) (X Y) : Through k (0 : Mor X Y) 0 :=
  ⟨0,k.rank_zero.le,0,0,by simp⟩

namespace Through

variable {r s : ℝ} {f : Mor X Y}

lemma mono (h : Through k f r) (hrs : r ≤ s) : Through k f s :=
  let ⟨_,a,h⟩ := h
  ⟨_,a.trans hrs,h⟩

lemma nonneg (h : Through k f r) : 0 ≤ r :=
  let ⟨_,a,_⟩ := h
  (k.rank_nonneg _).trans a

lemma pre (h : Through k f r) (g : Mor Z X) : Through k (g ≫ₐ f) r := by
  obtain ⟨_,a,i,j,rfl⟩ := h
  exact ⟨_,a,_,_,(Mor.seq_assoc ..).symm⟩

lemma post (h : Through k f r) (g : Mor Y Z) : Through k (f ≫ₐ g) r := by
  obtain ⟨_,a,i,j,rfl⟩ := h
  exact ⟨_,a,_,_,Mor.seq_assoc ..⟩

lemma tensor (h : Through k f r) {g : Mor W Z} (l : Through k g s) :
    Through k (f ⊗ₐ g) (r*s) := by
  have hn := h.nonneg
  obtain ⟨_,a,_,_,rfl⟩ := h
  obtain ⟨_,b,_,_,rfl⟩ := l
  refine ⟨_,?_,_,_,tMap_seq ..⟩
  rw [k.rank_tensor]
  exact mul_le_mul a b (k.rank_nonneg _) hn

lemma add (h : Through k f r) {g : Mor X Y} (l : Through k g s) :
    Through k (f+g) (r+s) := by
  obtain ⟨_,a,_,_,rfl⟩ := h
  obtain ⟨_,b,_,_,rfl⟩ := l
  refine ⟨_,?_,_,_,(bip.lift_desc ..).symm⟩
  rw [k.rank_bip]
  exact add_le_add a b

lemma finsum {J : Type} [Finite J] {f : J → Mor X Y}
    (hf : ∀ j, Through k (f j) r) :
    Through k (∑ᶠ j, f j) (Nat.card J*r) := by
  classical
  let := Fintype.ofFinite J
  have h (s : Finset J) : Through k (∑ j ∈ s, f j) (s.card*r) := by
    induction s using Finset.induction with
    | empty => simpa using through_zero k X Y
    | insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.card_insert_of_notMem hj, Nat.cast_add,
        Nat.cast_one, add_mul, one_mul, add_comm (_ * _)]
      exact (hf j).add ih
  rw [Nat.card_eq_fintype_card, finsum_eq_sum_of_fintype]
  simpa using h Finset.univ

end Through
end

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing
