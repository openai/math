module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Fee
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.MasksCore

/-!
# Integral jet masks: global operators

See `RankAPI` for local rank/collision and `TameAPI` for estimates.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization
open P4.Masks

variable (R : Realization) [R.World] (x : ℝ) (s : PencilSlot)
variable {I I' : Type} [Fintype I] [Fintype I']
variable {T : Table s.P s.a I} {T' : Table s.P s.a I'}

lemma mask_admits_of_pays (hs : s.P.Fit) {c} {A} (h : T.Pays A c) :
    (R.mask x s T A).Admits c := by
  exact R.mask_admits_of_pays_aux x s hs h

lemma mask_admits (hs : s.P.Fit) {c} (h : T.Admissible c) (A : Set I) :
    (R.mask x s T A).Admits c :=
  R.mask_admits_of_pays x s hs (h.pays A)

variable (hs : s.P.Fit) (hT : T.Valid)
include hs hT

lemma mask_mul_zero (hT' : T'.Valid) {A : Set I} {B : Set I'}
    (h : ∀ i ∈ A, ∃ j ∉ B, T.pt i = T'.pt j ∧ T.dep i ≤ T'.dep j) :
    R.mask x s T A * R.mask x s T' B = 0 := by
  exact R.mask_mul_zero_aux x s hs hT hT' h

lemma mask_univ : R.mask x s T Set.univ = 1 := by
  exact R.mask_univ_aux x s hs hT

lemma mask_union {A B : Set I} (h : Disjoint A B) :
    R.mask x s T (A ∪ B) = R.mask x s T A + R.mask x s T B := by
  exact R.mask_union_aux x s hs hT h

lemma mask_empty : R.mask x s T ∅ = 0 := by
  simpa using (R.mask_union x s hs hT (show Disjoint (∅ : Set I) ∅ from disjoint_bot_left)).symm

lemma mask_compl (A : Set I) : R.mask x s T Aᶜ = 1 - R.mask x s T A := by
  rw [eq_sub_iff_add_eq, ← R.mask_union x s hs hT disjoint_compl_left, Set.compl_union_self,
    R.mask_univ x s hs hT]

lemma mask_mul_of_disjoint {A B : Set I} (h : Disjoint A B) :
    R.mask x s T A * R.mask x s T B = 0 :=
  R.mask_mul_zero x s hs hT hT (fun i hi => ⟨i, Set.disjoint_left.mp h hi, rfl, le_rfl⟩)

lemma mask_mul_subset {A B : Set I} (h : A ⊆ B) :
    R.mask x s T A * R.mask x s T B = R.mask x s T A := by
  have := R.mask_mul_of_disjoint x s hs hT (disjoint_compl_right.mono_left h)
  rwa [R.mask_compl x s hs hT, mul_sub, mul_one, sub_eq_zero, eq_comm] at this

lemma mask_mul (A B : Set I) :
    R.mask x s T A * R.mask x s T B = R.mask x s T (A ∩ B) := by
  have hd : Disjoint (A \ B) B := Set.disjoint_sdiff_left
  nth_rw 1 [← Set.inter_union_sdiff A B]
  rw [R.mask_union x s hs hT (hd.symm.mono_left Set.inter_subset_right), add_mul,
    R.mask_mul_subset x s hs hT Set.inter_subset_right, R.mask_mul_of_disjoint x s hs hT hd,
    add_zero]

lemma mask_biUnion {ι : Type*} (f : ι → Set I) {U : Finset ι}
    (h : (U : Set ι).PairwiseDisjoint f) :
    R.mask x s T (⋃ i ∈ U, f i) = ∑ i ∈ U, R.mask x s T (f i) := by
  classical
  induction U using Finset.induction with
  | empty => simp [R.mask_empty x s hs hT]
  | @insert i U hi ih =>
    rw [Finset.sum_insert hi, Finset.set_biUnion_insert, R.mask_union x s hs hT,
      ih (h.subset (Finset.coe_subset.mpr (Finset.subset_insert ..)))]
    rw [Set.disjoint_iUnion_right]
    intro j
    rw [Set.disjoint_iUnion_right]
    intro hj
    exact h (Finset.mem_insert_self i U) (Finset.mem_insert_of_mem hj) (ne_of_mem_of_not_mem hj hi).symm

lemma mask_iUnion {ι : Type*} [Fintype ι] (f : ι → Set I)
    (h : Pairwise fun i j => Disjoint (f i) (f j)) :
    R.mask x s T (⋃ i, f i) = ∑ i, R.mask x s T (f i) := by
  simpa using R.mask_biUnion x s hs hT f (U := Finset.univ) (fun _ _ _ _ hij => h hij)

lemma mask_sum (U : Finset I) :
    ∑ i ∈ U, R.mask x s T {i} = R.mask x s T U := by
  have h : (⋃ i ∈ U, ({i} : Set I)) = U := by ext; simp
  simpa only [h] using (R.mask_biUnion x s hs hT (fun i => {i}) (U := U)
    (fun _ _ _ _ hij => Set.disjoint_singleton.mpr hij)).symm

lemma mask_sum_eq_one : ∑ i, R.mask x s T {i} = 1 := by
  rw [R.mask_sum x s hs hT, Finset.coe_univ, R.mask_univ x s hs hT]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization
