module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.RectSector
public import Mathlib.Data.Fintype.BigOperators

/-!
# Sector complexity

Single interval; definition of Boolean test cost and decomposition
into few rectangular cells.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.P4


variable {ι : Type*} {I : Finset ι} {s t : Set (ι → ℝ)} {i j : ι} {m n : ℕ}

/-- A single interval test on time difference. -/
def IntervalSector (I : Finset ι) (s : Set (ι → ℝ)) : Prop :=
  ∃ i ∈ I, ∃ j ∈ I, ∃ u v, RectSector.Wall u ∧ RectSector.Wall v ∧
    s = {t | t i - t j ∈ u ∧ t j - t i ∈ v}

namespace IntervalSector

lemma rectSector (h : IntervalSector I s) : RectSector I s := by
  obtain ⟨i,hi,j,hj,u,v,hu,hv,rfl⟩ := h
  exact RectSector.inter (.wall hi hj hu) (.wall hj hi hv)

lemma isSector (h : IntervalSector I s) : IsSector I s := h.rectSector.isSector

variable (hi : i ∈ I) (hj : j ∈ I)
include hi

lemma univ : IntervalSector I Set.univ :=
  ⟨i,hi,i,hi,_,_,.univ,.univ,by simp⟩

lemma empty : IntervalSector I ∅ :=
  ⟨i,hi,i,hi,_,_,.Iio 0,.univ,by simp⟩

include hj

lemma wall {u} (h : RectSector.Wall u) :
    IntervalSector I {t | t i - t j ∈ u} :=
  ⟨i,hi,j,hj,_,_,h,.univ,by simp⟩

lemma le (a : ℝ) : IntervalSector I {t | t i - t j ≤ a} := wall hi hj (.Iic a)
lemma lt (a : ℝ) : IntervalSector I {t | t i - t j < a} := wall hi hj (.Iio a)


lemma Icc (a b : ℝ) : IntervalSector I {t | t i - t j ∈ Set.Icc a b} := by
  refine ⟨i,hi,j,hj,_,_,.Iic b,.Iic (-a),?_⟩
  ext t
  simp only [_root_.Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_Iic]
  rw [and_comm]
  refine and_congr .rfl ?_
  rw [← neg_le_neg_iff, neg_sub]

lemma Ico (a b : ℝ) : IntervalSector I {t | t i - t j ∈ Set.Ico a b} := by
  refine ⟨i,hi,j,hj,_,_,.Iio b,.Iic (-a),?_⟩
  ext t
  simp only [_root_.Set.mem_ofPred_eq, Set.mem_Ico, Set.mem_Iio, Set.mem_Iic]
  rw [and_comm]
  refine and_congr .rfl ?_
  rw [← neg_le_neg_iff, neg_sub]

lemma Ioc (a b : ℝ) : IntervalSector I {t | t i - t j ∈ Set.Ioc a b} := by
  refine ⟨i,hi,j,hj,_,_,.Iic b,.Iio (-a),?_⟩
  ext t
  simp only [_root_.Set.mem_ofPred_eq, Set.mem_Ioc, Set.mem_Iic, Set.mem_Iio]
  rw [and_comm]
  refine and_congr .rfl ?_
  rw [← neg_lt_neg_iff, neg_sub]

lemma Ioo (a b : ℝ) : IntervalSector I {t | t i - t j ∈ Set.Ioo a b} := by
  refine ⟨i,hi,j,hj,_,_,.Iio b,.Iio (-a),?_⟩
  ext t
  simp only [_root_.Set.mem_ofPred_eq, Set.mem_Ioo, Set.mem_Iio]
  rw [and_comm]
  refine and_congr .rfl ?_
  rw [← neg_lt_neg_iff, neg_sub]

end IntervalSector

/-- Decided using these endpoints (weak upper tests, both
orientations). -/
def Walls (I : Finset ι) (s : Set (ι → ℝ)) (d : Finset ℝ) : Prop :=
  ∀ ⦃x y : ι → ℝ⦄, (∀ i ∈ I, ∀ j ∈ I, ∀ a ∈ d,
    x i - x j ≤ a ↔ y i - y j ≤ a) → (x ∈ s ↔ y ∈ s)

/-- A budget on the number of distinct endpoints.
Includes arbitrary Boolean combinations on a fixed test set. -/
def WallBudget (I : Finset ι) (s : Set (ι → ℝ)) (n : ℕ) : Prop :=
  ∃ d, d.card ≤ n ∧ Walls I s d

namespace WallBudget

lemma mono (h : WallBudget I s n) (b : n ≤ m) : WallBudget I s m :=
  let ⟨_,a,h⟩ := h; ⟨_,a.trans b,h⟩
lemma empty : WallBudget I ∅ n :=
  ⟨∅,by simp,fun _ _ _ => .rfl⟩


lemma compl (h : WallBudget I s n) : WallBudget I (sᶜ) n :=
  let ⟨_,a,h⟩ := h; ⟨_,a,fun _ _ e => not_congr (h e)⟩

lemma univ : WallBudget I Set.univ n := by
  simpa using compl (empty (I:=I) (n:=n))

lemma inter (h : WallBudget I s n) (k : WallBudget I t m) :
    WallBudget I (s ∩ t) (n+m) :=
  let ⟨d,a,h⟩ := h; let ⟨e,b,k⟩ := k
  ⟨_,(Finset.card_union_le d e).trans (Nat.add_le_add a b),fun _ _ r => and_congr
    (h fun _ hi _ hj _ p => r _ hi _ hj _ (Finset.mem_union_left _ p))
    (k fun _ hi _ hj _ p => r _ hi _ hj _ (Finset.mem_union_right _ p))⟩

lemma biInter {α : Type*} {d : Finset α} {s : α → Set (ι → ℝ)}
    (h : ∀ i ∈ d, WallBudget I (s i) n) :
    WallBudget I (⋂ i ∈ d, s i) (d.card * n) := by
  classical
  induction d using Finset.induction with
  | empty => simpa using univ (I:=I) (n:=0)
  | insert i d hi ih =>
    rw [Finset.set_biInter_insert, Finset.card_insert_of_notMem hi, add_mul, one_mul, add_comm]
    exact (h _ (by simp)).inter (ih fun j hj => h j (by simp [hj]))

lemma le (hi : i ∈ I) (hj : j ∈ I) (a : ℝ) :
    WallBudget I {t | t i - t j ≤ a} 1 :=
  ⟨{a},by simp,fun _ _ r => r _ hi _ hj _ (by simp)⟩

lemma wall (hi : i ∈ I) (hj : j ∈ I) {u} (h : RectSector.Wall u) :
    WallBudget I {t | t i - t j ∈ u} 1 := by
  cases h with
  | univ => exact univ
  | Iic => exact le hi hj _
  | Iio a =>
    have e (t : ι → ℝ) : -a < t j - t i ↔ t i - t j < a := by
      rw [← neg_lt_neg_iff, neg_sub, neg_neg]
    simpa only [_root_.Set.compl_ofPred,not_le,e,Set.mem_Iio] using (le hj hi (-a)).compl

end WallBudget

lemma IntervalSector.budget (h : IntervalSector I s) : WallBudget I s 2 := by
  obtain ⟨i,hi,j,hj,u,v,hu,hv,rfl⟩ := h
  exact (WallBudget.wall hi hj hu).inter (.wall hj hi hv)

lemma RectSector.budget (h : RectSector I s) : WallBudget I s (I.card * I.card) := by
  obtain ⟨_,h,rfl⟩ := h
  simp_rw [_root_.Set.ofPred_forall]
  rw [show I.card * I.card = I.card * (I.card * 1) by simp]
  exact .biInter (fun _ hi => .biInter fun _ hj => .wall hi hj (h _ _))

lemma IsSector.exists_budget (h : IsSector I s) : ∃ n, WallBudget I s n := by
  induction h with
  | le hi hj a => exact ⟨_,.le hi hj _⟩
  | empty => exact ⟨0,.empty⟩
  | compl _ ih => exact ⟨_,ih.choose_spec.compl⟩
  | inter _ _ h k => exact ⟨_,h.choose_spec.inter k.choose_spec⟩

namespace Walls

variable {d : Finset ℝ}

/-- Number of tests hit. -/
def score (d : Finset ℝ) (x : ℝ) : Fin (d.card+1) :=
  ⟨_,Nat.lt_succ_of_le (Finset.card_filter_le d (x ≤ ·))⟩

private lemma filter_eq {x y : ℝ} (h : score d x = score d y) (e : y ≤ x) :
    d.filter (x ≤ ·) = d.filter (y ≤ ·) :=
  Finset.eq_of_subset_of_card_le
    (Finset.monotone_filter_right _ (fun _ _ => le_trans e))
    (congr_arg Fin.val h).ge

lemma score_eq {x y : ℝ} :
    score d x = score d y ↔ ∀ a ∈ d, (x ≤ a ↔ y ≤ a) := by
  refine ⟨fun h a ha => ?_, fun h => Fin.ext (congr_arg Finset.card (Finset.filter_congr h))⟩
  have k : d.filter (x ≤ ·) = d.filter (y ≤ ·) :=
    (le_total y x).elim (filter_eq h) (fun e => (filter_eq h.symm e).symm)
  simpa [ha] using (Finset.ext_iff.mp k a)

def tag (I : Finset ι) (d : Finset ℝ) (x : ι → ℝ) : I × I → Fin (d.card+1) :=
  fun p => score d (x p.1 - x p.2)

lemma tag_eq {x y} : tag I d x = tag I d y ↔
    ∀ i ∈ I, ∀ j ∈ I, ∀ a ∈ d, (x i - x j ≤ a ↔ y i - y j ≤ a) := by
  simp [funext_iff,tag,score_eq]


lemma rect (x) : RectSector I {y | tag I d y = tag I d x} := by
  simp_rw [tag_eq, _root_.Set.ofPred_forall]
  refine .biInter fun i hi => .biInter fun j hj => .biInter fun a _ => ?_
  by_cases e : x i - x j ≤ a
  · simp only [e,iff_true]
    exact .le hi hj a
  · simp only [e,iff_false,not_le]
    exact .gt hi hj a

end Walls

namespace WallBudget
open Walls

lemma cells (h : WallBudget I s n) :
    ∃ d : Finset (Set (ι → ℝ)), d.card ≤ (n+1) ^ (I.card * I.card) ∧
      (∀ u ∈ d, RectSector I u) ∧
      (d : Set (Set (ι → ℝ))).PairwiseDisjoint id ∧ (⋃ u ∈ d, u) = s := by
  classical
  obtain ⟨d,b,h⟩ := h
  let T := tag I d
  let e := (T '' s).toFinset
  let U t := {x | T x = t}
  refine ⟨e.image U, Finset.card_image_le.trans (((Finset.card_le_univ _)).trans ?_),
    ?_,?_,?_⟩
  · simp
    gcongr
  · intro u hu
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨x,hx,rfl⟩ := Set.mem_toFinset.mp ht
    exact rect x
  · intro u hu v hv ne
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨t',_,rfl⟩ := Finset.mem_image.mp hv
    refine Set.disjoint_left.mpr ?_
    rintro x rfl rfl
    exact ne rfl
  · ext x
    simp only [Set.mem_iUnion,Finset.mem_image]
    constructor
    · rintro ⟨_,⟨t,ht,rfl⟩,a⟩
      obtain ⟨y,hy,rfl⟩ := Set.mem_toFinset.mp ht
      exact (h (tag_eq.mp a)).mpr hy
    intro hx
    exact ⟨_,⟨T x,Set.mem_toFinset.mpr ⟨x,hx,rfl⟩,rfl⟩,rfl⟩

lemma isSector (h : WallBudget I s n) : IsSector I s := by
  obtain ⟨d,_,r,_,e⟩ := h.cells
  rw [← e]
  exact .biUnion (fun u hu => (r u hu).isSector)

end WallBudget
end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
