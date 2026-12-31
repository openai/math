module

public import Mathlib.Algebra.BigOperators.Group.Finset.Indicator
public import OAI.NumberTheory.Langlands.RankedBasic

/-!
# Stencils of external cuts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Sheets

open Set

variable {E : Type} [CompleteLattice E] [Ranked E]

/-- Join over indices in a set. -/
def row {E I : Type} [CompleteLattice E] (x : I → E) (s : Set I) : E :=
  ⨆ i ∈ s, x i

/-- Finite poset grid of cuts (lower sets give cuts).
Unit normalization on ambient. Weights recover lower set ranks; in
particular intersection must correspond to meet. Indices of zero
weight are allowed. -/
structure Stencil (E : Type) [CompleteLattice E] [Ranked E] where
  I : Type
  [order : PartialOrder I]
  [fin : Fintype I]
  pin : I → E
  mono : Monotone pin
  full : row pin univ = ⊤
  wt : I → ℝ
  mass {s} (h : IsLowerSet s) : rk (row pin s) = ∑ i, s.indicator wt i
  unit : rk (⊤ : E) = 1

attribute [instance] Stencil.order Stencil.fin

section
variable {L I : Type} [CompleteLattice L] {s t : Set I} {x : I → L} {i : I}

lemma row_le {z} (h : ∀ i ∈ s, x i ≤ z) : row x s ≤ z := iSup₂_le h

lemma le_row (x : I → L) (h : i ∈ s) : x i ≤ row x s := le_iSup₂ (f := fun i _ => x i) i h

lemma below {I : Type} [PartialOrder I] (i : I) : Iic i = insert i (Iio i) :=
  Set.ext fun _ => le_iff_eq_or_lt

lemma row_mono (x : I → L) (h : s ⊆ t) : row x s ≤ row x t :=
  row_le fun _ hi => le_row x (h hi)

lemma row_union (x : I → L) (s t) : row x (s ∪ t) = row x s ⊔ row x t := by
  refine le_antisymm (row_le ?_)
    (sup_le (row_mono x subset_union_left) (row_mono x subset_union_right))
  rintro i (hi|hi)
  · exact (le_row x hi).trans le_sup_left
  · exact (le_row x hi).trans le_sup_right

@[simp] lemma row_empty (x : I → L) : row x ∅ = ⊥ := by simp [row]
@[simp] lemma row_insert (x : I → L) (i) (s) :
    row x (insert i s) = x i ⊔ row x s := by
  rw [← singleton_union, row_union]
  simp [row]

variable [PartialOrder I]

lemma row_principal (m : Monotone x) (i) : row x (Iic i) = x i :=
  le_antisymm (row_le fun _ h => m h) (le_row x (mem_Iic.mpr le_rfl))

end

section
variable {I : Type} [Fintype I]

lemma tally_insert {M : Type*} [AddCommMonoid M] {s : Set I} {i} (hi : i ∉ s) (f : I → M) :
    ∑ j, (insert i s).indicator f j = f i + ∑ j, s.indicator f j := by
  classical
  have dj : Disjoint ({i} : Set I) s := by simpa
  rw [← singleton_union, indicator_union_of_disjoint dj]
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ h; simp [h]
  · simp

variable [PartialOrder I]

lemma lower_induction {P : Set I → Prop}
    (empty : P ∅)
    (step : ∀ (i : I) s, IsLowerSet s → i ∉ s → Iio i ⊆ s →
      P s → P (insert i s)) {s} (hs : IsLowerSet s) : P s := by
  let := Finite.to_wellFoundedLT (α := Set I)
  induction s using WellFoundedLT.induction with
  | ind s ih =>
    rcases s.eq_empty_or_nonempty with rfl|ne
    · exact empty
    obtain ⟨i, hi, max⟩ := (toFinite s).exists_maximalFor id s ne
    let t := s \ {i}
    have ni : i ∉ t := by simp [t]
    have lt : t < s := ⟨sdiff_subset, fun h => ni (h hi)⟩
    have low : IsLowerSet t := by
      rintro x y yx ⟨hx, nx⟩
      refine ⟨hs yx hx, fun he => ?_⟩
      obtain rfl : y = i := he
      exact nx (le_antisymm (max hx yx) yx)
    rw [← insert_eq_of_mem hi, ← insert_sdiff_singleton]
    exact step i t low ni (fun _ hj => ⟨hs (mem_Iio.mp hj).le hi, (mem_Iio.mp hj).ne⟩)
      (ih t lt low)

end

namespace Stencil
variable (S : Stencil E)

abbrev prev (i : S.I) := row S.pin (Iio i)

def Split := ∀ ⦃i j : S.I⦄, i ≤ j → i = j
def Chain := ∀ i j : S.I, i ≤ j ∨ j ≤ i

lemma prev_le (i) : S.prev i ≤ S.pin i := row_le fun _ h => S.mono (mem_Iio.mp h).le

lemma rk_pin (i) : rk (S.pin i) = S.wt i + rk (S.prev i) := by
  rw [← row_principal S.mono i, mass S (isLowerSet_Iic i), mass S (isLowerSet_Iio i),
    below i, tally_insert (by simp)]

lemma nonneg (i) : 0 ≤ S.wt i := by
  have h := rk_mono (S.prev_le i)
  rw [S.rk_pin] at h
  exact nonneg_of_le_add_left h

lemma sum : ∑ i, S.wt i = 1 := by
  simpa [S.full, S.unit] using (S.mass isLowerSet_univ).symm

instance : Nonempty S.I := by
  by_contra! em
  simpa using S.sum

include S in
lemma zero : rk (⊥ : E) = 0 := by simpa using S.mass isLowerSet_empty

lemma row_inter {s t : Set S.I} (hs : IsLowerSet s) (ht : IsLowerSet t) :
    row S.pin (s ∩ t) = row S.pin s ⊓ row S.pin t := by
  apply eq_of_le_of_rk_ge (le_inf (row_mono _ inter_subset_left) (row_mono _ inter_subset_right))
  apply le_of_eq
  rw [← add_right_inj (rk (row S.pin s ⊔ row S.pin t)), rk_sup_add_rk_inf,
    ← row_union, mass S hs, mass S ht, mass S (hs.union ht), mass S (hs.inter ht),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => congrFun (indicator_union_add_inter S.wt s t).symm i

lemma meet_edge {s : Set S.I} (hs : IsLowerSet s) {i} (hi : i ∉ s) (h : Iio i ⊆ s) :
    S.pin i ⊓ row S.pin s = S.prev i := by
  have e : Iic i ∩ s = Iio i :=
    Subset.antisymm (fun j ⟨le,g⟩ => (mem_Iic.mp le).lt_of_ne (by rintro rfl; contradiction))
      (subset_inter (fun _ l => (mem_Iio.mp l).le) h)
  rw [← row_principal S.mono i, ← S.row_inter (isLowerSet_Iic i) hs, e]

end Stencil

end OAI.NumberTheory.Langlands.BlochKato.Sheets
