module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat

namespace Collision
open Finset

/-!
Indexing the intermediate basis and the wires by partitions, represented as
multisets of naturals `j` (the part is `j+1`), cut off by energy.
-/

def energy : Multiset ℕ →+ ℕ where
  toFun l := (l.map (·+1)).sum
  map_zero' := rfl
  map_add' := by simp

@[simp] lemma energy_cons (j : ℕ) (l : Multiset ℕ) :
    energy (j ::ₘ l) = (j+1) + energy l := by simp [energy]; omega

abbrev States (e : ℕ) := {l : Multiset ℕ // energy l ≤ e}

lemma card_le_energy (l : Multiset ℕ) : l.card ≤ energy l := by simp [energy]

lemma count_ge_energy {l : Multiset ℕ} {j : ℕ} (hj : energy l ≤ j) :
    l.count j = 0 := by
  induction l using Multiset.induction_on with
  | empty => simp
  | cons i l ih =>
    rw [energy_cons] at hj
    rw [Multiset.count_cons, ih (by omega), _root_.ite_eq_right (by omega)]

def counts (e : ℕ) : States e ↪ (Fin e → Fin (e+1)) where
  toFun l j := ⟨l.val.count j.val, Nat.lt_succ_of_le ((Multiset.count_le_card ..).trans
    ((card_le_energy _).trans l.property))⟩
  inj' := by
    intro a b h
    refine Subtype.ext ?_
    ext j
    by_cases hj : j < e
    · exact congrArg Fin.val (congrFun h ⟨j,hj⟩)
    · simp [count_ge_energy (a.property.trans (not_lt.mp hj)),
        count_ge_energy (b.property.trans (not_lt.mp hj))]

instance statesFinite (e : ℕ) : Fintype (States e) :=
  Fintype.ofInjective (counts e) (counts e).injective

instance (e : ℕ) : Nonempty (States e) := ⟨⟨0, by simp⟩⟩

def N (e : ℕ) := Fintype.card (States e)

lemma N_pos (e : ℕ) : 0 < N e := Fintype.card_pos

lemma N_mono : Monotone N := fun _ e h =>
  Fintype.card_le_of_injective (fun l => ⟨l.1,l.2.trans h⟩)
    (fun _ _ h => Subtype.ext (congrArg (fun l : States e => l.val) h))

def part : ℕ → Multiset ℕ
  | 0 => 0
  | j+1 => j ::ₘ 0

@[simp] lemma energy_part (k : ℕ) : energy (part k) = k := by cases k <;> simp [part, energy]

section Bag
variable {ι : Type*} [Fintype ι]

def bag (k : ι → ℕ) := ∑ i, part (k i)

lemma energy_bag (k : ι → ℕ) : energy (bag k) = ∑ i, k i := by simp [bag]

lemma count_bag (k : ι → ℕ) (j : ℕ) :
    (bag k).count j = ∑ i, if k i = j+1 then 1 else 0 := by
  unfold bag
  generalize (univ : Finset ι) = s
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi, Multiset.count_add, ih]
    cases k i <;> simp [part, Multiset.count_singleton, eq_comm]

variable {R : Type*} [CommMonoid R]

def arr (F : ℕ → R) (n : ℕ) (l : Multiset ℕ) : R :=
  (l.map fun j => F (j+1)).prod * F 0 ^ (n - l.card)

lemma arr_bag (F : ℕ → R) (k : ι → ℕ) :
    arr F (Fintype.card ι) (bag k) = ∏ i, F (k i) := by
  suffices ∀ s : Finset ι, let l := ∑ i ∈ s, part (k i)
               l.card ≤ s.card ∧ arr F s.card l = ∏ i ∈ s, F (k i) from
    by simpa only [card_univ, bag] using (this univ).2
  classical
  intro s
  induction s using Finset.induction_on with
  | empty => simp [arr]
  | @insert i s hi ih =>
    dsimp only at ih ⊢
    rw [sum_insert hi, prod_insert hi, card_insert_of_notMem hi, ← ih.2]
    have := ih.1
    generalize (∑ i ∈ s, part (k i)) = l at this
    cases k i with
    | zero =>
      simp only [part, zero_add, arr]
      constructor
      · omega
      · rw [Nat.succ_sub this, pow_succ]
        ac_rfl
    | succ j => simpa [part, arr, mul_assoc]
end Bag

variable {m : ℕ}

lemma exists_bag_eq (l : Multiset ℕ) (h : energy l ≤ m) :
    ∃ k : Fin m → ℕ, bag k = l := by
  induction l using Multiset.induction_on generalizing m with
  | empty => exact ⟨fun _ => 0, by simp [bag, part]⟩
  | cons j l ih =>
    rw [energy_cons] at h
    cases m with
    | zero => omega
    | succ m =>
      obtain ⟨k,hk⟩ := ih (m := m) (by omega)
      refine ⟨Fin.cons (j+1) k, ?_⟩
      simp [bag, Fin.sum_univ_succ, ← hk, part]

def column (r : Fin m → ℕ) (j : ℕ) : ℕ := ∑ i, if j < r i then 1 else 0

lemma column_count (r : Fin m → ℕ) (j : ℕ) :
    column r j = column r (j+1) + (bag r).count j := by
  rw [count_bag]
  simp only [column, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by split_ifs <;> omega

lemma column_ge (r : Fin m → ℕ) (hr : ∀ i, r i ≤ m) {j : ℕ} (hj : m ≤ j) :
    column r j = 0 :=
  sum_eq_zero fun i _ => _root_.ite_eq_right (not_lt.mpr ((hr i).trans hj))

lemma bag_eq_of_col {r s : Fin m → ℕ} (hr : ∀ i, r i ≤ m) (hs : ∀ i, s i ≤ m)
    (h : ∀ j : Fin m, column r j = column s j) :
    bag r = bag s := by
  have H (j : ℕ) : column r j = column s j := by
    rcases lt_or_ge j m with hj|hj
    · exact h ⟨j,hj⟩
    · rw [column_ge _ hr hj, column_ge _ hs hj]
  ext j
  have h' := H j
  rw [column_count r j, column_count s j, H] at h'
  exact add_left_cancel h'

lemma sum_ilt {a : ℕ} (ha : a ≤ m) :
    ∑ i : Fin m, (if (i:ℕ) < a then 1 else 0 : ℕ) = a := by
  rw [Fin.sum_univ_eq_sum_range (fun j => if j < a then 1 else 0)]
  rw [sum_boole, show {j ∈ range m | j < a} = range a by
    ext; simp only [mem_filter, mem_range]; omega]
  simp

lemma sum_column (r : Fin m → ℕ) (hr : ∀ i, r i ≤ m) :
    ∑ j : Fin m, column r j = ∑ i, r i := by
  simp only [column]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_ilt (hr i)

def wgt (s : Fin m → ℕ) : ℕ := ∑ j : Fin m, (2 * (j:ℕ) + 1) * s j

/-- One row and one column extraction for each of the basis elements. The column
is the conjugate partition of the row. We use only the pairs for which a
secondary weight of the column is fixed (only costs a polynomial prefactor). -/
structure Slice (m e t : ℕ) where
  r : Fin t → Fin m → ℕ
  le : ∀ a i, r a i ≤ m
  bound : ∀ a, ∑ i, r a i ≤ e
  c : Fin t → Fin m → ℕ
  eq : ∀ a i, c a i = column (r a) i
  inj : Function.Injective c
  level : ∀ a b, wgt (c a) = wgt (c b)

lemma Slice.bound' {e t : ℕ} (S : Slice m e t) (a : Fin t) :
    ∑ j, S.c a j ≤ e := by
  simp_rw [S.eq]
  rw [sum_column _ (S.le a)]
  exact S.bound _

lemma slice_exists {e t : ℕ} (h : e ≤ m) (ht : (2 * m^2 + 1) * t ≤ N e) :
    Nonempty (Slice m e t) := by
  choose r hr using fun a : States e => exists_bag_eq a.val (a.property.trans h)
  have bd (a : States e) : ∑ i, r a i ≤ e := by
    rw [← energy_bag, hr]
    exact a.property
  have le (a : States e) (i : Fin m) : r a i ≤ m :=
    (single_le_sum (f := r a) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans
      ((bd _).trans h)
  let c (a : States e) (j : Fin m) := column (r a) j
  have bound (a : States e) : wgt (c a) ≤ 2 * m^2 := calc
    _ ≤ 2*m * ∑ j : Fin m, column (r a) j := by
      rw [mul_sum]
      exact sum_le_sum fun j _ => Nat.mul_le_mul_right _ (by omega)
    _ ≤ _ := by
      rw [sum_column _ (le a), sq, ← mul_assoc]
      exact Nat.mul_le_mul_left _ ((bd a).trans h)
  let w (a : States e) : Fin (2*m^2+1) := ⟨wgt (c a),Nat.lt_succ_of_le (bound a)⟩
  obtain ⟨n,hn⟩ : ∃ n, t ≤ Fintype.card {a // w a = n} := by
    by_contra! hall
    apply not_lt.mpr ht
    rw [N, ← Fintype.card_congr (Equiv.sigmaFiberEquiv w), Fintype.card_sigma]
    exact (sum_lt_sum_of_nonempty univ_nonempty (fun n _ => hall n)).trans_eq (by simp)
  rw [← Fintype.card_fin t] at hn
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hn
  refine ⟨⟨fun a => r (f a), fun _ => le _, fun _ => bd _,
    fun a => c (f a), fun _ _ => rfl, ?_, fun a b =>
    congrArg Fin.val ((f a).property.trans (f b).property.symm)⟩⟩
  intro a b hab
  apply f.injective
  ext1; ext1
  rw [← hr, ← hr]
  exact bag_eq_of_col (le _) (le _) (congrFun hab)

end Collision
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat
