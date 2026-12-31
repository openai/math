module

public import OAI.NumberTheory.Langlands.Extensions.Multiset.PolygonDefs

/-!
# Sorted enumeration of a multiset
-/

public section

namespace OAI.NumberTheory.Langlands.Extensions.Multiset
open _root_.Multiset
open Extensions

variable {α β : Type*} {m n i j k : ℕ} {f g : ℕ → α}

@[simp] lemma tabulate_zero : tabulate 0 f = 0 := rfl

@[simp] lemma card_tabulate : (tabulate n f).card = n := by simp [tabulate]

lemma mem_tabulate {a} : a ∈ tabulate n f ↔ ∃ i < n, f i = a := by simp [tabulate]

lemma tabulate_congr (h : ∀ i < n, f i = g i) : tabulate n f = tabulate n g :=
  Multiset.map_congr rfl (fun i hi ↦ h i (mem_range.mp hi))

lemma tabulate_add :
    tabulate (m + n) f = tabulate m f + tabulate n (fun i ↦ f (m + i)) := by
  rw [tabulate, range_add, Multiset.map_add, map_map]
  rfl

lemma map_tabulate (g : α → β) :
    (tabulate n f).map g = tabulate n (fun i ↦ g (f i)) := map_map ..

lemma sum_tabulate [AddCommMonoid α] :
    (tabulate n f).sum = ∑ i ∈ Finset.range n, f i := rfl

variable [LinearOrder α] [Zero α] {s t : Multiset α}

lemma orderStat_of_lt (h : i < s.card) :
    s.orderStat i = (s.sort (· ≤ ·))[i]'(by simpa) := by
  rw [orderStat, List.getElem?_eq_getElem (by simpa)]
  rfl

lemma orderStat_of_ge (h : s.card ≤ i) : s.orderStat i = 0 := by
  rw [orderStat, List.getElem?_eq_none (by simpa)]
  rfl

lemma orderStat_mono (h : i ≤ j) (hj : j < s.card) : s.orderStat i ≤ s.orderStat j := by
  obtain hlt|rfl := h.lt_or_eq
  · rw [orderStat_of_lt (hlt.trans hj), orderStat_of_lt hj]
    exact List.pairwise_iff_getElem.mp (pairwise_sort ..) _ _ _ _ hlt
  · exact le_rfl

lemma orderStat_tabulate (h : ∀ ⦃i j⦄, i ≤ j → j < n → f i ≤ f j) (hi : i < n) :
    (tabulate n f).orderStat i = f i := by
  have he : (tabulate n f).sort (· ≤ ·) = (List.range n).map f := by
    change sort (↑((List.range n).map f) : Multiset α) (· ≤ ·) = _
    rw [coe_sort]
    apply List.mergeSort_eq_self
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_map, List.getElem_range]
    exact h hij.le (by simpa using hj)
  rw [orderStat, he, List.getElem?_eq_getElem (by simpa)]
  simp

lemma tabulate_orderStat (s : Multiset α) : tabulate s.card s.orderStat = s := by
  have he : (List.range s.card).map s.orderStat = s.sort (· ≤ ·) := by
    apply List.ext_getElem (by simp)
    intro i hi hj
    rw [List.getElem_map, List.getElem_range, orderStat_of_lt (by simpa using hj)]
  exact (congrArg ((↑) : List α → Multiset α) he).trans (sort_eq ..)

lemma ext_orderStat (h : s.card = t.card)
    (he : ∀ i < s.card, s.orderStat i = t.orderStat i) : s = t :=
  (s.tabulate_orderStat.symm.trans (tabulate_congr he)).trans (by rw [h, tabulate_orderStat])

lemma mem_iff_orderStat {a} : a ∈ s ↔ ∃ i < s.card, s.orderStat i = a :=
  (show _ ↔ a ∈ tabulate s.card s.orderStat by rw [tabulate_orderStat]).trans mem_tabulate

lemma orderStat_mem (hi : i < s.card) : s.orderStat i ∈ s :=
  mem_iff_orderStat.mpr ⟨i, hi, rfl⟩

lemma orderStat_map [LinearOrder β] [Zero β] (g : α → β) (hg : Monotone g) (hi : i < s.card) :
    (s.map g).orderStat i = g (s.orderStat i) := by
  have he := congrArg (map g) (tabulate_orderStat s)
  rw [← he, map_tabulate]
  exact orderStat_tabulate (fun _ _ h hj ↦ hg (orderStat_mono h hj)) hi

@[simp] lemma card_firstN : (s.firstN k).card = min k s.card := card_tabulate

@[simp] lemma card_lastN : (s.lastN k).card = min k s.card := card_tabulate

lemma orderStat_firstN (hi : i < min k s.card) : (s.firstN k).orderStat i = s.orderStat i :=
  orderStat_tabulate (fun _ _ h hj ↦ orderStat_mono h (lt_min_iff.mp hj).2) hi

lemma orderStat_lastN (hi : i < min k s.card) :
    (s.lastN k).orderStat i = s.orderStat (s.card - k + i) := by
  rw [lastN]
  exact orderStat_tabulate (fun _ _ h hj ↦ orderStat_mono (Nat.add_le_add_left h _) (by omega)) hi


lemma firstN_add_lastN (s : Multiset α) (h : m + n = s.card) :
    s.firstN m + s.lastN n = s := by
  rw [firstN, lastN, min_eq_left (show m ≤ s.card by omega),
    min_eq_left (show n ≤ s.card by omega), show s.card - n = m by omega,
    ← tabulate_add, h, tabulate_orderStat]

lemma firstN_add_lastN_sub (s : Multiset α) (k) :
    s.firstN k + s.lastN (s.card - k) = s := by
  convert s.firstN_add_lastN (m := min k s.card) (n := s.card - k) (by omega) using 2
  simp [firstN]

lemma firstN_sub_add_lastN (s : Multiset α) (k) :
    s.firstN (s.card - k) + s.lastN k = s := by
  convert s.firstN_add_lastN (m := s.card - k) (n := min k s.card) (by omega) using 2
  rw [lastN, lastN, show s.card - min k s.card = s.card - k by omega]
  simp

lemma firstN_le (s : Multiset α) (k) : s.firstN k ≤ s :=
  le_iff_exists_add.mpr ⟨_, (firstN_add_lastN_sub ..).symm⟩

lemma lastN_le (s : Multiset α) (k) : s.lastN k ≤ s :=
  le_iff_exists_add.mpr ⟨_, ((firstN_sub_add_lastN s k).symm.trans (add_comm ..))⟩

@[simp] lemma firstN_zero : s.firstN 0 = 0 := by simp [firstN]

@[simp] lemma lastN_zero : s.lastN 0 = 0 := by simp [lastN]

lemma firstN_of_ge (h : s.card ≤ k) : s.firstN k = s := by
  simpa [Nat.sub_eq_zero_of_le h] using firstN_add_lastN_sub s k

lemma lastN_of_ge (h : s.card ≤ k) : s.lastN k = s := by
  simpa [Nat.sub_eq_zero_of_le h] using firstN_sub_add_lastN s k

lemma orderStat_le_iff {x} (hi : i < s.card) :
    s.orderStat i ≤ x ↔ i < (s.filter (· ≤ x)).card := by
  constructor
  · intro h
    have ht : s.firstN (i+1) ≤ s.filter (· ≤ x) := by
      refine le_filter.mpr ⟨firstN_le .., fun y hy ↦ ?_⟩
      obtain ⟨j, hj, rfl⟩ := mem_tabulate.mp hy
      exact (orderStat_mono (show j ≤ i by omega) hi).trans h
    have hr := card_le_card ht
    rw [card_firstN] at hr
    omega
  · contrapose!
    intro h
    have ht : ((s.lastN (s.card - i)).filter (· ≤ x)) = 0 := by
      rw [filter_eq_nil]
      intro y hy
      obtain ⟨j, hj, rfl⟩ := mem_tabulate.mp hy
      exact (h.trans_le (orderStat_mono (by omega) (by omega))).not_ge
    have he := congrArg (filter (· ≤ x)) (firstN_add_lastN_sub s i)
    rw [← he, filter_add, ht, add_zero]
    exact (card_le_card (filter_le ..)).trans (by simp)

lemma orderStat_le_of_le (h : t ≤ s) (hi : i < t.card) : s.orderStat i ≤ t.orderStat i := by
  rw [orderStat_le_iff (hi.trans_le (card_le_card h))]
  exact ((orderStat_le_iff hi).mp le_rfl).trans_le (card_le_card (filter_le_filter _ h))

/-- Strict gap at the cut after `k` elements (automatic at or beyond endpoints). -/
@[expose] def HasBreak (s : Multiset α) (k : ℕ) : Prop :=
  0 < k → k < s.card → s.orderStat (k - 1) < s.orderStat k

lemma HasBreak.lt (h : s.HasBreak k)
    {x y} (hx : x ∈ s.firstN k) (hy : y ∈ s.lastN (s.card - k)) : x < y := by
  obtain ⟨i, hi, rfl⟩ := mem_tabulate.mp hx
  obtain ⟨j, hj, rfl⟩ := mem_tabulate.mp hy
  exact lt_of_le_of_lt (orderStat_mono (show i ≤ k - 1 by omega) (by omega))
    ((h (by omega) (by omega)).trans_le (orderStat_mono (by omega) (by omega)))

lemma HasBreak.disjoint (h : s.HasBreak k) :
    Disjoint (s.firstN k) (s.lastN (s.card - k)) :=
  disjoint_left.mpr (fun hx hy ↦ lt_irrefl _ (h.lt hx hy))

lemma HasBreak.firstN_eq_filter (h : s.HasBreak k) (hk : 0 < k) (hk' : k ≤ s.card) :
    s.firstN k = s.filter (· ≤ s.orderStat (k - 1)) := by
  let P (x : α) := x ≤ s.orderStat (k - 1)
  let (x : α) : Decidable (P x) := inferInstanceAs (Decidable (_ ≤ _))
  have he := congrArg (filter P) (firstN_add_lastN_sub s k)
  change _ = s.filter P
  rw [← he, filter_add, filter_eq_self.mpr ?_, filter_eq_nil.mpr ?_, add_zero]
  · intro x hx
    have ht : s.orderStat (k - 1) ∈ s.firstN k :=
      mem_tabulate.mpr ⟨_, by omega, rfl⟩
    exact (h.lt ht hx).not_ge
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_tabulate.mp hx
    exact orderStat_mono (by omega) (by omega)

lemma HasBreak.lastN_eq_filter (h : s.HasBreak k) (hk : 0 < k) (hk' : k ≤ s.card) :
    s.lastN (s.card - k) = s.filter (s.orderStat (k - 1) < ·) := by
  apply add_left_cancel (a := s.firstN k)
  rw [firstN_add_lastN_sub, h.firstN_eq_filter hk hk']
  simpa using (filter_add_not (· ≤ s.orderStat (k - 1)) s).symm

end OAI.NumberTheory.Langlands.Extensions.Multiset
