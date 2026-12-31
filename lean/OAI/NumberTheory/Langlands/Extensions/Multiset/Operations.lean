module

public import OAI.NumberTheory.Langlands.Extensions.Multiset.Exterior
public import OAI.NumberTheory.Langlands.Extensions.Multiset.RootsBasic
import Mathlib.Algebra.BigOperators.Ring.Multiset

/-!
# Operations on polygons

Least/greatest slopes, and the tensor and exterior operations, also for
polygons obtained from field data via logarithmic measurements.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Extensions.Multiset
open _root_.Multiset
open Extensions

variable {α β : Type*} {s t : Multiset α}

section

variable [LinearOrder α] [Zero α]

/-- Least entry (zero if empty). -/
def firstStat (s : Multiset α) : α := s.orderStat 0

/-- Greatest entry (zero if empty). -/
def lastStat (s : Multiset α) : α := s.orderStat (s.card - 1)

lemma firstStat_mem (h : 0 < s.card) : s.firstStat ∈ s :=
  orderStat_mem h

lemma lastStat_mem (h : 0 < s.card) : s.lastStat ∈ s :=
  orderStat_mem (by omega)

lemma firstStat_le {x} (hx : x ∈ s) : s.firstStat ≤ x := by
  obtain ⟨i, hi, rfl⟩ := mem_iff_orderStat.mp hx
  exact orderStat_mono (Nat.zero_le i) hi

lemma le_lastStat {x} (hx : x ∈ s) : x ≤ s.lastStat := by
  obtain ⟨i, hi, rfl⟩ := mem_iff_orderStat.mp hx
  exact orderStat_mono (by omega) (by omega)

lemma firstStat_eq {x} (hx : x ∈ s) (h : ∀ y ∈ s, x ≤ y) : s.firstStat = x :=
  (firstStat_le hx).antisymm (h _ (firstStat_mem (card_pos_iff_exists_mem.mpr ⟨_, hx⟩)))

lemma lastStat_eq {x} (hx : x ∈ s) (h : ∀ y ∈ s, y ≤ x) : s.lastStat = x :=
  (h _ (lastStat_mem (card_pos_iff_exists_mem.mpr ⟨_, hx⟩))).antisymm (le_lastStat hx)

lemma firstStat_singleton (x : α) : ({x} : Multiset α).firstStat = x :=
  firstStat_eq (by simp) (by simp)

lemma lastStat_singleton (x : α) : ({x} : Multiset α).lastStat = x :=
  lastStat_eq (by simp) (by simp)

lemma firstStat_map [LinearOrder β] [Zero β] (f : α → β) (hf : Monotone f) (h : 0 < s.card) :
    (s.map f).firstStat = f s.firstStat :=
  orderStat_map f hf h

lemma lastStat_map [LinearOrder β] [Zero β] (f : α → β) (hf : Monotone f) (h : 0 < s.card) :
    (s.map f).lastStat = f s.lastStat := by
  rw [lastStat, card_map]
  exact orderStat_map f hf (by omega)

end

section

variable [Add α]

/-- All pairwise sums with multiplicity. -/
def crossSum (s t : Multiset α) : Multiset α :=
  s.bind fun x ↦ t.map (x + ·)

lemma mem_crossSum {x} : x ∈ s.crossSum t ↔ ∃ a ∈ s, ∃ b ∈ t, a + b = x := by
  simp [crossSum]

lemma crossSum_singleton (s : Multiset α) (x : α) :
    s.crossSum {x} = s.map (· + x) := by
  simp [crossSum]

end

section

variable [AddCommMonoid α] [AddCommMonoid β]

/-- Sums over all k-subsets with multiplicity. -/
def exteriorSum (s : Multiset α) (k : ℕ) : Multiset α :=
  (s.powersetCard k).map sum

lemma exteriorSum_card (s : Multiset α) :
    s.exteriorSum s.card = {s.sum} := by
  simp [exteriorSum, powersetCard_self]

lemma map_crossSum (f : α →+ β) (s t : Multiset α) :
    (s.crossSum t).map f = (s.map f).crossSum (t.map f) := by
  simp [crossSum, Multiset.map_bind, Multiset.bind_map]

lemma map_exteriorSum (f : α →+ β) (s : Multiset α) (k : ℕ) :
    (s.exteriorSum k).map f = (s.map f).exteriorSum k := by
  rw [exteriorSum, exteriorSum, powersetCard_map, map_map, map_map]
  exact Multiset.map_congr rfl fun u _ ↦ map_multiset_sum f u

end


section

variable [LinearOrder α] [AddCommGroup α] [IsOrderedAddMonoid α]

lemma firstStat_crossSum (hs : 0 < s.card) (ht : 0 < t.card) :
    (s.crossSum t).firstStat = s.firstStat + t.firstStat := by
  refine firstStat_eq (mem_crossSum.mpr ⟨_, firstStat_mem hs, _, firstStat_mem ht, rfl⟩) ?_
  intro x hx
  obtain ⟨_, ha, _, hb, rfl⟩ := mem_crossSum.mp hx
  exact add_le_add (firstStat_le ha) (firstStat_le hb)

lemma lastStat_crossSum (hs : 0 < s.card) (ht : 0 < t.card) :
    (s.crossSum t).lastStat = s.lastStat + t.lastStat := by
  refine lastStat_eq (mem_crossSum.mpr ⟨_, lastStat_mem hs, _, lastStat_mem ht, rfl⟩) ?_
  intro x hx
  obtain ⟨_, ha, _, hb, rfl⟩ := mem_crossSum.mp hx
  exact add_le_add (le_lastStat ha) (le_lastStat hb)

lemma firstStat_exteriorSum {k} (hk : k ≤ s.card) :
    (s.exteriorSum k).firstStat = s.lowSum k :=
  firstStat_eq (lowSum_mem hk) (fun _ ↦ lowSum_le)

lemma lastStat_exteriorSum {k} (hk : k ≤ s.card) :
    (s.exteriorSum k).lastStat = s.highSum k :=
  lastStat_eq (highSum_mem hk) (fun _ ↦ le_highSum)

end


section

variable [Field α] [AddCommGroup β] (f : α → β)
variable (hf : ∀ ⦃x y⦄, x ≠ 0 → y ≠ 0 → f (x * y) = f x + f y)

include hf

lemma log_prod (hs : 0 ∉ s) :
    f s.prod = (s.map f).sum := by
  induction s using Multiset.induction_on with
  | empty =>
    have := hf (x := 1) (y := 1) one_ne_zero one_ne_zero
    simpa using this
  | cons x s ih =>
    rw [mem_cons, not_or] at hs
    rw [prod_cons, map_cons, sum_cons, hf (y := s.prod) (Ne.symm hs.1) (prod_ne_zero hs.2), ih hs.2]

lemma map_log_exterior (hs : 0 ∉ s) (k : ℕ) :
    ((s.powersetCard k).map prod).map f = (s.map f).exteriorSum k := by
  rw [exteriorSum, powersetCard_map, map_map, map_map]
  exact Multiset.map_congr rfl fun u hu ↦ log_prod f hf
    (fun h ↦ hs (mem_of_le (mem_powersetCard.mp hu).1 h))

lemma map_log_tensor (hs : 0 ∉ s) (ht : 0 ∉ t) :
    (s.tensor t).map f = (s.map f).crossSum (t.map f) := by
  simp only [tensor, crossSum, Multiset.map_bind, Multiset.bind_map, map_map, Function.comp_def]
  exact Multiset.bind_congr fun x hx ↦ Multiset.map_congr rfl fun y hy ↦
    hf (ne_of_mem_of_not_mem hx hs) (ne_of_mem_of_not_mem hy ht)

end

end OAI.NumberTheory.Langlands.Extensions.Multiset
