module
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Lattice
import Mathlib.Data.Set.Finite.Basic

/-!
# Monotone selection of representatives

Elementary lattice lemma for choosing monotone families of recoveries
indexed by finite preorders. May prescribe in advance any partial monotone
family. Used e.g. for chains with prescribed endpoints.

All we need is that for a comparable pair, representatives can be
replaced by their meet and join; in applications this follows from
supermodularity and domination of all limit values.
-/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.Paints

variable {J R : Type*} [Preorder J] [Lattice R]

/-- Sufficient condition to make a monotone selection on finite sets. -/
structure CanSelect (p : J → R → Prop) : Prop where
  any (j) : ∃ r, p j r
  sort {i j r s} : i ≤ j → p i r → p j s → p i (r ⊓ s) ∧ p j (r ⊔ s)

namespace CanSelect
variable {p : J → R → Prop} (h : CanSelect p)
include h

/-- Specify finite lower and upper representatives. -/
lemma sandwich (j : J) (lo hi : Finset J) (f g : J → R)
    (hlo : ∀ i ∈ lo, i ≤ j ∧ p i (f i)) (hhi : ∀ k ∈ hi, j ≤ k ∧ p k (g k))
    (hle : ∀ i ∈ lo, ∀ k ∈ hi, f i ≤ g k) :
    ∃ r, p j r ∧ (∀ i ∈ lo, f i ≤ r) ∧ (∀ k ∈ hi, r ≤ g k) := by
  classical
  induction hi using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, and_true]
    clear hhi hle
    induction lo using Finset.induction_on with
    | empty =>
      simpa using h.any j
    | @insert i lo _ ih =>
      simp only [Finset.forall_mem_insert] at hlo ⊢
      obtain ⟨r, hr, hl⟩ := ih hlo.2
      exact ⟨_, (h.sort hlo.1.1 hlo.1.2 hr).2, le_sup_left, fun _ hj => (hl _ hj).trans le_sup_right⟩
  | @insert k hi _ ih =>
    simp only [Finset.forall_mem_insert] at hhi hle ⊢
    obtain ⟨r, hr, hl, hu⟩ := ih hhi.2 (fun _ hj => (hle _ hj).2)
    exact ⟨_, (h.sort hhi.1.1 hr hhi.1.2).1, fun _ hj => le_inf (hl _ hj) (hle _ hj).1,
      inf_le_right, fun _ hj => inf_le_left.trans (hu _ hj)⟩

lemma extend_one (j : J) (s : Finset J) (f : J → R) (hf : ∀ i ∈ s, p i (f i)) (hm : MonotoneOn f s) :
    ∃ g, (∀ i ∈ s, g i = f i) ∧ (∀ i ∈ insert j (s : Set J), p i (g i)) ∧
      MonotoneOn g (insert j (s : Set J)) := by
  classical
  by_cases hj : j ∈ s
  · rw [Set.insert_eq_of_mem (show j ∈ (s : Set J) from hj)]
    exact ⟨f, fun _ _ => rfl, hf, hm⟩
  obtain ⟨r, hr, hl, hu⟩ := h.sandwich j (s.filter (· ≤ j)) (s.filter (j ≤ ·)) f f
    (by simpa only [Finset.mem_filter] using fun i hi => And.intro hi.2 (hf i hi.1))
    (by simpa only [Finset.mem_filter] using fun i hi => And.intro hi.2 (hf i hi.1))
    (by
      simp only [Finset.mem_filter]
      exact fun _ hi _ hk => hm hi.1 hk.1 (hi.2.trans hk.2))
  let g i := if i = j then r else f i
  have gj : g j = r := ite_eq_left rfl
  have gs i (hi : i ∈ s) : g i = f i := ite_eq_right (by rintro rfl; contradiction)
  refine ⟨g, gs, ?_, ?_⟩
  · rintro i (rfl|hi)
    · rwa [gj]
    rw [gs _ hi]; exact hf _ hi
  · rintro i (rfl|hi) k (rfl|hk) hik
    · exact le_rfl
    · rw [gj, gs _ hk]; exact hu _ (Finset.mem_filter.mpr ⟨hk, hik⟩)
    · rw [gj, gs _ hi]; exact hl _ (Finset.mem_filter.mpr ⟨hi, hik⟩)
    · rw [gs _ hi, gs _ hk]; exact hm hi hk hik

variable [Finite J]

/-- Make a monotone selection extending a partial one. -/
lemma extend (s : Set J) (f : J → R) (hf : ∀ i ∈ s, p i (f i)) (hm : MonotoneOn f s) :
    ∃ g, (∀ i ∈ s, g i = f i) ∧ (∀ i, p i (g i)) ∧ Monotone g := by
  classical
  let := Fintype.ofFinite J
  have aux (t : Finset J) :
      ∃ g, (∀ i ∈ s, g i = f i) ∧ (∀ i ∈ (t : Set J) ∪ s, p i (g i)) ∧
        MonotoneOn g ((t : Set J) ∪ s) := by
    induction t using Finset.induction_on with
    | empty =>
      rw [Finset.coe_empty, Set.empty_union]
      exact ⟨f, fun _ _ => rfl, hf, hm⟩
    | @insert j t _ ih =>
      obtain ⟨g, gs, gp, gm⟩ := ih
      obtain ⟨k, ks, kp, km⟩ := h.extend_one j (t ∪ s.toFinset) g
        (by simpa using gp) (by simpa using gm)
      rw [Finset.coe_insert, Set.insert_union]
      refine ⟨k, ?_, by simpa using kp, by simpa using km⟩
      intro i hi
      exact (ks i (by simp [hi])).trans (gs i hi)
  simpa using aux Finset.univ

lemma select : ∃ g, (∀ i, p i (g i)) ∧ Monotone g := by
  obtain ⟨g, _, hp, hm⟩ := h.extend ∅ (fun i => (h.any i).choose) (by simp) (by simp [MonotoneOn])
  exact ⟨g, hp, hm⟩

/-- Select prescribing a pair of values (e.g. endpoints). -/
lemma select_pair {i j : J} (hij : i < j) {r t : R} (hr : p i r) (ht : p j t) (hrt : r ≤ t) :
    ∃ g, (∀ k, p k (g k)) ∧ Monotone g ∧ g i = r ∧ g j = t := by
  classical
  let f (k : J) := if j ≤ k then t else r
  have hi : f i = r := ite_eq_right hij.not_ge
  have hj : f j = t := ite_eq_left le_rfl
  have hm : Monotone f := by
    intro a b hab
    by_cases hja : j ≤ a
    · simp [f, hja, hja.trans hab]
    by_cases hjb : j ≤ b <;> simp [f, hja, hjb, hrt]
  obtain ⟨g, he, hp, hm'⟩ := h.extend {i, j} f (by simp [hi, hj, hr, ht]) (hm.monotoneOn _)
  exact ⟨g, hp, hm', (he _ (by simp)).trans hi, (he _ (by simp)).trans hj⟩

end CanSelect
end OAI.NumberTheory.BSD.Paints
