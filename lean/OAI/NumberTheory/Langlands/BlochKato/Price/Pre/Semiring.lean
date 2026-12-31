module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Pre.Control

/-!
# Additive structure of documents
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price

namespace Pre
open scoped Classical
variable {O K I : Type} [CommRing O] [CommRing K] [Algebra O K] {s : Set I}
variable [Finite s] {α β : Type} (C : Pre O K s)

def patch (s : Set I) [Finite s] : Finset I := s.toFinite.toFinset

@[simp] lemma coe_patch : (↑(patch s) : Set I) = s := Set.Finite.coe_toFinset _

@[simp] lemma mem_patch {i} : i ∈ patch s ↔ i ∈ s := by
  rw [← Finset.mem_coe, coe_patch]

lemma tag_patch (i : s) (j) : Mark.tag (patch s) j i = j := by simp [i.property]

private def bit (b : Bool) : ℕ := cond b 0 1

lemma pair_mono (x y z w : α → C.V)
    (h : C.note x ≤ C.note z) (k : C.note y ≤ C.note w) :
    C.note (fun j => C.pair (patch s) (x j) (y j)) ≤
      C.note (fun j => C.pair (patch s) (z j) (w j)) := by
  have det (i : s) (a b) :
      Mark.tag (patch s) (bit a) i = Mark.tag (patch s) (bit b) i → a = b := by
    rw [tag_patch,tag_patch]
    cases a <;> cases b <;> simp [bit]
  apply note_lin_le (C.note_branch_prod _ det (cond · x y) (cond · z w)
    (by rintro (_|_); exact k; exact h))
  intro _ _ _ f g e j
  rw [pair,pair,map_add,map_add]
  exact congrArg₂ (· + ·) (e (true,j)) (e (false,j))

instance : Add (C.Doc α) := ⟨Doc.lift₂ _ C.pair_mono⟩

@[simp] lemma note_pair_patch (x y : α → C.V) :
    C.note (fun j => C.pair (patch s) (x j) (y j)) = C.note x + C.note y :=
  (Doc.lift₂_note _ C.pair_mono x y).symm

lemma note_pair {p : Finset I} (hp : (↑p : Set I) = s) (x y : α → C.V) :
    C.note (fun j => C.pair p (x j) (y j)) = C.note x + C.note y := by
  rw [show p = patch s from Finset.coe_injective (by simpa using hp)]
  exact C.note_pair_patch _ _

/-- Split a separated sum into two sums. -/
lemma note_split [DecidableEq β] (u v : Finset β) (d : Disjoint u v) (m : β → Mark I)
    (det : ∀ i : s, Set.InjOn (fun k => m k i) (u ∪ v : Set β)) (x : α → β → C.V) :
    C.note (fun j => ∑ k ∈ u ∪ v, C.label (m k) (x j k)) =
      C.note (fun j => ∑ k ∈ u, C.label (m k) (x j k)) +
      C.note (fun j => ∑ k ∈ v, C.label (m k) (x j k)) := by
  rw [← note_pair_patch]
  let c (k) : ℕ := if k ∈ u then 0 else 1
  let w : Set β := u ∪ v
  have h : C.note (fun a : α × w => C.label (m a.2) (x a.1 a.2)) =
      C.note (fun a : α × w =>
        C.tag (patch s) (c a.2) (C.label (m a.2) (x a.1 a.2))) := by
    rw [note_tag,note_label,← mul_assoc,← note_mark_zip]
    congr 1
    apply C.note_mark_eq
    intro i a b
    rw [Mark.zip_apply,Mark.zip_apply,Nat.pair_eq_pair]
    exact ⟨fun e => ⟨by rw [det i a.2.property b.2.property e], e⟩, And.right⟩
  apply note_lin h
  intro _ _ _ f g e j
  simp only [pair, Finset.sum_union d, map_add, map_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro k hk
    simpa only [c,ite_eq_left hk] using e (j,⟨k, .inl hk⟩)
  · apply Finset.sum_congr rfl
    intro k hk
    simpa only [c,ite_eq_right (Finset.disjoint_right.mp d hk)] using e (j,⟨k, .inr hk⟩)

namespace Doc
variable {C}

def batch (p : Finset ℕ) (x : ℕ → C.Doc α) : C.Doc α :=
  C.note (fun j => ∑ k ∈ p, C.tag (patch s) k ((x k).rep j))

lemma batch_add (x : ℕ → C.Doc α) (p q : Finset ℕ) (d : Disjoint p q) :
    batch p x + batch q x = batch (p ∪ q) x :=
  (C.note_split p q d (Mark.tag (patch s))
    (fun _ _ _ _ _ e => by simpa only [tag_patch] using e)
    (fun j k => (x k).rep j)).symm

lemma batch_empty (x : ℕ → C.Doc α) : batch ∅ x = 0 := by simp [batch]

lemma batch_singleton (x : ℕ → C.Doc α) (i) : batch {i} x = x i := by simp [batch]

lemma add_comm' (a b : C.Doc α) : a + b = b + a := by
  let x (i : ℕ) := if i = 0 then a else b
  change x 0 + x 1 = x 1 + x 0
  rw [← batch_singleton x 0, ← batch_singleton x 1, batch_add _ _ _ (by simp),
    batch_add _ _ _ (by simp), Finset.union_comm]

lemma add_zero' (a : C.Doc α) : a + 0 = a := by
  obtain ⟨x,rfl⟩ := C.note_surjective a
  rw [← note_zero, ← note_pair_patch]
  simp [pair]

instance : AddCommMonoid (C.Doc α) where
  nsmul := nsmulRec
  add_comm := add_comm'
  add_zero := add_zero'
  zero_add a := by rw [add_comm',add_zero']
  add_assoc a b c := by
    let x (i : ℕ) := if i = 0 then a else if i = 1 then b else c
    change x 0 + x 1 + x 2 = x 0 + (x 1 + x 2)
    rw [← batch_singleton x 0, ← batch_singleton x 1, ← batch_singleton x 2]
    rw [batch_add _ _ _ (by simp), batch_add _ _ _ (by simp), batch_add _ _ _ (by simp),
      batch_add _ _ _ (by simp), Finset.union_assoc]

lemma dist (a b c : C.Doc α) : (a + b) * c = a * c + b * c := by
  obtain ⟨x,rfl⟩ := C.note_surjective a
  obtain ⟨y,rfl⟩ := C.note_surjective b
  obtain ⟨z,rfl⟩ := C.note_surjective c
  rw [← note_pair_patch, ← note_t, ← note_t, ← note_t, ← note_pair_patch]
  let t (p : Bool × α) := cond p.1 (x p.2) (y p.2)
  have h : C.note (fun p : Bool × α => C.t (C.tag (patch s) (bit p.1) (t p)) (z p.2)) =
      C.note (fun p : Bool × α => C.tag (patch s) (bit p.1) (C.t (t p) (z p.2))) := by
    simp [mul_assoc]
  apply note_lin h
  intro _ _ _ f g e j
  simp only [pair,map_add,LinearMap.add_apply]
  exact congrArg₂ (· + ·) (e (true,j)) (e (false,j))

instance : CommSemiring (C.Doc α) where
  left_distrib a b c := by rw [mul_comm, dist, mul_comm a, mul_comm a]
  right_distrib := dist

instance : IsOrderedAddMonoid (C.Doc α) where
  add_le_add_left a b h c := by
    obtain ⟨x,rfl⟩ := C.note_surjective a
    obtain ⟨y,rfl⟩ := C.note_surjective b
    obtain ⟨z,rfl⟩ := C.note_surjective c
    simp only [← note_pair_patch]
    exact C.pair_mono _ _ _ _ h le_rfl

instance [Nonempty s] : IsOrderedRing (C.Doc α) where
  zero_le_one := zero_le _

end Doc

lemma note_sum_label (p : Finset β) (m : β → Mark I)
    (det : ∀ i : s, Set.InjOn (fun k => m k i) (↑p : Set β)) (x : α → β → C.V) :
    C.note (fun j => ∑ k ∈ p, C.label (m k) (x j k)) =
      ∑ k ∈ p, C.note (fun j => x j k) := by
  induction p using Finset.induction_on with
  | empty => simp
  | @insert k p hk ih =>
    conv => rhs; rw [Finset.sum_insert hk]
    rw [Finset.insert_eq, C.note_split _ _ (by simpa using hk) m (by simpa using det),
      ih (fun i => (det i).mono (fun _ h => Finset.mem_insert_of_mem h))]
    simp

lemma note_sum_tag {p : Finset I} (hp : (↑p : Set I) = s) (q : Finset β)
    (n : β → ℕ) (hinj : Set.InjOn n q) (x : α → β → C.V) :
    C.note (fun j => ∑ k ∈ q, C.tag p (n k) (x j k)) =
      ∑ k ∈ q, C.note (fun j => x j k) := by
  apply C.note_sum_label
  intro i
  have hi : i.val ∈ p := show i.val ∈ (↑p : Set I) from hp.symm ▸ i.property
  simpa [hi] using hinj

lemma note_add_le (x y : α → C.V) :
    C.note (fun j => x j + y j) ≤ C.note x + C.note y := by
  rw [← note_pair_patch]
  let t (p : Bool × α) := cond p.1 (x p.2) (y p.2)
  apply note_lin_le (C.note_le_label (fun p => Mark.tag (patch s) (bit p.1)) t)
  intro _ _ _ f g e j
  rw [pair,map_add,map_add]
  exact congrArg₂ (· + ·) (e (true,j)) (e (false,j))

lemma note_sum_le (p : Finset β) (x : α → β → C.V) :
    C.note (fun j => ∑ k ∈ p, x j k) ≤ ∑ k ∈ p, C.note (fun j => x j k) := by
  induction p using Finset.induction_on with
  | empty => simp
  | @insert _ _ h ih =>
    simp only [Finset.sum_insert h]
    exact (C.note_add_le _ _).trans (add_le_add le_rfl ih)

lemma bill_pair {p : Finset I} (hp : (↑p : Set I) = s) (x y) :
    C.bill (C.pair p x y) = C.bill x + C.bill y :=
  C.note_pair hp _ _

@[simp] lemma bill_pair_patch (x y) :
    C.bill (C.pair (patch s) x y) = C.bill x + C.bill y :=
  C.note_pair_patch _ _

lemma bill_add_le (x y) : C.bill (x+y) ≤ C.bill x + C.bill y :=
  C.note_add_le _ _

lemma bill_sum_le (p : Finset β) (x : β → C.V) :
    C.bill (∑ k ∈ p, x k) ≤ ∑ k ∈ p, C.bill (x k) :=
  C.note_sum_le p _

lemma bill_sum_label (p : Finset β) (m : β → Mark I)
    (det : ∀ i : s, Set.InjOn (fun k => m k i) (↑p : Set β)) (x : β → C.V) :
    C.bill (∑ k ∈ p, C.label (m k) (x k)) = ∑ k ∈ p, C.bill (x k) :=
  C.note_sum_label _ _ det _

lemma bill_sum_tag {p : Finset I} (hp : (↑p : Set I) = s) (q : Finset β)
    (n : β → ℕ) (hinj : Set.InjOn n q) (x : β → C.V) :
    C.bill (∑ k ∈ q, C.tag p (n k) (x k)) = ∑ k ∈ q, C.bill (x k) :=
  C.note_sum_tag hp q n hinj _

end Pre

end OAI.NumberTheory.Langlands.BlochKato.Price
