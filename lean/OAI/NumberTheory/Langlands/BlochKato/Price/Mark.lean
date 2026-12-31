module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Doc

/-!
# Mark coupons and packets
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price

open scoped Classical

namespace Mark

variable {I : Type} {a b : Mark I} {p : Set I}

lemma on_iff : a.On p ↔ ∀ i ∉ p, a i = 0 := by
  simp [On, Set.subset_def]
  grind

@[simp] lemma on_zero : (0 : Mark I).On p := by simp [on_iff]

@[simp] lemma tag_apply (q : Finset I) (j) (i) :
    tag q j i = if i ∈ q then j else 0 :=
  rfl

@[simp] lemma tag_zero (q : Finset I) : tag q 0 = 0 := by ext; simp

lemma on_tag_of_subset {q : Finset I} (h : (↑q : Set I) ⊆ p) (j) : (tag q j).On p :=
  on_iff.mpr fun _ hi => ite_eq_right (fun e => hi (h e))

@[simp] lemma on_tag (q : Finset I) (j) : (tag q j).On q :=
  on_tag_of_subset (Set.Subset.refl _) j

def zip (a b : Mark I) : Mark I :=
  Finsupp.zipWith Nat.pair rfl a b

@[simp] lemma zip_apply (a b : Mark I) (i) : zip a b i = Nat.pair (a i) (b i) := rfl

lemma On.zip (ha : a.On p) (hb : b.On p) : (a.zip b).On p :=
  on_iff.mpr fun i hi => by simp [on_iff.mp ha i hi, on_iff.mp hb i hi, Nat.pair]

lemma zip_eq_zip {c d : Mark I} : a.zip b = c.zip d ↔ a = c ∧ b = d := by
  constructor
  · intro h
    have t (i) := Nat.pair_eq_pair.mp (congrArg (fun m : Mark I => m i) h)
    exact ⟨Finsupp.ext fun i => (t i).1, Finsupp.ext fun i => (t i).2⟩
  · rintro ⟨rfl,rfl⟩; rfl

lemma bounds {α : Type} [Finite α] (s : Set I) (m : α → Mark I) :
    ∃ p : Finset s, ∀ j (i : s), i ∉ p → m j i = 0 := by
  let := Fintype.ofFinite α
  refine ⟨(Finset.univ.biUnion fun j => (m j).support).subtype (· ∈ s), fun j i hi => ?_⟩
  by_contra h
  exact hi (Finset.mem_subtype.mpr (Finset.mem_biUnion.mpr
    ⟨j, Finset.mem_univ _, Finsupp.mem_support_iff.mpr h⟩))

end Mark

lemma multiplex {R V α : Type} [AddCommMonoid R] [AddCommMonoid V] [Finite α]
    (m : α → ℕ) (f : α → R →+ V) (v : α → V)
    (branch : ∀ i, ∃ r, ∀ j, f j r = if m i = m j then v j else 0) :
    ∃ r, ∀ j, f j r = v j := by
  choose b h using branch
  choose a g using fun k : Set.range m => k.property
  let := (Set.finite_range m).fintype
  refine ⟨∑ k : Set.range m, b (a k), fun j => ?_⟩
  let k : Set.range m := ⟨m j,j,rfl⟩
  rw [map_sum, Finset.sum_eq_single k, h,g,ite_eq_left rfl]
  · intro l _ ne
    rw [h, g, ite_eq_right (fun e => ne (Subtype.ext e))]
  · simp

lemma Draft.interpolate {O α : Type} [CommRing O] (D : Draft O) [Finite α]
    (m : α → ℕ) (c r y : α → D.R)
    (rc : ∀ i j, r i * c j = if m i = m j then D.e else 0)
    (ye : ∀ i, y i * D.e = y i) (det : ∀ i j, m i = m j → y i = y j) :
    ∃ b, ∀ i, b * c i = y i := by
  apply multiplex m (fun i => AddMonoidHom.mulRight (c i)) y
  intro i
  refine ⟨y i * r i, fun j => ?_⟩
  change y i * r i * c j = _
  rw [mul_assoc, rc]
  split
  · rw [ye]; exact det i j ‹_›
  · rw [mul_zero]

namespace Pre
variable {O K I : Type} [CommRing O] [CommRing K] [Algebra O K] {s : Set I}
variable (C : Pre O K s) {α : Type}

@[simp] lemma t_u_u : C.t C.u C.u = C.u := by
  simpa using C.valid.left ∅ 0 (C.valid.on_u _)

def col (m : Mark I) : C.Maps := fun i => (C.frame i).c (m i)

lemma mark_eq (p : Finset s) {m : Mark I} (h : ∀ i : s, i ∉ p → m i = 0) :
    C.mark m = C.op p (C.col m) C.u := by
  symm
  refine C.op_of_subset (p := m.support.subtype (· ∈ s)) ?_ ?_
  · intro i hi
    exact of_not_not fun hip =>
      (Finsupp.mem_support_iff.mp (Finset.mem_subtype.mp hi)) (h i hip)
  · intro i _ hi
    have h0 : m i = 0 := by simpa using hi
    rw [col, h0, Frame.c0, C.valid.eu]

lemma mark_univ [Fintype s] (m) : C.mark m = C.op Finset.univ (C.col m) C.u :=
  C.mark_eq _ (by simp)

@[simp] lemma mark_zero : C.mark 0 = C.u := by rw [C.mark_eq ∅ (by simp)]; simp

lemma lives_mark {m : Mark I} {p} (h : m.On p) : C.Lives p (C.mark m) :=
  Base.On.op (C.lives_u p) (fun _ hi => h (Finset.mem_subtype.mp hi)) _

lemma Lives.label {C : Pre O K s} {m : Mark I} {p x} (h : C.Lives p x) (hm : m.On p) :
    C.Lives p (C.label m x) :=
  (C.lives_mark hm).t h

lemma Lives.tag {C : Pre O K s} {p : Finset I} {x} (h : C.Lives p x) (j) :
    C.Lives p (C.tag p j x) :=
  h.label (Mark.on_tag _ _)

lemma Lives.pair {C : Pre O K s} {p : Finset I} {x y}
    (h : C.Lives p x) (g : C.Lives p y) : C.Lives p (C.pair p x y) :=
  (h.tag 0).add (g.tag 1)

@[simp] lemma note_label (m : α → Mark I) (x : α → C.V) :
    C.note (fun i => C.label (m i) (x i)) = C.note (fun i => C.mark (m i)) * C.note x :=
  C.note_t _ _

section
variable [Finite α]

lemma note_cards_le (p : Finset s) (c r y : α → C.Maps) (m : α → Mark I)
    (rc : ∀ i ∈ p, ∀ j k, r j i * c k i = if m j i = m k i then (C.S i).e else 0)
    (ye : ∀ i ∈ p, ∀ j, y j i * (C.S i).e = y j i)
    (det : ∀ i ∈ p, ∀ j k, m j i = m k i → y j i = y k i) :
    C.note (fun j => C.op p (y j) C.u) ≤ C.note (fun j => C.op p (c j) C.u) := by
  have ex (i : s) : ∃ b, ∀ _ : i ∈ p, ∀ j, b * c j i = y j i := by
    by_cases hi : i ∈ p
    · obtain ⟨b,h⟩ := (C.S i).interpolate _ _ _ _ (rc i hi) (ye i hi) (det i hi)
      exact ⟨b,fun _ => h⟩
    · exact ⟨0, fun h => (hi h).elim⟩
  choose b h using ex
  exact Gives.note_le (p := s) ⟨p, fun i _ => i.property, b, fun j => by
    rw [C.op_op, C.op_congr (fun i hi => h i hi j)]⟩

lemma note_custom_le (p : Finset s) (m : α → Mark I) (y : α → C.Maps)
    (bound : ∀ j (i : s), i ∉ p → m j i = 0)
    (ye : ∀ i ∈ p, ∀ j, y j i * (C.S i).e = y j i)
    (det : ∀ i ∈ p, ∀ j k, m j i = m k i → y j i = y k i) :
    C.note (fun j => C.op p (y j) C.u) ≤ C.note (fun j => C.mark (m j)) := by
  simp only [fun j => C.mark_eq p (bound j)]
  exact C.note_cards_le _ _ (fun j i => (C.frame i).r (m j i)) _ m
    (fun i _ _ _ => (C.frame i).rc _ _) ye det

lemma note_custom (p : Finset s) (m : α → Mark I) (y r : α → C.Maps)
    (bound : ∀ j (i : s), i ∉ p → m j i = 0)
    (ye : ∀ i ∈ p, ∀ j, y j i * (C.S i).e = y j i)
    (det : ∀ i ∈ p, ∀ j k, m j i = m k i → y j i = y k i)
    (ry : ∀ i ∈ p, ∀ j k, r j i * y k i = if m j i = m k i then (C.S i).e else 0) :
    C.note (fun j => C.op p (y j) C.u) = C.note (fun j => C.mark (m j)) := by
  apply (C.note_custom_le p m y bound ye det).antisymm
  simp only [fun j => C.mark_eq p (bound j)]
  exact C.note_cards_le _ _ r _ m ry
    (fun i _ _ => (C.frame i).ce _) (fun i _ _ _ h => congrArg (C.frame i).c h)
end

lemma note_le_of_finite {C : Pre O K s} {x y : α → C.V}
    (h : ∀ (β : Type) [Finite β] (f : β → α), C.note (x ∘ f) ≤ C.note (y ∘ f)) :
    C.note x ≤ C.note y :=
  note_le_iff_forall.mpr fun _ _ f => note_le_iff.mp (h _ f)

lemma note_eq_of_finite {C : Pre O K s} {x y : α → C.V}
    (h : ∀ (β : Type) [Finite β] (f : β → α), C.note (x ∘ f) = C.note (y ∘ f)) :
    C.note x = C.note y :=
  le_antisymm (note_le_of_finite fun _ _ f => (h _ f).le)
    (note_le_of_finite fun _ _ f => (h _ f).ge)

lemma note_mark_le {m n : α → Mark I}
    (det : ∀ (i : s) j k, m j i = m k i → n j i = n k i) :
    C.note (fun j => C.mark (n j)) ≤ C.note (fun j => C.mark (m j)) := by
  apply note_le_of_finite
  intro β _ f
  obtain ⟨p,h⟩ := Mark.bounds s (Sum.elim (m ∘ f) (n ∘ f))
  have e (j) : C.mark (n (f j)) = C.op p (C.col (n (f j))) C.u :=
    C.mark_eq p (h (.inr j))
  simp only [Function.comp_def, e]
  exact C.note_custom_le p _ _ (fun j => h (.inl j))
    (fun i _ _ => (C.frame i).ce _) (fun i _ _ _ g => congrArg (C.frame i).c (det i _ _ g))

lemma note_mark_eq {m n : α → Mark I}
    (det : ∀ (i : s) j k, m j i = m k i ↔ n j i = n k i) :
    C.note (fun j => C.mark (m j)) = C.note (fun j => C.mark (n j)) :=
  (C.note_mark_le (fun i j k => (det i j k).mpr)).antisymm
    (C.note_mark_le (fun i j k => (det i j k).mp))

lemma one_le_note_mark (m : α → Mark I) : 1 ≤ C.note (fun j => C.mark (m j)) := by
  simpa using C.note_mark_le (n := fun _ => 0) (m := m) (fun _ _ _ _ => rfl)

@[simp] lemma note_mark_const (m) : C.note (fun _ : α => C.mark m) = 1 := by
  simpa using C.note_mark_eq (m := fun _ : α => m) (n := fun _ => 0) (by simp)

private lemma zip_finite [Finite α] (m n : α → Mark I) :
    C.note (fun j => C.mark ((m j).zip (n j))) =
      C.note (fun j => C.t (C.mark (m j)) (C.mark (n j))) := by
  obtain ⟨p,h⟩ := Mark.bounds s (Sum.elim m n)
  have l (j) (i : s) : i ∉ p → m j i = 0 := h (.inl j) i
  have r (j) (i : s) : i ∉ p → n j i = 0 := h (.inr j) i
  simp only [fun j => C.mark_eq p (l j), fun j => C.mark_eq p (r j),
    ← C.op_nat C.valid.nat, C.t_u_u]
  symm
  apply C.note_custom _ _ _ (fun j i =>
    (C.S i).t ((C.frame i).r (m j i)) ((C.frame i).r (n j i)))
  · intro j i hi
    rw [Mark.zip_apply, l j i hi, r j i hi]
    rfl
  · intro i _ j
    rw [← (C.S i).te, (C.S i).tt]
    simp only [col, Frame.ce]
  · intro i _ j k e
    rw [Mark.zip_apply, Mark.zip_apply, Nat.pair_eq_pair] at e
    simp only [col, e.1,e.2]
  · intro i _ j k
    rw [(C.S i).tt]
    simp only [col, Frame.rc, Mark.zip_apply, Nat.pair_eq_pair]
    by_cases a : m j i = m k i <;> by_cases b : n j i = n k i <;> simp [a,b,(C.S i).te]

@[simp] lemma note_mark_zip (m n : α → Mark I) :
    C.note (fun j => C.mark ((m j).zip (n j))) =
      C.note (fun j => C.mark (m j)) * C.note (fun j => C.mark (n j)) := by
  rw [← note_t]
  exact note_eq_of_finite (fun _ _ f => C.zip_finite (m ∘ f) (n ∘ f))

@[simp] lemma note_tag (p : α → Finset I) (j : α → ℕ) (x : α → C.V) :
    C.note (fun i => C.tag (p i) (j i) (x i)) =
      C.note (fun i => C.mark (.tag (p i) (j i))) * C.note x :=
  C.note_label _ _

@[simp] lemma bill_mark (m) : C.bill (C.mark m) = 1 :=
  C.note_mark_const _

@[simp] lemma bill_label (m x) : C.bill (C.label m x) = C.bill x := by
  simp [label]

@[simp] lemma bill_tag (p j x) : C.bill (C.tag p j x) = C.bill x :=
  C.bill_label _ _

end Pre

end OAI.NumberTheory.Langlands.BlochKato.Price
