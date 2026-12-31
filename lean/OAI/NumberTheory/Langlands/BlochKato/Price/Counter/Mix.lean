module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Counter.Reindex

/-!
# Mixed coefficient extraction
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price.Counter

open scoped Classical
open Finset

variable {O K I : Type} [CommRing O] [CommRing K] [Algebra O K] {s : Set I}
variable (C : Pre O K s)
variable {α ι : Type} [Fintype ι]

def diff (x : α × Finset ι → C.V) (a : α) :=
  ∑ m : Finset ι, ((-1 : ℤ) ^ m.card) • x (a, m)

lemma diff_mono {x y : α × Finset ι → C.V} (h : C.note x ≤ C.note y) :
    C.note (diff C x) ≤ C.note (diff C y) := by
  apply Pre.note_lin_le h
  intro _ _ _ f g e a
  simp only [diff, map_sum, map_zsmul, e]

variable [Finite s]

def mix : C.Doc (α × Finset ι) →+ C.Doc α where
  toFun := descend (fun x => C.note (diff C x)) (diff_mono C)
  map_zero' := by
    rw [← Pre.note_zero, descend_note]
    have : diff C (fun _ : α × Finset ι => 0) = fun _ => 0 := by funext a; simp [diff]
    rw [this, Pre.note_zero]
  map_add' := by
    intro d e
    obtain ⟨x, rfl⟩ := C.note_surjective d
    obtain ⟨y, rfl⟩ := C.note_surjective e
    rw [← C.note_pair_patch, descend_note, descend_note, descend_note, ← C.note_pair_patch]
    congr 1
    funext a
    simp only [diff, Pre.pair, smul_add, sum_add_distrib, map_sum, map_zsmul]

lemma mix_note (x : α × Finset ι → C.V) : mix C (C.note x) = C.note (diff C x) :=
  descend_note _ (diff_mono C) _

lemma mix_mono : Monotone (mix C (α := α) (ι := ι)) := by
  intro d e
  obtain ⟨x, rfl⟩ := C.note_surjective d
  obtain ⟨y, rfl⟩ := C.note_surjective e
  rw [mix_note, mix_note]
  exact diff_mono C

/-- A gate closes if the mask intersects the given set of slots. -/
def screen (q : Finset ι) (x : α → C.V) (a : α × Finset ι) :=
  if Disjoint q a.2 then x a.1 else 0

def packet (q : Finset ι) (x : C.Doc α) :=
  C.note (screen C q (fun _ => C.u)) * pullback C Prod.fst x

section
omit [Fintype ι]

lemma packet_note (q : Finset ι) (x : α → C.V) :
    packet C q (C.note x) = C.note (screen C q x) := by
  unfold packet
  rw [pullback_note, ← C.note_t]
  have e : C.note (screen C q x) =
      C.note (fun a => C.t C.u (screen C q x a)) := by simp
  rw [e]
  congr 1
  funext a
  unfold screen
  split <;> simp

lemma packet_empty (x : C.Doc α) :
    packet C (∅ : Finset ι) x = pullback C Prod.fst x := by
  have : screen C (∅ : Finset ι) (fun _ : α => C.u) = fun _ => C.u := by
    funext a; simp [screen]
  simp [packet, this]

variable [DecidableEq ι]

lemma packet_mul (q r : Finset ι) (x y : C.Doc α) :
    packet C q x * packet C r y = packet C (q ∪ r) (x*y) := by
  obtain ⟨u, rfl⟩ := C.note_surjective x
  obtain ⟨v, rfl⟩ := C.note_surjective y
  rw [packet_note, packet_note, ← C.note_t, ← C.note_t, packet_note]
  congr 1
  funext a
  by_cases h : Disjoint q a.2 <;> by_cases k : Disjoint r a.2 <;>
    simp [screen, disjoint_union_left, h, k]

lemma packet_product (f : ι → C.Doc α) (w : ι → ι) (q : Finset ι) :
    ∏ i ∈ q, packet C {w i} (f (w i)) = packet C (q.image w) (∏ i ∈ q, f (w i)) := by
  induction q using Finset.induction_on with
  | empty => simp [packet_empty]
  | @insert i q h ih =>
    rw [prod_insert h, prod_insert h, ih, packet_mul, image_insert, singleton_union]

end
variable [DecidableEq ι]

lemma mix_packet (q : Finset ι) (d : C.Doc α) :
    mix C (packet C q d) = if q = univ then d else 0 := by
  obtain ⟨x, rfl⟩ := C.note_surjective d
  rw [packet_note, mix_note]
  have e (a : α) : diff C (screen C q x) a = if q = univ then x a else 0 := by
    have D : univ.filter (Disjoint q) = qᶜ.powerset := by
      ext
      simp [Finset.disjoint_right, Finset.subset_iff]
    simp [diff, screen, ← sum_filter, D, ← sum_smul, sum_powerset_neg_one_pow_card]
  split
  · congr 1
    funext a
    rw [e, ite_eq_left ‹_›]
  · rw [← Pre.note_zero]
    congr 1
    funext a
    rw [e, ite_eq_right ‹_›]

variable (ι) in
def copies := (univ.filter fun w : ι → ι => univ.image w = univ).card

lemma copies_pos : 0 < copies ι :=
  Finset.card_pos.mpr ⟨id, mem_filter.mpr ⟨mem_univ _, image_id⟩⟩

lemma mix_power (f : ι → C.Doc α) (d : C.Doc α) :
    mix C ((∑ i, packet C {i} (f i)) ^ (Fintype.card ι) * pullback C Prod.fst d) =
      Nat.cast (copies ι) * ((∏ i, f i) * d) := by
  have exp := Fintype.prod_sum (κ := fun _ : ι => ι) (fun _ i => packet C {i} (f i))
  rw [Finset.prod_const, card_univ] at exp
  rw [exp, sum_mul, map_sum]
  simp only [packet_product]
  rw [← packet_empty C d]
  simp only [packet_mul, union_empty, mix_packet, ← sum_filter]
  rw [copies, ← nsmul_eq_mul, ← sum_const]
  apply sum_congr rfl
  intro w hw
  have surj : Function.Surjective w := by
    intro i
    have : i ∈ univ.image w := by rw [(mem_filter.mp hw).2]; exact mem_univ _
    obtain ⟨j, _, e⟩ := mem_image.mp this
    exact ⟨_, e⟩
  rw [(Finite.surjective_iff_bijective.mp surj).prod_comp f]

end OAI.NumberTheory.Langlands.BlochKato.Price.Counter
