module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Counter.Duality
public import OAI.NumberTheory.Langlands.BlochKato.Price.Counter.Reindex

/-!
# Delivery in document notation

Documents let us work with multiplication. Decks are powered column
tuple documents. Thanks to column finiteness, the document order here
is true simultaneous supply.
-/

@[expose] public section

noncomputable section

/-!
## Finite column range
-/

namespace OAI.NumberTheory.Langlands.BlochKato.Price.Counter

variable {k I : Type} [NormedField k]

def footprint (P : Pencil k I) :=
  P.support.biUnion fun i => (P i).support

lemma footprint_outside (P : Pencil k I) (m) {j} (h : j ∉ footprint P) :
    P m j = 0 := by
  by_contra ne
  have nz : P m ≠ 0 := fun e => ne (by rw [e]; rfl)
  exact h (Finset.mem_biUnion.mpr
    ⟨m, Finsupp.mem_support_iff.mpr nz, Finsupp.mem_support_iff.mpr ne⟩)

variable [IsUltrametricDist k] {s : Set I} (C : Pre (o k) k s)

lemma col_outside (P : Pencil k I) {j} (h : j ∉ footprint P) : col C P j = 0 := by
  simp [col, Finsupp.sum, footprint_outside P _ h]

lemma col_range (P : Pencil k I) : (Set.range (col C P)).Finite := by
  refine (((footprint P).finite_toSet.image (col C P)).insert 0).subset ?_
  rintro _ ⟨j, rfl⟩
  by_cases h : j ∈ footprint P
  · exact Set.mem_insert_of_mem _ ⟨j, h, rfl⟩
  · simp [col_outside C P h]

lemma rows_range (P : Pencil k I) (x : C.V) (n : ℕ) :
    (Set.range (rows C P x n)).Finite := by
  induction n with
  | zero => exact (Set.finite_singleton x).subset (by rintro _ ⟨_, rfl⟩; exact rfl)
  | succ n h =>
    refine ((col_range C P).image2 (fun u v => C.t u v) h).subset ?_
    rintro _ ⟨j, rfl⟩
    exact ⟨_, ⟨_, rfl⟩, _, ⟨_, rfl⟩, rfl⟩

end OAI.NumberTheory.Langlands.BlochKato.Price.Counter

/-!
## Delivery in document notation
-/

namespace OAI.NumberTheory.Langlands.BlochKato.Price.Counter

open scoped Classical

variable {k I : Type} [NormedField k] [IsUltrametricDist k] {s : Set I}
variable (C : Pre (o k) k s)

lemma column_eq (P : Pencil k I) (x : C.V) (j) :
    C.column P x j = C.t (col C P j) x := by
  simp only [Pre.column, Pre.label, col, Finsupp.sum, map_sum, map_smul,
    LinearMap.sum_apply, LinearMap.smul_apply]

lemma delivery_one (t : Test k I) (x y : C.V) :
    Delivery C t 1 x y ↔ C.Deal t.Q x t.P y := by
  constructor
  · rintro ⟨p, h, a, e⟩
    refine ⟨p, h, a, fun j => ?_⟩
    rw [column_eq, column_eq]
    exact e (fun _ => j)
  · rintro ⟨p, h, a, e⟩
    refine ⟨p, h, a, fun j => ?_⟩
    specialize e (j 0)
    rw [column_eq, column_eq] at e
    exact e

abbrev Jobs (n : ℕ) := Fin n → ℕ

/-- All independent column words. -/
def deck (P : Pencil k I) (n : ℕ) : C.Doc (Jobs n) :=
  ∏ i : Fin n, C.note (fun j => col C P (j i))

lemma rows_product {α : Type} (P : Pencil k I) (x : C.V)
    (n : ℕ) (f : α → Jobs n) :
    C.note (fun j => rows C P x n (f j)) =
      (∏ i : Fin n, C.note (fun j => col C P (f j i))) * C.note (fun _ => x) := by
  unfold rows
  induction n with
  | zero => rw [Fin.prod_univ_zero, one_mul]; rfl
  | succ n ih =>
    simp only [table, C.note_t]
    rw [ih (fun j => Fin.tail (f j)), Fin.prod_univ_succ, mul_assoc]
    rfl

variable [Finite s]

lemma deck_rows (P : Pencil k I) (n) (x : C.V) :
    deck C P n * fan C _ (C.bill x) = C.note (rows C P x n) := by
  rw [fan_bill]
  exact (rows_product C P x n id).symm

def Match (t : Test k I) (n) (x y : C.Doc Unit) :=
  deck C t.P n * fan C _ y ≤ deck C t.Q n * fan C _ x

lemma match_bill (t : Test k I) (n) (x y) :
    Match C t n (C.bill x) (C.bill y) ↔ Delivery C t n x y := by
  rw [Match, deck_rows, deck_rows]
  exact Pre.note_le_iff_of_finite (rows_range ..)

lemma match_zero (t : Test k I) (x y) :
    Match C t 0 x y ↔ y ≤ x := by
  simp only [Match, deck, Fin.prod_univ_zero, one_mul]
  refine ⟨?_, fun l => pullback_mono _ l⟩
  obtain ⟨u, rfl⟩ := C.bill_surjective x
  obtain ⟨v, rfl⟩ := C.bill_surjective y
  rw [fan_bill, fan_bill]
  exact fun l => Pre.bill_le l (fun _ => 0)

lemma deck_add (P : Pencil k I) (m n) :
    deck C P (m+n) =
      pullback C (fun f i => f (i.castAdd n)) (deck C P m) *
      pullback C (fun f i => f (i.natAdd m)) (deck C P n) := by
  unfold deck
  rw [Fin.prod_univ_add]
  simp only [map_prod, pullback_note]

lemma Match.times {C : Pre (o k) k s} {t : Test k I} {m n x y z w}
    (h : Match C t m x y) (k' : Match C t n z w) :
    Match C t (m+n) (x*z) (y*w) := by
  unfold Match at *
  have hm := pullback_mono (β := Jobs (m+n)) (fun f (i : Fin m) => f (i.castAdd n)) h
  have hn := pullback_mono (β := Jobs (m+n)) (fun f (i : Fin n) => f (i.natAdd m)) k'
  simp only [map_mul, pullback_fan] at hm hn
  rw [deck_add, deck_add C t.Q, map_mul, map_mul,
    mul_mul_mul_comm, mul_mul_mul_comm _ _ (fan C _ x)]
  exact Pre.Doc.mul_mono hm hn

end OAI.NumberTheory.Langlands.BlochKato.Price.Counter
