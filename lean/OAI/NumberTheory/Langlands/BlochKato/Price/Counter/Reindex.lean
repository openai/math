module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Hom
public import OAI.NumberTheory.Langlands.BlochKato.Price.Counter.Coin

/-!
# Bill transportation

Reindexing tuple documents and pushing bills along strict pre-homs.
-/

@[expose] public section

noncomputable section

/-!
## Document pullback and replication
-/

namespace OAI.NumberTheory.Langlands.BlochKato.Price.Counter

variable {O K I : Type} [CommRing O] [CommRing K] [Algebra O K] {s : Set I} [Finite s]
variable {α β : Type} {C D : Pre O K s}

/-- Descend an operation on tuples to documents. -/
def descend (f : (α → C.V) → D.Doc β)
    (_ : ∀ {x y}, C.note x ≤ C.note y → f x ≤ f y)
    (d : C.Doc α) := f d.rep

omit [Finite s] in
lemma descend_note (f : (α → C.V) → D.Doc β)
    (h : ∀ {x y}, C.note x ≤ C.note y → f x ≤ f y) (x) :
    descend f h (C.note x) = f x :=
  le_antisymm (h (Pre.note_rep _).le) (h (Pre.note_rep _).ge)

/-- Reindexing. -/
def pullback (C : Pre O K s) (g : β → α) : C.Doc α →+* C.Doc β where
  toFun := descend (fun x => C.note (fun i => x (g i))) (fun h => Pre.note_le_pre h g)
  map_zero' := by rw [← Pre.note_zero, descend_note, Pre.note_zero]
  map_one' := by rw [← Pre.note_u, descend_note, Pre.note_u]
  map_add' := by
    intro d e
    obtain ⟨x, rfl⟩ := C.note_surjective d
    obtain ⟨y, rfl⟩ := C.note_surjective e
    rw [← C.note_pair_patch, descend_note]
    simp only [descend_note, C.note_pair_patch]
  map_mul' := by
    intro d e
    obtain ⟨x, rfl⟩ := C.note_surjective d
    obtain ⟨y, rfl⟩ := C.note_surjective e
    rw [← C.note_t, descend_note]
    simp only [descend_note, C.note_t]

lemma pullback_note (g : β → α) (x : α → C.V) :
    pullback C g (C.note x) = C.note (fun i => x (g i)) :=
  descend_note _ (fun h => Pre.note_le_pre h g) x

lemma pullback_mono (g : β → α) : Monotone (pullback C g) := by
  intro d e
  obtain ⟨x, rfl⟩ := C.note_surjective d
  obtain ⟨y, rfl⟩ := C.note_surjective e
  rw [pullback_note, pullback_note]
  exact fun h => Pre.note_le_pre h g

def fan (C : Pre O K s) (α : Type) : C.Doc Unit →+* C.Doc α :=
  pullback C (fun _ => ())

lemma fan_bill (α : Type) (x : C.V) :
    fan C α (C.bill x) = C.note (fun _ => x) :=
  pullback_note _ _

lemma pullback_fan (g : β → α) (d : C.Doc Unit) :
    pullback C g (fan C α d) = fan C β d := by
  obtain ⟨x, rfl⟩ := C.bill_surjective d
  rw [fan_bill, pullback_note, fan_bill]

end OAI.NumberTheory.Langlands.BlochKato.Price.Counter

/-!
## Pushing bills through a homomorphism
-/

namespace OAI.NumberTheory.Langlands.BlochKato.Price.Counter

variable {O K I : Type} [CommRing O] [CommRing K] [Algebra O K] {s : Set I}
variable {C D E : Pre O K s} (f : C.Hom D)

lemma bill_act (C : Pre O K s) (i a x) : C.bill (C.act i a x) ≤ C.bill x :=
  Pre.gives_act i.property a (fun _ : Unit => x) |>.note_le

def stamp (x : C.Doc Unit) : D.Doc Unit :=
  descend (fun y => D.note (fun i => f.map (y i))) (fun h => f.note_le h) x

lemma stamp_bill (x) :
    stamp f (C.bill x) = D.bill (f.map x) :=
  descend_note _ (fun h => f.note_le h) (fun _ => x)

variable [Finite s]

def push : C.Doc Unit →+* D.Doc Unit where
  toFun := stamp f
  map_zero' := by rw [← C.bill_zero, stamp_bill, map_zero, D.bill_zero]
  map_one' := by rw [← C.bill_u, stamp_bill, f.u, D.bill_u]
  map_add' := by
    intro x y
    obtain ⟨u, rfl⟩ := C.bill_surjective x
    obtain ⟨v, rfl⟩ := C.bill_surjective y
    rw [← C.bill_pair_patch, stamp_bill, stamp_bill, stamp_bill,
        f.bill_map_pair (by simp), D.bill_pair_patch]
  map_mul' := by
    intro x y
    obtain ⟨u, rfl⟩ := C.bill_surjective x
    obtain ⟨v, rfl⟩ := C.bill_surjective y
    rw [← C.bill_t, stamp_bill, stamp_bill, stamp_bill, f.t, D.bill_t]

lemma push_bill (x) : push f (C.bill x) = D.bill (f.map x) := stamp_bill f x

lemma push_coin (a) : push f (coin C a) = coin D a := by
  rw [coin, push_bill, map_smul, f.u, coin]

lemma push_mono : Monotone (push f) := by
  intro x y
  obtain ⟨u, rfl⟩ := C.bill_surjective x
  obtain ⟨v, rfl⟩ := C.bill_surjective y
  rw [push_bill, push_bill]
  exact fun h => f.note_le h

end OAI.NumberTheory.Langlands.BlochKato.Price.Counter
