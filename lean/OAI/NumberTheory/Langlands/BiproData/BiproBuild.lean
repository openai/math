module

public import OAI.NumberTheory.Langlands.BiproDefs

/-!
# Constructing biproduct data
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BiproData

open scoped Ac

variable {C : Ac} {ι : Type*} {κ : Type*} {X Y : ι → C}

/-- Singleton. -/
@[instance_reducible] def single (ι : Type*) [Nonempty ι] [Subsingleton ι] (A : C) :
    BiproData (fun _ : ι => A) where
  obj := A
  incl _ := aid _
  proj _ := aid _
  diag _ := Mor.aid_seq _
  off h := False.elim (h (Subsingleton.elim _ _))
  ext_out h := by simpa using h (Classical.arbitrary _)

/-- Change of summands by isomorphisms. -/
@[instance_reducible] def replace (P : BiproData X) (e : ∀ i, IsoA (Y i) (X i)) :
    BiproData Y where
  obj := P.obj
  incl i := (e i).hom ≫ₐ P.incl i
  proj i := P.proj i ≫ₐ (e i).inv
  diag i := by
    rw [Mor.seq_assoc, ← Mor.seq_assoc (P.incl i), P.diag, Mor.aid_seq, IsoA.hom_inv]
  off {i _} h := by
    rw [Mor.seq_assoc, ← Mor.seq_assoc (P.incl i), P.off h, Mor.zero_seq, Mor.seq_zero]
  ext_out h := P.ext_out fun i => by
    simpa using congrArg ((e i).inv ≫ₐ ·) (h i)

/-- Sum of biproducts. -/
@[instance_reducible] def sum (A : ι ⊕ κ → C)
    (P : BiproData (fun i => A (.inl i))) (Q : BiproData (fun j => A (.inr j))) :
    BiproData A where
  obj := bip P.obj Q.obj
  incl
    | .inl i => P.incl i ≫ₐ bip.inl
    | .inr j => Q.incl j ≫ₐ bip.inr
  proj
    | .inl i => bip.fst ≫ₐ P.proj i
    | .inr j => bip.snd ≫ₐ Q.proj j
  diag := by rintro (_|_) <;> simp [P.diag, Q.diag]
  off := by
    rintro (i|i) (j|j) h
    · simpa using P.off (show i ≠ j by rintro rfl; exact h rfl)
    · simp
    · simp
    · simpa using Q.off (show i ≠ j by rintro rfl; exact h rfl)
  ext_out h := by
    apply bip.ext_out
    · apply P.ext_out
      intro i; simpa using h (.inl i)
    · apply Q.ext_out
      intro j; simpa using h (.inr j)

/-- Same data with carrier object fixed (useful for recursive constructions). -/
structure On (X : ι → C) (A : C) where
  incl : ∀ i, Mor (X i) A
  proj : ∀ i, Mor A (X i)
  diag : ∀ i, incl i ≫ₐ proj i = aid _
  off : ∀ {i j}, i ≠ j → incl i ≫ₐ proj j = 0
  ext_out : ∀ {Y} {f g : Mor A Y}, (∀ i, incl i ≫ₐ f = incl i ≫ₐ g) → f = g

abbrev toOn (P : BiproData X) : On X P.obj := { P with }

abbrev On.data {A : C} (P : On X A) : BiproData X := { P with obj := A }

end OAI.NumberTheory.Langlands.BiproData
