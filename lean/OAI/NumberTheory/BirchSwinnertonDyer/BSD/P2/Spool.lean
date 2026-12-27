module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.AssemblyRestrict
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Gauss.TensorCat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.JetsUL
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Ultra.Linear
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.UltraComplete
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesWidth
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Quotient


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter

namespace BSD.P2
open SharedCat H Gauss

attribute [local instance 2000] Preorder.smallCategory

variable {ι : Type}

/-- Presentations of section tables at every cap. -/
structure Screen (u : Factorial) (P : ι → Pencil) (a : ι → ℚ) where
  C (D : Pole) : TensorCat.{0}
  tp (D : Pole) : C D
  tab (D : Pole) : Table P (Subobject (tp D))
  valid (D : Pole) : (tab D).Valid u a D.width

namespace Screen

variable {u : Factorial} {P : ι → Pencil} {a : ι → ℚ}

abbrev tape {A : Arith.{0}} {T : Tape A} {J : T.Jets P}
    (h : J.Valid u a) : Screen u P a where
  C _ := TensorCat.of A.G
  tp D := A.η.obj (T.obj D.width)
  tab D := J.table D.width
  valid _ := h.table _

variable (s : Screen u P a)

def room (D p : Pole) : Subobject (s.tp D) := (s.tab D).cut (D-p)⁺

theorem room_inf (D p q : Pole) :
    s.room D (p ⊓ q) = s.room D p ⊓ s.room D q := by
  unfold room
  have hs {X Y : Pole} := (s.valid D (Function.Embedding.ofIsEmpty (α := Empty))).sup (A := X) (B := Y)
  dsimp [Table.restrict] at hs
  rw [← hs (posPart_nonneg _) (posPart_nonneg _), sub_inf]
  simp [posPart, sup_assoc, sup_left_comm]

theorem room_mono (D : Pole) : Monotone (s.room D) :=
  Monotone.of_map_inf (s.room_inf D)

def inclusion (D : Pole) {p q} (h : p ≤ q) :
    (s.room D p : s.C D) ⟶ (s.room D q : s.C D) :=
  Subobject.ofLE _ _ (s.room_mono D h)

theorem inclusion_arrow (D : Pole) {p q} (h : p ≤ q) :
    s.inclusion D h ≫ (s.room D q).arrow = (s.room D p).arrow := by simp [inclusion]

theorem inclusion_cut (D : Pole) {p q} (h : p ≤ q) :
    (imageSubobject (s.inclusion D h)).push (s.room D q).arrow = s.room D p := by
  rw [← Subobject.image_comp, s.inclusion_arrow, Subobject.image_arrow]

@[instance_reducible] def spool (D : Pole) : Wire (s.C D) :=
  Sheet.ofIncl (fun p => s.room D p) (s.inclusion D)
    (by
      intro p
      rw [← cancel_mono (s.room D p).arrow, s.inclusion_arrow, Category.id_comp])
    (by
      intro p q r h g
      rw [← cancel_mono (s.room D r).arrow, Category.assoc, s.inclusion_arrow,
        s.inclusion_arrow, s.inclusion_arrow])
    (by intros; unfold inclusion; infer_instance)
    (by
      intro p q r h g
      apply Subobject.push_injective (s.room D r).arrow
      rw [Subobject.push_inf, s.inclusion_cut, s.inclusion_cut, s.inclusion_cut, s.room_inf])

def port (D p : Pole) : (s.spool D).obj p ⟶ s.tp D :=
  (s.room D p).arrow

instance (D p : Pole) : Mono (s.port D p) := inferInstanceAs (Mono (s.room D p).arrow)

theorem port_cut (D : Pole) {p q} (h : p ≤ q) :
    ((s.spool D).cut h).push (s.port D q) = s.room D p := s.inclusion_cut D h

theorem lengths (D : Pole) : (s.spool D).HasLengthsBelow 1 D := by
  intro p h
  change size (s.room D p) = _
  have hs := (s.valid D (Function.Embedding.ofIsEmpty (α := Empty))).size_eq (sub_nonneg.mpr h)
  dsimp [Table.restrict] at hs
  rw [room, posPart_eq_self.mpr (sub_nonneg.mpr h), hs]
  simp


/-- Net of caps. -/
abbrev Index := ℕ × Pole

def net : Ultrafilter Index := Ultrafilter.of atTop

instance : CountablyIncomplete net :=
  ⟨Prod.fst, tendsto_atTop.2 fun n =>
    Ultrafilter.of_le _ ((eventually_ge_atTop (n, (0 : Pole))).mono fun _ h => h.1)⟩

theorem eventually_cap (p : Pole) : ∀ᶠ i : Index in net, p ≤ i.2 :=
  Ultrafilter.of_le _ ((eventually_ge_atTop ((0 : ℕ), p)).mono fun _ le => le.2)

lemma below (p) : ∀ᶠ i : Index in net, (s.spool i.2).HasLengthsBelow 1 p :=
  (eventually_cap p).mono fun i le => (s.lengths i.2).mono le

abbrev last := Ultra.std (fun i : Index => (s.C i.2).carrier) net

lemma bounded (p) : s.last.Bounded (fun i => (s.spool i.2).obj p) :=
  Wire.bounded_ultra_of_local _ s.below p

abbrev wire : Wire s.last.UL :=
  Sheet.ultra s.last _ s.bounded

lemma hasLengths : s.wire.HasLengths 1 :=
  Wire.lengths_ultra _ s.bounded s.below

end Screen
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
