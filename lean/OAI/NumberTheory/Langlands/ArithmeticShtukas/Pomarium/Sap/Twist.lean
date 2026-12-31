module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.Sap.Pull
import OAI.NumberTheory.Langlands.LatticeModifications.Shank
import OAI.NumberTheory.Langlands.Active.ActiveMore
import OAI.CategoryTheory.Langlands.TensorUnitCoherence
import OAI.NumberTheory.Langlands.AcBasic
import OAI.NumberTheory.Langlands.AcReassociation

/-! # Switching the last two spectators -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.Sap

open CategoryTheory.Langlands
open LatticeModifications
open scoped Ac

variable {N C : Ac.{0}} [Tensor N] {F : AF N C} (A : Active F) {X Y Y' Z : N}

def twist (X Y Z : N) : Mor ((X ⊗ₒ Y) ⊗ₒ Z) ((X ⊗ₒ Z) ⊗ₒ Y) :=
  (tAssoc ..).hom ≫ₐ X ◁ₐ (tBraid ..).hom ≫ₐ (tAssoc ..).inv

lemma twist_assoc :
    twist X Y Z ≫ₐ (tAssoc ..).hom = (tAssoc ..).hom ≫ₐ X ◁ₐ (tBraid ..).hom := by
  rw [twist, Mor.seq_assoc, Mor.seq_assoc, IsoA.inv_hom, Mor.seq_aid]

lemma twist_twist :
    twist X Y Z ≫ₐ twist X Z Y = aid _ := by
  rw [twist.eq_def X Z, raₐ% twist_assoc, ← raₐ% wl_seq, tSymmetry, tMap_aid, Mor.aid_seq,
    IsoA.hom_inv]

lemma twist_unit :
    twist X (tUnit N) Z ≫ₐ (tRUnit ..).hom = (tRUnit ..).hom ▷ₐ Z := by
  rw [← tAssoc_tRUnit, raₐ% twist_assoc, ← wl_seq, tBraid_tRUnit, tTriangle]

lemma twist_through (f : Mor (F Y) (F Y')) :
    A.wr (A.wl X f) Z ≫ₐ F.map (twist X Y' Z) =
      F.map (twist X Y Z) ≫ₐ A.wl (X ⊗ₒ Z) f := by
  apply (F.map_isIso (tAssoc X Z Y').hom_isIso).cancel_right.mp
  rw [Mor.seq_assoc, ← F.map_seq, twist_assoc, F.map_seq, raₐ% A.w_assoc, Mor.seq_assoc,
    A.wl_assoc, ← raₐ% F.map_seq, twist_assoc, raₐ% F.map_seq, ← A.wl_passive,
    ← A.wl_seq, A.wr_braid, A.wl_seq, A.wl_passive]

lemma twist_pop (p : Mor (F Y) (F (tUnit N))) :
    F.map (twist X Y Z) ≫ₐ pop A p (X ⊗ₒ Z) = A.wr (pop A p X) Z := by
  rw [pop, pop, A.wr_seq, A.wr_passive, ← raₐ% twist_through, ← F.map_seq, twist_unit]

lemma unit_twist :
    (tRUnit ..).inv ▷ₐ Z ≫ₐ twist X (tUnit N) Z = (tRUnit ..).inv := by
  apply (tRUnit _).hom_isIso.cancel_right.mp
  rw [Mor.seq_assoc, twist_unit, ← wr_seq, IsoA.inv_hom, tMap_aid, IsoA.inv_hom]

lemma add_twist (p : Mor (F (tUnit N)) (F Y)) :
    Column.add A p (X ⊗ₒ Z) ≫ₐ F.map (twist X Z Y) = A.wr (Column.add A p X) Z := by
  rw [Column.add, Column.add, A.wr_seq, A.wr_passive, ← unit_twist, F.map_seq,
    Mor.seq_assoc, Mor.seq_assoc, ← raₐ% twist_through, ← F.map_seq, twist_twist, F.map_aid,
    Mor.seq_aid]

open Column
variable {G : Type} [AddCommGroup G]

def turn (R : Graded N G) (x : Atom N G) (Y Z : N) :
    Ent R A (plus (plus x Y) Z) (plus (plus x Z) Y) :=
  Ent.ofEq R A rfl (F.map (twist ..))

variable {R : Graded N G} {x y : Atom N G}

lemma turn_turn :
    Ent.seq (turn A R x Y Z) (turn A R x Z Y) = Ent.id .. := by
  rw [turn, turn, Ent.ofEq_seq, ← F.map_seq, twist_twist, F.map_aid]
  rfl

lemma pad_ofEq (e : x.g = y.g) (f : Mor (F x.aux) (F y.aux)) :
    pad (Ent.ofEq (x := x) (y := y) R A e f) Z =
      Ent.ofEq (x := plus x Z) (y := plus y Z) R A e (A.wr f Z) := by
  rw [pad, Ent.ofEq, Car.whiskR_regrade, Car.whiskR_pure]
  rfl

lemma turn_eject (p : Mor (F Y) (F (tUnit N))) :
    Ent.seq (turn A R x Y Z) (eject A p R (plus x Z)) = pad (eject A p R x) Z := by
  rw [turn, eject, Ent.ofEq_seq, eject, pad_ofEq, twist_pop]

lemma into_turn (p : Mor (F (tUnit N)) (F Y)) :
    Ent.seq (into A p R (plus x Z)) (turn A R x Z Y) = pad (into A p R x) Z := by
  rw [turn, into, Ent.ofEq_seq, into, pad_ofEq, add_twist]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.Sap
