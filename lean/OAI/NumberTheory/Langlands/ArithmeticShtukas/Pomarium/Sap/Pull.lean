module

public import OAI.NumberTheory.Langlands.LatticeModifications.Column
import OAI.CategoryTheory.Langlands.TensorUnitCoherence
import OAI.NumberTheory.Langlands.AcBasic
import OAI.NumberTheory.Langlands.Active.ActiveMore
import OAI.NumberTheory.Langlands.AcReassociation

/-! # Removing the last spectator through a row

Dual to `LatticeModifications.Column.into`.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.Sap

open CategoryTheory.Langlands
open LatticeModifications
open scoped Ac

variable {N C : Ac.{0}} [Tensor N] {F : AF N C} (A : Active F)
  {X Y Z a : N} (p : Mor (F a) (F (tUnit N)))

def pop (X : N) : Mor (F (X ⊗ₒ a)) (F X) :=
  A.wl X p ≫ₐ F.map (tRUnit X).hom

def shift (X : N) : Mor (F (a ⊗ₒ X)) (F X) :=
  A.wr p X ≫ₐ F.map (tLUnit X).hom

lemma braid_shift :
    F.map (tBraid ..).hom ≫ₐ shift A p X = pop A p X := by
  rw [shift, pop, ← raₐ% A.wl_braid, ← F.map_seq, tBraid_tLUnit]

lemma flip_shift (f : Mor (F X) (F Y)) (h : A.Commute f p) :
    A.wl a f ≫ₐ shift A p Y = shift A p X ≫ₐ f := by
  rw [shift, shift, ← raₐ% h.symm.eq, Mor.seq_assoc, A.wl_unit]

lemma move_shift :
    F.map (tAssoc ..).hom ≫ₐ shift A p (Y ⊗ₒ Z) = A.wr (shift A p Y) Z := by
  rw [shift, shift, A.wr_seq, A.wr_passive,
    ← raₐ% A.wr_assoc, ← F.map_seq, tAssoc_tLUnit]

variable {G : Type} [AddCommGroup G] {R : Graded N G}

lemma whisk_pop {g} (f : Car R A g X Y) (h : A.Commute f.arr p) :
    (f.whiskR a).arr ≫ₐ A.wr (pop A p Y) (R.v g) = pop A p X ≫ₐ f.arr := by
  rw [Car.whiskR, Car.arr_mk, Car.whiskL, Car.arr_mk, Mor.seq_assoc, Mor.seq_assoc,
    ← A.wr_passive, ← A.wr_seq, ← braid_shift, ← raₐ% F.map_seq, IsoA.inv_hom,
    F.map_aid, Mor.aid_seq, ← move_shift, Mor.seq_assoc, ← raₐ% F.map_seq, IsoA.inv_hom,
    F.map_aid, Mor.aid_seq, flip_shift _ _ _ h, raₐ% braid_shift]

def eject (R : Graded N G) (x : Atom N G) : Ent R A (Column.plus x a) x :=
  Ent.ofEq R A rfl (pop A p x.aux)

abbrev pad {x y : Atom N G} {A : Active F} (f : Ent R A x y) (a : N) :
    Ent R A (Column.plus x a) (Column.plus y a) := f.whiskR a

lemma seq_eject {x y} (f : Ent R A x y) (h : A.Commute f.arr p) :
    Ent.seq (pad f a) (eject A p R y) = Ent.seq (eject A p R x) f := by
  rw [Ent.seq, eject, Ent.ofEq, Car.thenTo_regrade, Ent.seq, eject, Ent.ofEq, Car.regrade_thenTo]
  apply Car.ext
  rw [Car.arr_thenTo, Car.arr_thenTo, Car.arr_pure, Mor.seq_assoc, Car.act_pure]
  exact (whisk_pop A p f h).trans (congrArg (_ ≫ₐ ·) (Car.eta_act f)).symm

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.Sap
