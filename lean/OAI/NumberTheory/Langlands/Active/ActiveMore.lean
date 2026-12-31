module

public import OAI.NumberTheory.Langlands.Active.ActiveBasic
import OAI.NumberTheory.Langlands.AcBasic
import OAI.NumberTheory.Langlands.AcReassociation

/-! Associativity and commutation in a premonoidal action. -/

public section

namespace OAI.NumberTheory.Langlands.Active

open scoped Ac

variable {N C : Ac} [Tensor N] {F : AF N C} (A : Active F)
  {X X' Y Y' Z Z' : N}

private theorem hex (F : AF N C) (X Y Z : N) :
    F.map (tAssoc X Y Z).hom ≫ₐ F.map (tBraid X (Y ⊗ₒ Z)).hom ≫ₐ
      F.map (tAssoc Y Z X).hom =
    F.map ((tBraid X Y).hom ▷ₐ Z) ≫ₐ F.map (tAssoc Y X Z).hom ≫ₐ
      F.map (Y ◁ₐ (tBraid X Z).hom) := by
  simp only [← F.map_seq, tHexagon]

/-- Associativity at the middle wire. -/
theorem w_assoc (X : N) (g : Mor (F Y) (F Y')) (Z : N) :
    A.wr (A.wl X g) Z ≫ₐ F.map (tAssoc X Y' Z).hom =
    F.map (tAssoc X Y Z).hom ≫ₐ A.wl X (A.wr g Z) := by
  apply (F.map_isIso (tBraid X (Y' ⊗ₒ Z)).hom_isIso).cancel_right.mp
  apply (F.map_isIso (tAssoc Y' Z X).hom_isIso).cancel_right.mp
  simp only [Mor.seq_assoc]
  rw [raₐ% A.wl_braid, A.wr_assoc, hex, raₐ% hex,
    ← A.wr_passive, ← raₐ% A.wr_seq, A.wl_braid,
    raₐ% A.wr_seq, A.wr_passive, raₐ% A.wr_assoc, A.wr_natural]

/-- Associativity at the right wire. -/
theorem wl_assoc (X Y : N) (h : Mor (F Z) (F Z')) :
    A.wl (X ⊗ₒ Y) h ≫ₐ F.map (tAssoc X Y Z').hom =
    F.map (tAssoc X Y Z).hom ≫ₐ A.wl X (A.wl Y h) := by
  apply (F.map_isIso (tBraid Z (X ⊗ₒ Y)).hom_isIso).cancel_left.mp
  apply (F.map_isIso (tAssoc Z X Y).hom_isIso).cancel_left.mp
  rw [← raₐ% A.wr_braid, ← raₐ% A.wr_assoc, hex, raₐ% hex,
    ← A.wr_passive, ← raₐ% A.wr_seq, A.wr_braid, raₐ% A.wr_seq,
    A.wr_passive, raₐ% A.w_assoc, ← A.wl_passive,
    ← A.wl_seq, A.wr_braid, A.wl_seq, A.wl_passive]

/-- Ordered action respects associativity. -/
theorem map_assoc (f : Mor (F X) (F X')) (g : Mor (F Y) (F Y')) (h : Mor (F Z) (F Z')) :
    A.map (A.map f g) h ≫ₐ F.map (tAssoc X' Y' Z').hom =
    F.map (tAssoc X Y Z).hom ≫ₐ A.map f (A.map g h) := by
  unfold map
  rw [A.wr_seq, A.wl_seq, Mor.seq_assoc, Mor.seq_assoc,
    A.wl_assoc, raₐ% A.w_assoc, raₐ% A.wr_assoc]

namespace Commute

variable {A} {f f' : Mor (F X) (F X')} {g g' : Mor (F Y) (F Y')}

theorem wl_left (c : A.Commute f g) (Z : N) : A.Commute (A.wl Z f) g := by
  apply (F.map_isIso (tAssoc Z X' Y').hom_isIso).cancel_right.mp
  rw [Mor.seq_assoc, A.wl_assoc, raₐ% A.w_assoc,
    Mor.seq_assoc _ (A.wr _ _), A.w_assoc, raₐ% A.wl_assoc, ← A.wl_seq, c.eq, A.wl_seq]

theorem wr_left (c : A.Commute f g) (Z : N) : A.Commute (A.wr f Z) g := by
  have e : A.wr f Z =
      F.map (tBraid X Z).hom ≫ₐ A.wl Z f ≫ₐ F.map (tBraid Z X').hom := by
    rw [← raₐ% A.wr_braid, ← F.map_seq, tSymmetry, F.map_aid, Mor.seq_aid]
  rw [e]
  exact (passive_left ..).seq_left ((c.wl_left Z).seq_left (passive_left ..))

theorem wl_right (c : A.Commute f g) (Z : N) : A.Commute f (A.wl Z g) :=
  (c.symm.wl_left Z).symm

theorem wr_right (c : A.Commute f g) (Z : N) : A.Commute f (A.wr g Z) :=
  (c.symm.wr_left Z).symm

theorem map_left {h : Mor (F Z) (F Z')} (c : A.Commute f g) (d : A.Commute h g) :
    A.Commute (A.map f h) g :=
  (c.wr_left _).seq_left (d.wl_left _)

theorem map_right {h : Mor (F Z) (F Z')} (c : A.Commute f g) (d : A.Commute f h) :
    A.Commute f (A.map g h) :=
  (c.symm.map_left d.symm).symm

theorem zero_left : A.Commute (0 : Mor (F X) (F X')) g := by
  simp [Commute]

theorem zero_right : A.Commute f (0 : Mor (F Y) (F Y')) :=
  zero_left.symm

theorem add_left (c : A.Commute f g) (c' : A.Commute f' g) : A.Commute (f + f') g := by
  unfold Commute
  rw [A.wr_add, A.wr_add, Mor.add_seq, Mor.seq_add, c.eq, c'.eq]

theorem add_right (c : A.Commute f g) (c' : A.Commute f g') : A.Commute f (g + g') :=
  (c.symm.add_left c'.symm).symm

theorem neg_left (c : A.Commute f g) : A.Commute (-f) g := by
  unfold Commute
  rw [A.wr_neg, A.wr_neg, Mor.neg_seq, Mor.seq_neg, c.eq]

theorem neg_right (c : A.Commute f g) : A.Commute f (-g) :=
  c.symm.neg_left.symm

end Commute
end OAI.NumberTheory.Langlands.Active
