module

public import OAI.NumberTheory.Langlands.Active.TensorActive
import OAI.NumberTheory.Langlands.TensorIsomorphisms
import OAI.CategoryTheory.Langlands.TensorUnitCoherence
import OAI.NumberTheory.Langlands.AcBasic
import OAI.NumberTheory.Langlands.AcReassociation

/-! Basic whiskering calculus. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Active

open CategoryTheory.Langlands

open scoped Ac

variable {N C : Ac} [Tensor N] {F : AF N C} (A : Active F)
  {X X' X'' Y Y' Y'' : N}

theorem ext {A B : Active F} (h : ∀ {X X'} (f : Mor (F X) (F X')) Y, A.wr f Y = B.wr f Y) :
    A = B := by
  have : @A.wr = @B.wr := funext fun _ => funext fun _ => funext fun f => funext (h f)
  cases A; cases B; cases this; rfl

@[simp] theorem wr_aid (X Y : N) : A.wr (aid (F X)) Y = aid _ := by
  rw [← F.map_aid, A.wr_passive, tMap_aid, F.map_aid]

@[simp] theorem wr_zero (X X' Y : N) : A.wr (0 : Mor (F X) (F X')) Y = 0 :=
  add_left_cancel ((A.wr_add (0 : Mor (F X) (F X')) 0 Y).symm.trans (by simp))

def wrHom (X X' Y : N) : Mor (F X) (F X') →+ Mor (F (X ⊗ₒ Y)) (F (X' ⊗ₒ Y)) where
  toFun f := A.wr f Y
  map_zero' := A.wr_zero _ _ _
  map_add' f f' := A.wr_add f f' _

@[simp] theorem wr_neg (f : Mor (F X) (F X')) (Y : N) : A.wr (-f) Y = -A.wr f Y :=
  (A.wrHom X X' Y).map_neg f

def wrIso (e : IsoA (F X) (F X')) (Y : N) :
    IsoA (F (X ⊗ₒ Y)) (F (X' ⊗ₒ Y)) where
  hom := A.wr e.hom Y
  inv := A.wr e.inv Y
  hom_inv := by rw [← A.wr_seq, e.hom_inv, A.wr_aid]
  inv_hom := by rw [← A.wr_seq, e.inv_hom, A.wr_aid]

@[simp] theorem wrIso_hom (e : IsoA (F X) (F X')) (Y : N) :
    (A.wrIso e Y).hom = A.wr e.hom Y := rfl
@[simp] theorem wrIso_inv (e : IsoA (F X) (F X')) (Y : N) :
    (A.wrIso e Y).inv = A.wr e.inv Y := rfl

theorem wl_add (X : N) (g h : Mor (F Y) (F Y')) : A.wl X (g + h) = A.wl X g + A.wl X h := by
  unfold wl; rw [A.wr_add, Mor.add_seq, Mor.seq_add]

@[simp] theorem wl_zero (X Y Y' : N) : A.wl X (0 : Mor (F Y) (F Y')) = 0 := by
  unfold wl; rw [A.wr_zero, Mor.zero_seq, Mor.seq_zero]

@[simp] theorem wl_neg (X : N) (g : Mor (F Y) (F Y')) : A.wl X (-g) = -A.wl X g := by
  unfold wl; rw [A.wr_neg, Mor.neg_seq, Mor.seq_neg]

def wlHom (X Y Y' : N) : Mor (F Y) (F Y') →+ Mor (F (X ⊗ₒ Y)) (F (X ⊗ₒ Y')) where
  toFun g := A.wl X g
  map_zero' := A.wl_zero _ _ _
  map_add' := A.wl_add X

theorem wl_passive (X : N) (g : Mor Y Y') : A.wl X (F.map g) = F.map (X ◁ₐ g) := by
  unfold wl
  rw [A.wr_passive, ← F.map_seq, ← F.map_seq, ← raₐ% tBraid_nat, IsoA.hom_inv, Mor.seq_aid]

@[simp] theorem wl_aid (X Y : N) : A.wl X (aid (F Y)) = aid _ := by
  rw [← F.map_aid, A.wl_passive, tMap_aid, F.map_aid]

theorem wl_braid (X : N) (g : Mor (F Y) (F Y')) :
    A.wl X g ≫ₐ F.map (tBraid X Y').hom = F.map (tBraid X Y).hom ≫ₐ A.wr g X := by
  unfold wl
  rw [Mor.seq_assoc, Mor.seq_assoc, ← F.map_seq, IsoA.inv_hom, F.map_aid, Mor.seq_aid]

theorem wr_braid (f : Mor (F X) (F X')) (Y : N) :
    A.wr f Y ≫ₐ F.map (tBraid X' Y).hom = F.map (tBraid X Y).hom ≫ₐ A.wl Y f := by
  unfold wl
  rw [← raₐ% F.map_seq, tSymmetry, F.map_aid, Mor.aid_seq, tBraid_inv]

theorem wl_seq (X : N) (g : Mor (F Y) (F Y')) (h : Mor (F Y') (F Y'')) :
    A.wl X (g ≫ₐ h) = A.wl X g ≫ₐ A.wl X h := by
  apply (F.map_isIso (tBraid X Y'').hom_isIso).cancel_right.mp
  rw [A.wl_braid, A.wr_seq, Mor.seq_assoc, A.wl_braid, raₐ% A.wl_braid]

def wlIso (X : N) (e : IsoA (F Y) (F Y')) :
    IsoA (F (X ⊗ₒ Y)) (F (X ⊗ₒ Y')) where
  hom := A.wl X e.hom
  inv := A.wl X e.inv
  hom_inv := by rw [← A.wl_seq, e.hom_inv, A.wl_aid]
  inv_hom := by rw [← A.wl_seq, e.inv_hom, A.wl_aid]

@[simp] theorem wlIso_hom (X : N) (e : IsoA (F Y) (F Y')) :
    (A.wlIso X e).hom = A.wl X e.hom := rfl
@[simp] theorem wlIso_inv (X : N) (e : IsoA (F Y) (F Y')) :
    (A.wlIso X e).inv = A.wl X e.inv := rfl

theorem wl_unit (f : Mor (F X) (F X')) :
    A.wl (tUnit N) f ≫ₐ F.map (tLUnit X').hom = F.map (tLUnit X).hom ≫ₐ f := by
  rw [← tBraid_tRUnit, F.map_seq, raₐ% A.wl_braid, A.wr_unit, ← raₐ% F.map_seq, tBraid_tRUnit]

theorem wl_natural (f : Mor X X') (g : Mor (F Y) (F Y')) :
    A.wl X g ≫ₐ F.map (f ▷ₐ Y') = F.map (f ▷ₐ Y) ≫ₐ A.wl X' g := by
  apply (F.map_isIso (tBraid X' Y').hom_isIso).cancel_right.mp
  rw [Mor.seq_assoc, ← F.map_seq, tBraid_nat, F.map_seq, raₐ% A.wl_braid, A.wr_natural,
    Mor.seq_assoc, A.wl_braid, ← raₐ% F.map_seq, ← raₐ% F.map_seq, tBraid_nat]

@[simp] theorem map_aid (f : Mor (F X) (F X')) (Y : N) :
    A.map f (aid (F Y)) = A.wr f Y := by
  unfold map; rw [A.wl_aid, Mor.seq_aid]

@[simp] theorem aid_map (X : N) (g : Mor (F Y) (F Y')) :
    A.map (aid (F X)) g = A.wl X g := by
  unfold map; rw [A.wr_aid, Mor.aid_seq]

theorem map_passive (f : Mor X X') (g : Mor Y Y') :
    A.map (F.map f) (F.map g) = F.map (f ⊗ₐ g) := by
  unfold map; rw [A.wr_passive, A.wl_passive, ← F.map_seq, wr_seq_wl]

def mapIso (e : IsoA (F X) (F X')) (d : IsoA (F Y) (F Y')) :
    IsoA (F (X ⊗ₒ Y)) (F (X' ⊗ₒ Y')) :=
  (A.wrIso e Y).trans (A.wlIso X' d)

@[simp] theorem mapIso_hom (e : IsoA (F X) (F X')) (d : IsoA (F Y) (F Y')) :
    (A.mapIso e d).hom = A.map e.hom d.hom := rfl

theorem Commute.passive_left (f : Mor X X') (g : Mor (F Y) (F Y')) :
    A.Commute (F.map f) g := by
  unfold Commute; rw [A.wr_passive, A.wr_passive, A.wl_natural]

theorem Commute.passive_right (f : Mor (F X) (F X')) (g : Mor Y Y') :
    A.Commute f (F.map g) := by
  unfold Commute; rw [A.wl_passive, A.wl_passive, A.wr_natural]

theorem Commute.aid_left (X : N) (g : Mor (F Y) (F Y')) :
    A.Commute (aid (F X)) g := by
  rw [← F.map_aid]; exact .passive_left ..

theorem Commute.aid_right (f : Mor (F X) (F X')) (Y : N) :
    A.Commute f (aid (F Y)) := by
  rw [← F.map_aid]; exact .passive_right ..

theorem map_seq (f : Mor (F X) (F X')) (f' : Mor (F X') (F X''))
    (g : Mor (F Y) (F Y')) (g' : Mor (F Y') (F Y'')) (h : A.Commute f' g) :
    A.map (f ≫ₐ f') (g ≫ₐ g') = A.map f g ≫ₐ A.map f' g' := by
  unfold Commute at h; unfold map
  rw [A.wr_seq, A.wl_seq, Mor.seq_assoc, raₐ% h, Mor.seq_assoc]

namespace Commute

variable {A} {f : Mor (F X) (F X')} {g : Mor (F Y) (F Y')}

theorem eq (h : A.Commute f g) :
    A.wr f Y ≫ₐ A.wl X' g = A.wl X g ≫ₐ A.wr f Y' := h

theorem map_eq (h : A.Commute f g) :
    A.map f g = A.wl X g ≫ₐ A.wr f Y' := h

theorem symm (h : A.Commute f g) : A.Commute g f := by
  apply (F.map_isIso (tBraid Y' X').hom_isIso).cancel_right.mp
  rw [Mor.seq_assoc, A.wl_braid, raₐ% A.wr_braid, Mor.seq_assoc, A.wr_braid, raₐ% A.wl_braid, h.eq]

theorem braid (h : A.Commute f g) :
    A.map f g ≫ₐ F.map (tBraid X' Y').hom = F.map (tBraid X Y).hom ≫ₐ A.map g f := by
  unfold map; rw [h.eq, Mor.seq_assoc, A.wr_braid, raₐ% A.wl_braid]

theorem seq_left {f' : Mor (F X') (F X'')} (h : A.Commute f g) (h' : A.Commute f' g) :
    A.Commute (f ≫ₐ f') g := by
  unfold Commute
  rw [A.wr_seq, A.wr_seq, Mor.seq_assoc, h'.eq, raₐ% h.eq]

theorem seq_right {g' : Mor (F Y') (F Y'')} (h : A.Commute f g) (h' : A.Commute f g') :
    A.Commute f (g ≫ₐ g') :=
  (h.symm.seq_left h'.symm).symm

theorem inv_left {e : IsoA (F X) (F X')} (h : A.Commute e.hom g) :
    A.Commute e.inv g :=
  (IsoA.inv_natural (e := A.wrIso e Y) (e' := A.wrIso e Y') h.eq.symm).symm

theorem inv_right {d : IsoA (F Y) (F Y')} (h : A.Commute f d.hom) :
    A.Commute f d.inv :=
  h.symm.inv_left.symm

theorem mapIso_inv {e : IsoA (F X) (F X')} {d : IsoA (F Y) (F Y')}
    (h : A.Commute e.hom d.hom) :
    (A.mapIso e d).inv = A.map e.inv d.inv :=
  h.inv_left.inv_right.map_eq.symm

end Commute

end OAI.NumberTheory.Langlands.Active
