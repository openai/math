module

public import OAI.NumberTheory.BSD.C08.Slot.Defs

/-!
# Slot calculus core laws

The core equations describe slots as a category of positions equipped
with tensor product. They include extensionality on binary tensor products and
uniqueness at the unit.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Stage.Slot

/-- Core laws of the slot calculus. -/
class Core (C : Stage) [C.Tensor] : Prop where
  comp_of {X Y Z S T : C.Obj} (f : Y ⊗ₒ T ≅ₒ Z) (e : X ⊗ₒ S ≅ₒ Y) :
    (of f).comp (of e) = of (compFac f e)
  tens_of {X Y X' Y' S T : C.Obj} (e : X ⊗ₒ S ≅ₒ Y) (f : X' ⊗ₒ T ≅ₒ Y') :
    (of e).tens (of f) = of (tensFac e f)
  iso_comp_left {X Y Z : C.Obj} (e : X ⊗ₒ Y ≅ₒ Z) :
    (iso e).comp (left X Y) = of e
  comp_assoc {A X Y Z : C.Obj} (p : Slot X A) (q : Slot Y X) (r : Slot Z Y) :
    (p.comp q).comp r = p.comp (q.comp r)
  id_comp {X Y : C.Obj} (p : Slot X Y) : (id Y).comp p = p
  comp_id {X Y : C.Obj} (p : Slot X Y) : p.comp (id X) = p
  ext_lr {A X Y : C.Obj} {p q : Slot (X ⊗ₒ Y) A} :
    p.comp (left X Y) = q.comp (left X Y) →
    p.comp (right X Y) = q.comp (right X Y) → p = q
  ext_unit {X : C.Obj} (p q : Slot C.unit X) : p = q
  tens_comp_left {A B X Y : C.Obj} (p : Slot X A) (q : Slot Y B) :
    (p.tens q).comp (left X Y) = (left A B).comp p
  tens_comp_right {A B X Y : C.Obj} (p : Slot X A) (q : Slot Y B) :
    (p.tens q).comp (right X Y) = (right A B).comp q
  iso_trans {X Y Z : C.Obj} (e : X ≅ₒ Y) (f : Y ≅ₒ Z) :
    iso (e.trans f) = (iso f).comp (iso e)
  iso_tens {X X' Y Y' : C.Obj} (e : X ≅ₒ X') (f : Y ≅ₒ Y') :
    iso (e.tens f) = (iso e).tens (iso f)
  iso_assoc_comp_ll (X Y Z : C.Obj) :
    (iso (X.assoc Y Z)).comp ((left _ _).comp (left X Y)) = left _ _
  iso_assoc_comp_lr (X Y Z : C.Obj) :
    (iso (X.assoc Y Z)).comp ((left _ _).comp (right X Y)) =
    (right _ _).comp (left Y Z)
  iso_assoc_comp_r (X Y Z : C.Obj) :
    (iso (X.assoc Y Z)).comp (right _ _) = (right _ _).comp (right Y Z)
  iso_braid_comp_left (X Y : C.Obj) :
    (iso (X.braid Y)).comp (left X Y) = right Y X
  iso_braid_comp_right (X Y : C.Obj) :
    (iso (X.braid Y)).comp (right X Y) = left Y X
  iso_unitLeft_comp_right (X : C.Obj) :
    (iso X.unitLeft).comp (right C.unit X) = id X
  iso_unitRight_comp_left (X : C.Obj) :
    (iso X.unitRight).comp (left X C.unit) = id X

export Core (comp_of tens_of iso_comp_left comp_assoc id_comp comp_id ext_lr ext_unit
  tens_comp_left tens_comp_right iso_trans iso_tens iso_assoc_comp_ll
  iso_assoc_comp_lr iso_assoc_comp_r iso_braid_comp_left iso_braid_comp_right
  iso_unitLeft_comp_right iso_unitRight_comp_left)

attribute [simp] comp_assoc id_comp comp_id
  tens_comp_left tens_comp_right iso_trans iso_tens iso_assoc_comp_ll
  iso_assoc_comp_lr iso_assoc_comp_r iso_braid_comp_left iso_braid_comp_right
  iso_unitLeft_comp_right iso_unitRight_comp_left

end OAI.NumberTheory.ShaFiniteness.Stage.Slot
