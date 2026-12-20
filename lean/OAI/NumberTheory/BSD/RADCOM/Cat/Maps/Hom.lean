module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Hom
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Reflection
public import Mathlib.Algebra.Ring.Equiv

/-!
# Transport on bundled homs and endomorphism rings
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet

open Ob Arr

attribute [wt] Ob.Hom.src_arr Ob.Hom.tgt_arr

variable {C D : Sheet}

namespace Map
variable (F : C.Map D) {X Y Z : C.Ob}

def hom (d : F.Dom X) (e : F.Dom Y) : X.Hom Y →+ (F.ob X).Hom (F.ob Y) where
  toFun f := ⟨F.arr f.arr, F.arr_on f.on⟩
  map_zero' := Hom.ext (F.arr_zero d e)
  map_add' f g := Hom.ext (F.arr_add (f.par g) (by wt) (by wt))

@[simp] theorem arr_hom (d : F.Dom X) (e : F.Dom Y) (f : X.Hom Y) :
    (F.hom d e f).arr = F.arr f.arr := rfl

theorem hom_comp (d : F.Dom X) (e : F.Dom Y) (k : F.Dom Z) (g : Y.Hom Z) (f : X.Hom Y) :
    F.hom d k (g.comp f) = (F.hom e k g).comp (F.hom d e f) :=
  Hom.ext (F.arr_comp (by wt) (by wt) (by wt) (by wt))

theorem hom_injective [F.Faithful] (d : F.Dom X) (e : F.Dom Y) :
    Function.Injective (F.hom d e) := by
  intro f g h
  apply Hom.ext
  rwₒ [← F.arr_inj, ← F.arr_hom d e, ← F.arr_hom d e, h]

theorem hom_surjective [F.Full] (d : F.Dom X) (e : F.Dom Y) :
    Function.Surjective (F.hom d e) := by
  intro g
  obtain ⟨f, t, h⟩ := F.arr_surj d e g.on
  exact ⟨⟨f, t⟩, Hom.ext h⟩

def mapEnd (d : F.Dom X) : X.End →+* (F.ob X).End where
  __ := F.hom d d
  map_one' := Hom.ext (F.arr_id d)
  map_mul' := F.hom_comp d d d

@[simp] theorem arr_mapEnd (d : F.Dom X) (f : X.End) :
    (F.mapEnd d f).arr = F.arr f.arr := rfl

theorem mapEnd_injective [F.Faithful] (d : F.Dom X) :
    Function.Injective (F.mapEnd d) := F.hom_injective d d
theorem mapEnd_surjective [F.Full] (d : F.Dom X) :
    Function.Surjective (F.mapEnd d) := F.hom_surjective d d

def endEquiv [F.Faithful] [F.Full] (d : F.Dom X) : X.End ≃+* (F.ob X).End :=
  RingEquiv.ofBijective (F.mapEnd d) ⟨F.mapEnd_injective d, F.mapEnd_surjective d⟩

@[simp] theorem endEquiv_apply [F.Faithful] [F.Full] (d : F.Dom X) (f : X.End) :
    F.endEquiv d f = F.mapEnd d f := rfl

namespace Link
variable {F} (l m n : F.Link)

def hom : l.src.Hom m.src →+ l.tgt.Hom m.tgt where
  toFun f := ⟨l.arr m f.arr, l.arr_on m _⟩
  map_zero' := Hom.ext (l.arr_zero m)
  map_add' f g := Hom.ext (l.arr_add m f.on g.on)

@[simp] theorem arr_hom (f : l.src.Hom m.src) :
    (l.hom m f).arr = l.arr m f.arr := rfl

theorem hom_comp (g : m.src.Hom n.src) (f : l.src.Hom m.src) :
    l.hom n (g.comp f) = (m.hom n g).comp (l.hom m f) :=
  Hom.ext (l.arr_comp m n f.on g.on)

theorem hom_injective [F.Faithful] : Function.Injective (l.hom m) := by
  intro f g h
  apply Hom.ext
  rw [← l.arr_inj m f.on g.on, ← arr_hom, ← arr_hom, h]

theorem hom_surjective [F.Full] : Function.Surjective (l.hom m) := by
  intro g
  obtain ⟨f, t, h⟩ := l.arr_surj m g.on
  exact ⟨⟨f, t⟩, Hom.ext h⟩

def mapEnd : l.src.End →+* l.tgt.End where
  __ := l.hom l
  map_one' := Hom.ext l.arr_id
  map_mul' := l.hom_comp l l

@[simp] theorem arr_mapEnd (f : l.src.End) :
    (l.mapEnd f).arr = l.arr l f.arr := rfl

theorem mapEnd_injective [F.Faithful] : Function.Injective l.mapEnd := l.hom_injective l
theorem mapEnd_surjective [F.Full] : Function.Surjective l.mapEnd := l.hom_surjective l

def endEquiv [F.Faithful] [F.Full] : l.src.End ≃+* l.tgt.End :=
  RingEquiv.ofBijective l.mapEnd ⟨l.mapEnd_injective, l.mapEnd_surjective⟩

@[simp] theorem endEquiv_apply [F.Faithful] [F.Full] (f : l.src.End) :
    l.endEquiv f = l.mapEnd f := rfl

end Link
end Map

namespace Arr.Iso
variable {X Y : C.Ob} {i : C.Arr}

def conjEnd (h : i.Iso) (t : i :ₒ X ⟶ Y) : X.End ≃+* Y.End :=
  (⟨X, Y, trivial, i, t, h⟩ : C.idMap.Link).endEquiv

@[simp] theorem arr_conjEnd (h : i.Iso) (t : i :ₒ X ⟶ Y) (f : X.End) :
    (h.conjEnd t f).arr = i ⊚ f.arr ⊚ i.inv := rfl

@[simp] theorem arr_conjEnd_symm (h : i.Iso) (t : i :ₒ X ⟶ Y) (g : Y.End) :
    ((h.conjEnd t).symm g).arr = i.inv ⊚ g.arr ⊚ i := by
  obtain ⟨f, rfl⟩ := (h.conjEnd t).surjective g
  rwₒ [RingEquiv.symm_apply_apply, arr_conjEnd, comp_assoc, comp_assoc,
    h.inv_comp, comp_id, ← comp_assoc, h.inv_comp, id_comp]

end Arr.Iso

end OAI.NumberTheory.BSD.RADCOM.Sheet
