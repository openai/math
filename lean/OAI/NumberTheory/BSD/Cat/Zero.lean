module
public import OAI.NumberTheory.BSD.Cat.FunDefs

/-!
# Zero objects of Stages

We use `Subsingleton X` for `X : C.Obj` being a zero object (not
`X = 0`).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Stage

open HeckeWeil.AR Function
variable {C D : Stage}

namespace Obj
variable {X Y : C.Obj}

theorem id_eq_zero : X.id = 0 ↔ Subsingleton X := by
  constructor
  · intro h
    have hh (x : X) : x = 0 := DFunLike.congr_fun h x
    exact ⟨fun x y => (hh x).trans (hh y).symm⟩
  · intro h
    exact Hom.ext (fun _ => Subsingleton.elim ..)

theorem subsingleton_iff_top_eq_bot : Subsingleton X ↔ (⊤ : X.Cut) = ⊥ := by
  constructor
  · intro h
    exact bot_unique fun _ _ => Cut.mem_bot.mpr (Subsingleton.elim ..)
  · intro h
    exact id_eq_zero.mp (Hom.ext fun _ => Cut.mem_bot.mp (h.le Cut.mem_top))

theorem vol_eq_zero_of_subsingleton (h : Subsingleton X) : X.vol = 0 := by
  rw [← len_top, subsingleton_iff_top_eq_bot.mp h, Cut.len_bot]

theorem vol_eq_zero [C.Strict] : X.vol = 0 ↔ Subsingleton X := by
  refine ⟨fun h => subsingleton_iff_top_eq_bot.mpr (Eq.symm (eq_of_len_eq bot_le ?_)),
    vol_eq_zero_of_subsingleton⟩
  rw [Cut.len_bot, len_top, h]

instance (priority := low) [h : Subsingleton X] : Subsingleton X.Cut :=
  ⟨fun _ _ =>
    let e := subsingleton_iff_top_eq_bot.mp h
    le_antisymm (le_top.trans (e.le.trans bot_le)) (le_top.trans (e.le.trans bot_le))⟩

instance (priority := low) [Subsingleton Y] : Subsingleton (X ⟶ₒ Y) :=
  ⟨fun _ _ => Hom.ext fun _ => Subsingleton.elim ..⟩

instance (priority := low) [Subsingleton X] : Subsingleton (X ⟶ₒ Y) :=
  ⟨fun _ _ => Hom.ext fun x => by rw [Subsingleton.elim x 0, _root_.map_zero, _root_.map_zero]⟩

instance (priority := low) [Subsingleton (X ⟶ₒ Y)] : Subsingleton (X ≅ₒ Y) :=
  ⟨fun e f => by
    have h := DFunLike.congr_fun (Subsingleton.elim e.hom f.hom)
    exact Iso.ext h⟩

def Iso.ofSubsingleton (hx : Subsingleton X) (hy : Subsingleton Y) : X ≅ₒ Y :=
  ⟨0, (fun _ _ _ => Subsingleton.elim ..), fun _ => ⟨0, Subsingleton.elim ..⟩⟩

theorem Iso.subsingleton (e : X ≅ₒ Y) (hx : Subsingleton X) : Subsingleton Y :=
  ⟨fun _ _ => e.symm.injective (Subsingleton.elim ..)⟩

theorem Iso.subsingleton_iff (e : X ≅ₒ Y) : Subsingleton X ↔ Subsingleton Y :=
  ⟨e.subsingleton, e.symm.subsingleton⟩

instance : Zero C.Obj := ⟨C.pi Empty.elim⟩

instance subsingleton_zero : Subsingleton (0 : C.Obj) :=
  ⟨fun _ _ => funext fun i => i.elim⟩

@[simp] theorem vol_zero : (0 : C.Obj).vol = 0 := vol_eq_zero_of_subsingleton inferInstance

end Obj

namespace AddFun
variable (F : AddFun C D)

theorem subsingleton {X : C.Obj} (h : Subsingleton X) : Subsingleton (F.obj X) := by
  have hm : F.map (0 : X ⟶ₒ X) = 0 :=
    (AddMonoidHom.mk' F.map F.map_add).map_zero
  rwa [← Obj.id_eq_zero, ← F.map_id, Obj.id_eq_zero.mpr h]

def zeroLink : F.Link 0 0 := ⟨.ofSubsingleton (F.subsingleton inferInstance) inferInstance⟩

variable {F} {X : C.Obj} {x : D.Obj}

theorem Link.subsingleton (l : F.Link X x) (h : Subsingleton X) : Subsingleton x :=
  l.iso.subsingleton (F.subsingleton h)

instance (priority := low) [Subsingleton (F.obj X ≅ₒ x)] : Subsingleton (F.Link X x) :=
  ⟨fun _ _ => Link.ext (Subsingleton.elim ..)⟩

end AddFun

end OAI.NumberTheory.ShaFiniteness.Stage
