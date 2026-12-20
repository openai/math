module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Lift
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Ext

/-!
# Literal inverse of an object-bijective functor

Under Total, Full, Faithful and ObBijective, `F.inverse` is a strict
two-sided inverse. All relevant classes (PP assuming additionally
Embeds) transfer. In particular if Sym, the coherence data are inverse
too in the sense that the two composites have identity coherences,
regardless of strictness of F.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map

open Ob Arr
variable {C D E : Sheet}

class ObBijective (F : C.Map D) : Prop where
  bijective : Function.Bijective F.ob

variable (F : C.Map D)

theorem arr_injective_of [F.Total] [F.Faithful] (h : Function.Injective F.ob) :
    Function.Injective F.arr := by
  intro f g e
  have s : f.src = g.src := h (by rw [← F.src_arr, ← F.src_arr, e])
  have t : f.tgt = g.tgt := h (by rw [← F.tgt_arr, ← F.tgt_arr, e])
  rwa [← F.arr_inj (by wt) (by wt) (by wt)]

theorem ob_bijective [F.ObBijective] : Function.Bijective F.ob :=
  ObBijective.bijective

instance : C.idMap.ObBijective := ⟨Function.bijective_id⟩

instance (G : D.Map E) [F.ObBijective] [G.ObBijective] : (G.comp F).ObBijective :=
  ⟨G.ob_bijective.comp F.ob_bijective⟩

variable [F.Total] [F.ObBijective]

instance (priority := 100) : F.EssSurj where
  ess_surj Y := by
    obtain ⟨X, e⟩ := F.ob_bijective.surjective Y
    exact ⟨F.link X, (F.tgt_link (by wt)).trans e⟩

def inverseData : D.idMap.LiftData F where
  l Y := F.link (Function.surjInv F.ob_bijective.surjective Y)
  tgt {Y} _ := (F.tgt_link (by wt)).trans
    (Function.rightInverse_surjInv F.ob_bijective.surjective Y)

variable [F.Full] [F.Faithful]

def inverse : D.Map C := F.inverseData.lift

instance : F.inverse.Total := by unfold inverse; infer_instance
instance : F.inverse.Full := by unfold inverse; infer_instance
instance : F.inverse.Faithful := by unfold inverse; infer_instance

private theorem isId_compare : F.inverseData.compare.IsId := by
  intro Y _
  rwₒ [LiftData.compare_app, comp_ob, ← F.inverseData.src_l]
  unfold inverseData
  exact (F.iso_link (by wt)).trans (by dsimp; rwₒ [src_link])

@[simp, wt 1500] theorem ob_inverse (Y) : F.ob (F.inverse.ob Y) = Y :=
  F.isId_compare.ob (X := Y) (by wt)

@[simp, wt 1500] theorem inverse_ob (X) : F.inverse.ob (F.ob X) = X :=
  F.ob_bijective.injective (F.ob_inverse _)

instance : F.inverse.ObBijective where
  bijective :=
    ⟨fun {X Y} h => (F.ob_inverse X).symm.trans ((congrArg F.ob h).trans (F.ob_inverse Y)),
     fun X => ⟨_, F.inverse_ob X⟩⟩

@[simp] theorem arr_inverse (f) : F.arr (F.inverse.arr f) = f :=
  F.isId_compare.arr (f := f) (by wt) (by wt)

theorem arr_bijective : Function.Bijective F.arr :=
  ⟨F.arr_injective_of F.ob_bijective.injective, fun _ => ⟨_, F.arr_inverse _⟩⟩

@[simp] theorem inverse_arr (f) : F.inverse.arr (F.arr f) = f :=
  F.arr_bijective.injective (F.arr_inverse _)

theorem comp_inverse : F.comp F.inverse = D.idMap := ext_total F.arr_inverse
theorem inverse_comp : F.inverse.comp F = C.idMap := ext_total F.inverse_arr

instance [F.StrictAdd] : F.inverse.StrictAdd where
  zero := F.ob_bijective.injective (by rw [ob_inverse, ob_zero])
  fst _ _ _ _ := F.arr_bijective.injective (by rwₒ [arr_inverse, arr_fst, ob_inverse, ob_inverse])
  snd _ _ _ _ := F.arr_bijective.injective (by rwₒ [arr_inverse, arr_snd, ob_inverse, ob_inverse])

section
variable [F.PP] [F.Embeds]

instance : F.inverse.PP := by unfold inverse; infer_instance
instance : F.inverse.IsEquiv := inferInstanceAs F.inverseData.lift.IsEquiv

@[simp] theorem cut_inverse (V) : F.cut (F.inverse.cut V) = V := by
  induction V using Cut.induction_sup with
  | single Y V v => exact F.isId_compare.cut F.inverseData.respects_compare (by wt) v
  | sup _ _ h k => rw [cut_sup, cut_sup, h, k]

@[simp] theorem inverse_cut (U) : F.inverse.cut (F.cut U) = U := by
  induction U using Cut.induction_sup with
  | single X U u =>
    rwₒ [← F.cut_inj (F.dom_all X), cut_inverse]
  | sup _ _ h k => rw [cut_sup, cut_sup, h, k]

theorem cut_bijective : Function.Bijective F.cut :=
  ⟨Function.LeftInverse.injective F.inverse_cut, fun _ => ⟨_, F.cut_inverse _⟩⟩

instance [C.Reg] [D.Reg] [F.StrictSub] : F.inverse.StrictSub where
  incl _ _ _ _ _ :=
    F.arr_bijective.injective (by rwₒ [arr_inverse, arr_incl, ob_inverse, cut_inverse])

instance [C.Coker] [D.Coker] [F.StrictQuot] : F.inverse.StrictQuot where
  proj _ _ _ _ _ :=
    F.arr_bijective.injective (by rwₒ [arr_inverse, arr_proj, ob_inverse, cut_inverse])

end

variable [C.Tensor] [D.Tensor]

instance [C.Tag] [D.Tag] [F.StrictTag] : F.inverse.StrictTag where
  enter _ _ _ :=
    F.arr_bijective.injective (by rwₒ [arr_inverse, arr_enter, ob_inverse])

variable [F.Sym]

instance : F.inverse.Sym := by unfold inverse; infer_instance

theorem unit_inverse : F.unit ⊚ F.arr F.inverse.unit = 1 :=
  (F.isId_compare.unit F.inverseData.monoidal_compare).trans D.idMap.unit_eq_one

theorem split_inverse (X Y) :
    F.split (F.inverse.ob X) (F.inverse.ob Y) ⊚ F.arr (F.inverse.split X Y) = (X * Y).id :=
  (F.isId_compare.split F.inverseData.monoidal_compare (X := X) (Y := Y)
    (by wt) (by wt)).trans (D.idMap.split_id (by wt) (by wt))

theorem inverse_unit : F.inverse.unit ⊚ F.inverse.arr F.unit = 1 := by
  apply F.arr_bijective.injective
  rwₒ [arr_comp, arr_inverse, ← id_one, arr_id]
  apply F.iso_unit.mono.cancel (by wt) (by wt)
  rwₒ [← comp_assoc, unit_inverse, ← id_one, id_comp, comp_id]

theorem inverse_split (X Y) :
    F.inverse.split (F.ob X) (F.ob Y) ⊚ F.inverse.arr (F.split X Y) = (X * Y).id := by
  apply F.arr_bijective.injective
  rwₒ [arr_comp, arr_inverse, arr_id]
  have i := F.iso_split (F.dom_all X) (F.dom_all Y)
  apply i.mono.cancel (by wt) (by wt)
  have e := F.split_inverse (F.ob X) (F.ob Y)
  rw [inverse_ob, inverse_ob] at e
  rwₒ [← comp_assoc, e, id_comp, comp_id]

instance [F.StrictMul] : F.inverse.StrictMul where
  unit_one := by
    apply F.arr_bijective.injective
    have e := F.unit_inverse
    rwₒ [unit_eq_one, ← id_one, id_comp, id_one] at e
    rw [e, arr_one]
  split_id X Y _ _ := by
    apply F.arr_bijective.injective
    have e := F.split_inverse X Y
    rwₒ [split_id, id_comp] at e
    rwₒ [e, arr_id, ob_mul, ob_inverse, ob_inverse]

variable [F.PP] [F.Embeds]

instance [C.Rectangle] [D.Rectangle] [F.Rect] : F.inverse.Rect :=
  inferInstanceAs F.inverseData.lift.Rect

instance [C.Ab] [D.Ab] [C.Tag] [D.Tag] [F.Strict] : F.inverse.Strict where

end OAI.NumberTheory.BSD.RADCOM.Sheet.Map
