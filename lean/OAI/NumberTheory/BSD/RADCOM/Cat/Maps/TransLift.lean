module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Transfer

/-!
# Lifting transformations through an embedding

For lifting F→G given a transformation JF→JG we must know that F
on its domain lands within J's domain.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map.Trans

open Arr Ob

variable {C D E : Sheet} {F G : C.Map D} {J : D.Map E}

section
variable [J.Full] [J.Faithful]

def lift (η : (J.comp F).Trans (J.comp G)) (w : ∀ X, F.Dom X → J.Dom (F.ob X)) :
    F.Trans G where
  dom d := (η.dom ⟨d, w _ d⟩).1
  app X := J.liftArr (F.ob X) (G.ob X) (η.app X)
  on _ := by wt
  natural' f d e := by
    have := w _ d
    have := w _ e
    have := η.dom ⟨d, w _ d⟩
    have := η.dom ⟨e, w _ e⟩
    rwₒ [← J.arr_inj, arr_comp, arr_comp, arr_liftArr, arr_liftArr]
    exact η.natural (by wt) (by wt)

variable (η : (J.comp F).Trans (J.comp G)) (w : ∀ X, F.Dom X → J.Dom (F.ob X))

theorem arr_lift {X} (d : F.Dom X) : J.arr ((η.lift w).app X) = η.app X :=
  J.arr_liftArr (w _ d) (η.dom ⟨d, w _ d⟩).2 (η.on X)

variable {η}

theorem IsIso.lift (h : η.IsIso) : (η.lift w).IsIso := by
  intro X d
  have := w _ d
  have := η.dom ⟨d, w _ d⟩
  rwₒ [← J.iso_arr_iff_full, arr_lift]
  exact h X (by wt)

section
variable [F.PP] [G.PP] [J.PP] [J.Reflects]

theorem Respects.lift (h : η.Respects) : (η.lift w).Respects := by
  intro X d U u
  have := w _ d
  have e := η.dom ⟨d, w _ d⟩
  rwₒ [← J.cut_inj e.2, cut_map, arr_lift]
  exact h X (by wt) U u

theorem Pres.lift (h : η.Pres) : (η.lift w).Pres := by
  intro X d U u
  have := w _ d
  have e := η.dom ⟨d, w _ d⟩
  rwₒ [← J.cut_le_cut e.2, cut_map, arr_lift]
  exact h X (by wt) U u

end

theorem Monoidal.lift [C.Tensor] [D.Tensor] [E.Tensor] [F.Sym] [G.Sym] [J.Sym]
    (h : η.Monoidal) : (η.lift w).Monoidal where
  unit := by
    have := (J.comp F).dom_one
    have := (J.comp G).dom_one
    rwₒ [← J.arr_inj, arr_comp, arr_lift]
    apply J.iso_unit.mono.cancel (by wt) (by wt)
    rw [← comp_assoc, ← comp_unit, h.unit, comp_unit]
  split X Y d e := by
    have d' : (J.comp F).Dom X := ⟨d, w _ d⟩
    have e' : (J.comp F).Dom Y := ⟨e, w _ e⟩
    have := (J.comp F).dom_mul d' e'
    have := η.dom this
    have a := η.dom d'
    have b := η.dom e'
    rwₒ [← J.arr_inj, arr_comp, arr_lift, arr_comp]
    apply (J.iso_split a.2 b.2).mono.cancel (by wt) (by wt)
    rwₒ [← comp_assoc, ← comp_split, h.split,
      ← comp_assoc (J.split _ _),
      ← J.split_nat_on ((η.lift w).on X) ((η.lift w).on Y),
      arr_lift, arr_lift, comp_assoc, comp_split]

end

end OAI.NumberTheory.BSD.RADCOM.Sheet.Map.Trans
