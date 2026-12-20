module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Builder.WhiskerLift

/-!
# Associativity and units of whiskering lifts

We show the three whiskering associativity laws directly, using
conjugation, hexagon and naturality.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Builder

open Sheet Ob Arr

namespace Whiskering.Lift
variable {C : Sheet} {t : Whiskering C} {w : Wires C} (l : t.Lift w)
variable {X Y Z : C.Ob} {U V W : C.Cut} {f g : C.Arr}

/-! ### LL -/

theorem LLcut (X Y) (hu : U ≤ Z.full) :
    (l.L (t.prod X Y)).cut U = (l.L X).cut ((l.L Y).cut U) := by
  rw [l.cutL _ hu, l.cutL _ (l.leL Y hu), l.cutL _ hu, l.cyl_prod X Y hu]

theorem LL (X Y f) :
    (l.L (t.prod X Y)).arr f = (l.L X).arr ((l.L Y).arr f) := by
  refine w.arr_eq (l.L (t.prod X Y)) ((l.L X).comp (l.L Y)) ?_ (fun _ _ => l.LLcut X Y) f
  intro a wa
  rw [Map.comp_arr, l.arrL _ wa, l.arrL _ wa, l.arrL X (l.left_wire Y wa), l.left_prod X Y wa]

/-! ### RL -/

theorem RLcut_slide_one (X Z) (hv : V ≤ Y.full) :
    ((l.R Y).arr (t.braid Z X)).map ((l.L (t.prod Z X)).cut V) ≤
      (l.L (t.prod X Z)).cut V := by
  have h := l.slides_wire (l.braid_wire Z X) hv
  rw [l.src_braid, l.tgt_braid] at h
  exact h

theorem RLcut_slide (X Z) (hv : V ≤ Y.full) :
    ((l.R Y).arr (t.braid Z X)).map ((l.L (t.prod Z X)).cut V) =
      (l.L (t.prod X Z)).cut V := by
  refine le_antisymm (l.RLcut_slide_one X Z hv) (le_trans ?_
    (map_mono _ (l.RLcut_slide_one Z X hv)))
  rw [← map_comp, ← Map.arr_compT, l.braid_braid, Map.arr_idT, map_id, l.obR,
    inf_eq_left.mpr (l.leL _ hv)]
  simp [l.src_braid, l.tgt_braid]

theorem RLcut (X Z) (hv : V ≤ Y.full) :
    (l.R Z).cut ((l.L X).cut V) = (l.L X).cut ((l.R Z).cut V) := by
  have le : (l.L Z).cut V ≤ (t.braid Z Y).src.full := by
    rw [l.src_braid]; exact l.leL _ hv
  rw [← l.swapL Z (l.leL X hv), l.hex', map_comp, ← l.LLcut Z X hv,
    l.RLcut_slide X Z hv, l.LLcut X Z hv,
    ← (l.L X).cut_mapT le, l.swapL Z hv]

/-- Commuting past both sides of the two hexagons. -/
theorem RL_square (X Z f) :
    t.braid Z (t.prod X f.tgt) ⊚ (l.L Z).arr ((l.L X).arr f) =
    (l.L X).arr ((l.R Z).arr f) ⊚ t.braid Z (t.prod X f.src) := by
  have e := l.inter_wire (l.braid_wire Z X) f
  unfold Inter at e
  rw [l.src_braid, l.tgt_braid] at e
  rw [l.hex', l.hex', ← l.LL, comp_assoc, ← e, l.LL, ← comp_assoc,
    ← Map.arr_compT, l.braidL, Map.arr_compT, comp_assoc]
  all_goals simp [l.src_braid, l.tgt_braid]

theorem RL (X Z f) :
    (l.R Z).arr ((l.L X).arr f) = (l.L X).arr ((l.R Z).arr f) := by
  rw [l.arrR, Map.src_arr, Map.tgt_arr, l.obL, l.obL, ← comp_assoc, l.RL_square,
    comp_assoc, l.braid_braid, comp_id]
  simp [l.prod_assoc]

/-! ### RR -/

theorem RRcut (Y Z) (hu : U ≤ X.full) :
    (l.R Z).cut ((l.R Y).cut U) = (l.R (t.prod Y Z)).cut U := by
  have le (T) : (l.L T).cut U ≤ (t.braid T X).src.full := by
    rw [l.src_braid]; exact l.leL _ hu
  rw [← l.swapL Y hu, (l.R Z).cut_mapT (le Y), l.RLcut Y Z hu,
    ← l.swapL Z hu, (l.L Y).cut_mapT (le Z), ← l.LLcut Y Z hu, ← map_comp,
    ← l.hex, l.swapL _ hu]

theorem RR (Y Z f) :
    (l.R Z).arr ((l.R Y).arr f) = (l.R (t.prod Y Z)).arr f := by
  rw [l.arrR Y, Map.arr_compT, Map.arr_compT, l.RL,
    l.arrR Z f, Map.arr_compT, Map.arr_compT, ← l.LL, l.arrR (t.prod Y Z),
    l.hex Y Z f.tgt, l.hex' Y Z f.src]
  · simp only [comp_assoc]
  all_goals simp [l.src_braid, l.tgt_braid]

/-! ### Units -/

theorem unitLcut (hu : U ≤ X.full) : (l.L t.unit).cut U = U := by
  rw [l.cutL _ hu, l.cyl_unit hu]

theorem unitL (f) : (l.L t.unit).arr f = f := by
  refine w.arr_eq (l.L t.unit) C.idMap ?_ (fun _ _ => l.unitLcut) f
  intro a wa
  rw [l.arrL _ wa, l.left_unit wa]; rfl

-- Use hexagon with two units. The conjugating braid cancels.
include l in
theorem unit_braid (X : C.Ob) : t.braid X t.unit = X.id := by
  have r : (l.R t.unit).arr (t.braid X t.unit) = t.braid X t.unit := by
    rw [l.arrR, l.src_braid, l.tgt_braid, l.prod_unit, l.unit_prod, l.unitL,
      ← comp_assoc, l.braid_braid, id_comp]
    rw [l.tgt_braid, l.unit_prod, l.prod_unit]
  have s : (t.braid X t.unit).src = X := by rw [l.src_braid, l.prod_unit]
  refine l.braid_cancel (X := X) (Y := t.unit) ?_ ?_ ?_
  · rw [l.tgt_braid, l.unit_prod, l.prod_unit]
  · rw [tgt_id, l.prod_unit]
  · rw [comp_id s]
    have e := l.hex' t.unit t.unit X
    rw [l.unit_prod, l.unitL, r] at e
    exact e.symm

theorem unitRcut (hu : U ≤ X.full) : (l.R t.unit).cut U = U := by
  have e := l.swapR t.unit hu
  have le := l.leR t.unit hu
  rw [l.prod_unit] at le
  rwa [l.unit_braid, map_id, inf_eq_left.mpr le, l.unitLcut hu] at e

theorem unitR (f) : (l.R t.unit).arr f = f := by
  have e := l.braidR t.unit f
  rwa [l.unit_braid, l.unit_braid,
    id_comp (by simp [l.prod_unit]), l.unitL, comp_id rfl] at e

end Whiskering.Lift

end OAI.NumberTheory.BSD.RADCOM.Builder
