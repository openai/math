module

public import OAI.NumberTheory.BSD.C10.Outer.GrowLim
public import OAI.NumberTheory.BSD.C10.Stage.Slot

/-!
# Growing formulas along external slots

This is defined, like the limiting version, using a factorization.
Here we also obtain laws in the finite objects of evaluations, hence
on the formulas themselves.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Transport
open scoped OAI.NumberTheory.ShaFiniteness.Stage.Transport.External

namespace OAI.NumberTheory.BSD.C10.Formula

variable {e : Engine} {c d : Cfg} {E F G : e.P.External}

/-- Grow by a spectator slot. -/
def grow (p : E.Slot F) (t : Formula e c E) : Formula e c F :=
  (t.cyl p.aux).map p.fac.hom

theorem tr_grow (p : E.Slot F) (t : Formula e c E) (g : c.Hom d) :
    (t.grow p).tr g = (t.tr g).grow p := rfl

open Slot

@[simp] theorem fin_eval_grow [Slot.Core e.C] (p : E.Slot F)
    (t : Formula e c E) (g : c.Hom d) (i : Ind) :
    ((t.grow p).eval g).fin i =
      ((Slot.id ((e.sec d).fin i)).tens (p.fin i)).cut ((t.eval g).fin i) := by
  dsimp only [grow, eval_map, eval_cyl, extproj]
  rw [map_incR, ← External.Slot.of_fin, p.of_fac]

@[simp] theorem lim_eval_grow [Slot.Core e.L] (p : E.Slot F)
    (t : Formula e c E) (g : c.Hom d) :
    ((t.grow p).eval g).lim =
      ((Slot.id (e.sec d).lim).tens p.lim).cut (t.eval g).lim := by
  dsimp only [grow, eval_map, eval_cyl, extproj]
  rw [map_incR, ← External.Slot.of_lim, p.of_fac]

variable [Slot.Core e.C]

theorem grow_comp (q : F.Slot G) (p : E.Slot F) (t : Formula e c E) :
    t.grow (q.comp p) = (t.grow p).grow q := by
  refine ext fun g => External.Cut.ext fun i => ?_
  rw [fin_eval_grow, fin_eval_grow, fin_eval_grow, External.Slot.comp_fin,
    ← comp_cut, ← tens_comp, id_comp]

@[simp] theorem grow_id (t : Formula e c E) : t.grow (.id E) = t := by
  refine ext fun g => External.Cut.ext fun i => ?_
  rw [fin_eval_grow, External.Slot.id_fin, tens_id_id, id_cut]

@[simp] theorem grow_bot (p : E.Slot F) : (⊥ : Formula e c E).grow p = ⊥ := by
  refine ext fun g => External.Cut.ext fun i => ?_
  simp

@[simp] theorem grow_top (p : E.Slot F) : (⊤ : Formula e c E).grow p = ⊤ := by
  refine ext fun g => External.Cut.ext fun i => ?_
  simp

@[simp] theorem grow_inf (p : E.Slot F) (t u : Formula e c E) :
    (t ⊓ u).grow p = t.grow p ⊓ u.grow p := by
  refine ext fun g => External.Cut.ext fun i => ?_
  simp

@[simp] theorem grow_sup (p : E.Slot F) (t u : Formula e c E) :
    (t ⊔ u).grow p = t.grow p ⊔ u.grow p := by
  refine ext fun g => External.Cut.ext fun i => ?_
  simp

theorem eval_grow (p : E.Slot F) (t : Formula e c E) (g : c.Hom d) :
    (t.grow p).eval g =
      ((External.Slot.id (e.sec d)).tens p).cut (t.eval g) := by
  refine External.Cut.ext fun i => ?_
  rw [External.Slot.cut_fin, External.Slot.tens_fin, External.Slot.id_fin, fin_eval_grow]

theorem grow_left (F : e.P.External) (t : Formula e c E) :
    t.grow (.left E F) = t.cyl F := by
  refine ext fun g => External.Cut.ext fun i => ?_
  rw [fin_eval_grow, eval_cyl, External.Slot.left_fin, cut_id_tens_left]
  rfl

theorem grow_iso (k : E ≅ₓ F) (t : Formula e c E) :
    t.grow (.iso k) = t.map k.hom := by
  refine ext fun g => ?_
  rw [eval_grow, eval_map, ← External.Slot.iso_refl, ← External.Slot.iso_tens,
    External.Slot.iso_cut]
  rfl

def growHom (p : E.Slot F) : BoundedLatticeHom (Formula e c E) (Formula e c F) where
  toFun := grow p
  map_sup' := grow_sup p
  map_inf' := grow_inf p
  map_top' := grow_top p
  map_bot' := grow_bot p

@[simp] theorem growHom_apply (p : E.Slot F) (t : Formula e c E) :
    growHom p t = t.grow p := rfl

theorem grow_mono (p : E.Slot F) : Monotone (grow (c := c) p) :=
  OrderHomClass.monotone (growHom p)

end OAI.NumberTheory.BSD.C10.Formula
