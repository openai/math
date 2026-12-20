module

public import OAI.NumberTheory.BSD.C10.Outer.GrowLim
public import OAI.NumberTheory.BSD.C10.Outer.CoverIso
public import OAI.NumberTheory.BSD.C10.DSL.FormulaLaws
public import OAI.NumberTheory.BSD.C08.Slot.Nary
import OAI.NumberTheory.BSD.C10.Outer.Cylinder
import OAI.NumberTheory.BSD.Cat.IsoCut
import OAI.NumberTheory.BSD.Cat.Grid.CutBasic
import OAI.NumberTheory.BSD.C08.Slot.Action

/-!
# Painting formulas in disjoint section models

Given a configuration map to a disjoint sum (an indexed sum
of configurations, e.g. one model per site), evaluate a formula
and identify the resulting cut as one in the tensor of the sections,
with spectator.

This is defined on external objects, with functoriality in the
spectator also at the limit level.

We give a general coherence statement for subword inclusions,
here at the finite level. See also `CoverIso`.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Transport
open scoped OAI.NumberTheory.ShaFiniteness.Stage.Transport.External

namespace OAI.NumberTheory.BSD.C10

namespace Engine

variable (e : Engine)

/-- Tensor product of site sections. -/
abbrev canvas (I : Idx) (d : I → Cfg) : e.P.External :=
  External.tensor fun i => e.sec (d i)

def canvasIso (I : Idx) (d : I → Cfg) :
    e.sec (Config.sigma I d) ≅ₓ e.canvas I d :=
  e.coverIso (Config.cover_inc I d)

def canvasIsoR (I : Idx) (d : I → Cfg) (E : e.P.External) :
    e.sec (Config.sigma I d) ⊗ₓ E ≅ₓ e.canvas I d ⊗ₓ E :=
  (e.canvasIso I d).tens (.refl E)

end Engine

namespace Formula
open HeckeWeil.AR

variable {e : Engine} {c : Cfg} {I : Idx} {d : I → Cfg} {E F : e.P.External}
variable (g : c.Hom (Config.sigma I d))

/-- Evaluate on disjoint models, as a cut on a tensor of site sections
(with spectator). -/
def paint (t : Formula e c E) : (e.canvas I d ⊗ₓ E).Cut :=
  (e.canvasIsoR I d E).hom.map (t.eval g)

theorem paint_tr {c' : Cfg} (h : c'.Hom c) (t : Formula e c' E) :
    (t.tr h).paint g = t.paint (h.trans g) := rfl

@[simp] theorem paint_top : (⊤ : Formula e c E).paint g = ⊤ :=
  External.Cut.ext fun i => ((e.canvasIsoR I d E).fin i).hom_map_top

@[simp] theorem paint_bot : (⊥ : Formula e c E).paint g = ⊥ :=
  External.Cut.ext fun i => ((e.canvasIsoR I d E).fin i).hom.map_bot

@[simp] theorem paint_inf (t u : Formula e c E) :
    (t ⊓ u).paint g = t.paint g ⊓ u.paint g :=
  External.Cut.ext fun i => ((e.canvasIsoR I d E).fin i).hom_map_inf
    ((t.eval g).fin i) ((u.eval g).fin i)

@[simp] theorem paint_sup (t u : Formula e c E) :
    (t ⊔ u).paint g = t.paint g ⊔ u.paint g :=
  External.Cut.ext fun i => ((e.canvasIsoR I d E).fin i).hom.map_sup
    ((t.eval g).fin i) ((u.eval g).fin i)

theorem len_lim_paint (t : Formula e c E) :
    len (t.paint g).lim = len (t.eval g).lim :=
  (e.canvasIsoR I d E).lim.hom_len_map (t.eval g).lim

@[simp] theorem paint_const (U : E.Cut) :
    (const e c U).paint g = ⊤ ⊗ₛₓ U := by
  refine External.Cut.ext fun i => ?_
  change (((e.canvasIso I d).fin i).hom ⊗ₕ (E.fin i).id).map (⊤ ⊗ₛ U.fin i) =
    ⊤ ⊗ₛ U.fin i
  rw [Obj.Hom.map_tens, Obj.Hom.id_map, Obj.Iso.hom_map_top]

private theorem sq_fin (e : Engine) (I : Idx) (d : I → Cfg) (E F : e.P.External)
    (i : Ind) (f : E.fin i ⟶ₒ F.fin i) :
    Sq ((e.canvasIsoR I d E).fin i).hom ((e.canvasIsoR I d F).fin i).hom
      (((e.sec (Config.sigma I d)).fin i).id ⊗ₕ f) (((e.canvas I d).fin i).id ⊗ₕ f) :=
  (Sq.hid ((e.canvasIso I d).fin i).hom).tens (Sq.vid f)

private theorem sq_lim (e : Engine) (I : Idx) (d : I → Cfg) (E F : e.P.External)
    (f : E.lim ⟶ₒ F.lim) :
    Sq (e.canvasIsoR I d E).lim.hom (e.canvasIsoR I d F).lim.hom
      ((e.sec (Config.sigma I d)).lim.id ⊗ₕ f) ((e.canvas I d).lim.id ⊗ₕ f) :=
  (Sq.hid (e.canvasIso I d).lim.hom).tens (Sq.vid f)

@[simp] theorem paint_map (f : E ⟶ₓ F) (t : Formula e c E) :
    (t.map f).paint g = ((e.canvas I d).id ⊗ₕₓ f).map (t.paint g) :=
  External.Cut.ext fun i =>
    (sq_fin e I d E F i (f.fin i)).w_map ((t.eval g).fin i)

@[simp] theorem lim_paint_mapLim (f : E.lim ⟶ₒ F.lim) (t : Formula e c E) :
    ((t.mapLim f).paint g).lim =
      ((e.canvas I d).lim.id ⊗ₕ f).map (t.paint g).lim := by
  rw [paint, External.Hom.map_lim, lim_eval_mapLim]
  exact (sq_lim e I d E F f).w_map (t.eval g).lim

@[simp] theorem paint_comap (f : E ⟶ₓ F) (t : Formula e c F) :
    (t.comap f).paint g = ((e.canvas I d).id ⊗ₕₓ f).comap (t.paint g) :=
  External.Cut.ext fun i =>
    (sq_fin e I d E F i (f.fin i)).w_map_comap ((t.eval g).fin i)

@[simp] theorem lim_paint_comapLim (f : E.lim ⟶ₒ F.lim) (t : Formula e c F) :
    ((t.comapLim f).paint g).lim =
      ((e.canvas I d).lim.id ⊗ₕ f).comap (t.paint g).lim := by
  rw [paint, External.Hom.map_lim, lim_eval_comapLim]
  exact (sq_lim e I d E F f).w_map_comap (t.eval g).lim

open Slot

theorem fin_paint [Slot.Core e.C] (t : Formula e c E) (i : Ind) :
    (t.paint g).fin i =
      ((iso ((e.canvasIso I d).fin i)).tens (.id (E.fin i))).cut ((t.eval g).fin i) := by
  rw [← iso_refl, ← iso_tens, iso_cut]
  rfl

theorem lim_paint [Slot.Core e.L] (t : Formula e c E) :
    (t.paint g).lim =
      ((iso (e.canvasIso I d).lim).tens (.id E.lim)).cut (t.eval g).lim := by
  rw [← iso_refl, ← iso_tens, iso_cut]
  rfl

@[simp] theorem lim_paint_growLim [Slot.Core e.L] (p : Slot E.lim F.lim)
    (t : Formula e c E) :
    ((t.growLim p).paint g).lim =
      ((Slot.id (e.canvas I d).lim).tens p).cut (t.paint g).lim := by
  rw [lim_paint, lim_paint, lim_eval_growLim, ← comp_cut, ← comp_cut,
    ← tens_comp, ← tens_comp, id_comp, id_comp, comp_id, comp_id]

variable [FormulaLaws] [e.Coherent] [Slot.Core e.C]

theorem fin_eval_separated {x y : Cfg} (h : c.Hom x) {f : x.Hom y} (hf : f.Separated)
    (t : Formula e c E) (i : Ind) :
    (t.eval (h.trans f)).fin i =
      ((e.secSlotFin hf i).tens (.id (E.fin i))).cut ((t.eval h).fin i) := by
  rw [Engine.secSlotFin, tens_of_id, of_cut]
  have w : whiskerFac ((e.split hf.block).fin i).symm (E.fin i) =
      ((e.splitR hf.block E).fin i).symm := by
    have u : (e.splitR hf.block E).fin i =
        (((e.split hf.block).fin i).tens (.refl _)).trans (Obj.rightComm _ _ _) := rfl
    rw [u, Obj.Iso.symm_trans, Obj.Iso.tens_symm, Obj.Iso.symm_refl, whiskerFac]
  rw [w]
  apply (((e.splitR hf.block E).fin i).hom_map_eq_iff).mp
  exact congrArg (fun a => a.fin i) (t.eval_block h hf.block)

omit [FormulaLaws] in
private theorem canvas_single (k : I) (i : Ind) :
    (iso ((e.canvasIso I d).fin i)).comp
        (e.secSlotFin ((Config.cover_inc I d).separated k) i) =
      single (fun j => (e.sec (d j)).fin i) k :=
  e.coverIso_secSlotFin (Config.cover_inc I d) k i

theorem fin_paint_inc (k : I) (h : c.Hom (d k)) (t : Formula e c E) (i : Ind) :
    (t.paint (h.trans (Config.inc I d k))).fin i =
      ((single (fun j => (e.sec (d j)).fin i) k).tens (.id (E.fin i))).cut
        ((t.eval h).fin i) := by
  rw [fin_paint, fin_eval_separated _ ((Config.cover_inc I d).separated k), ← comp_cut,
    ← tens_comp, id_comp, canvas_single]

variable {J : Idx}

omit [FormulaLaws] in
private theorem canvas_inject (a : J ↪ I)
    {f : (Config.sigma J fun j => d (a j)).Hom (Config.sigma I d)} (hf : f.Separated)
    (hinc : ∀ j, (Config.inc J (fun j => d (a j)) j).trans f = Config.inc I d (a j))
    (i : Ind) :
    (iso ((e.canvasIso I d).fin i)).comp (e.secSlotFin hf i) =
      (inject (fun k => (e.sec (d k)).fin i) a).comp
        (iso ((e.canvasIso J fun j => d (a j)).fin i)) := by
  let d' := fun j => d (a j)
  apply comp_iso_injective ((e.canvasIso J d').fin i).symm
  dsimp only [d']
  rw [comp_assoc (inject ..), iso_comp_symm, comp_id]
  dsimp only [Engine.canvas, extproj]
  apply ext_single
  intro j
  rw [inject_comp_single, ← canvas_single (d := d'), comp_assoc, iso_symm_comp_assoc,
    comp_assoc, ← e.secSlotFin_trans, e.secSlotFin_congr _
    ((Config.cover_inc I d).separated (a j)) (hinc j), canvas_single]

theorem fin_paint_inject (a : J ↪ I)
    {f : (Config.sigma J fun j => d (a j)).Hom (Config.sigma I d)} (hf : f.Separated)
    (hinc : ∀ j, (Config.inc J (fun j => d (a j)) j).trans f = Config.inc I d (a j))
    (h : c.Hom (Config.sigma J fun j => d (a j))) (t : Formula e c E) (i : Ind) :
    (t.paint (h.trans f)).fin i =
      ((inject (fun k => (e.sec (d k)).fin i) a).tens (.id (E.fin i))).cut
        ((t.paint h).fin i) := by
  rw [fin_paint, fin_paint, fin_eval_separated h hf, ← comp_cut, ← comp_cut, ← tens_comp,
    ← tens_comp, canvas_inject a hf hinc]

end Formula
end OAI.NumberTheory.BSD.C10
