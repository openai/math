module

public import OAI.NumberTheory.BSD.C10.Outer.Basic
import OAI.NumberTheory.BSD.C10.Outer.Cylinder

/-!
# Realizing starting formulas

Analogues of realization equations for formulas with no amplification,
starting at any stage with an embedding into a selection.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Transport
open scoped OAI.NumberTheory.ShaFiniteness.Stage.Transport.External

namespace OAI.NumberTheory.BSD.C10

variable {e : Engine} {Ω : Sample} {M : Stage} [M.Tensor]
  (X : XSystem e Ω) {P : Carrier e.L M}

namespace XSystem

variable {r : XStage .unit Ω} {s : X.Sel} (j : r.Emb (X.stage s))
  {I J : Idx} {E F : e.P.External}

def startTplHom (I : Idx) (E : e.P.External) :
    BoundedLatticeHom (Formula e (r.pow I).cfg E) (X.Tpl s I E) :=
  (Formula.growHom (.right (X.ampPow s I) E)).comp (Formula.trHom (j.pow I).hom)

variable (t u : Formula e (r.pow I).cfg E)

@[simp] theorem startTplHom_apply : X.startTplHom j I E t = X.startTpl j t := rfl

@[simp] theorem startTpl_top :
    X.startTpl j (⊤ : Formula e (r.pow I).cfg E) = ⊤ :=
  (X.startTplHom j I E).map_top'

@[simp] theorem startTpl_bot :
    X.startTpl j (⊥ : Formula e (r.pow I).cfg E) = ⊥ :=
  (X.startTplHom j I E).map_bot'

@[simp] theorem startTpl_inf :
    X.startTpl j (t ⊓ u) = X.startTpl j t ⊓ X.startTpl j u :=
  (X.startTplHom j I E).map_inf' t u

@[simp] theorem startTpl_sup :
    X.startTpl j (t ⊔ u) = X.startTpl j t ⊔ X.startTpl j u :=
  (X.startTplHom j I E).map_sup' t u

theorem lift_startTpl {s' : X.Sel} (h : s ≤ s') :
    X.lift h (X.startTpl j t) = X.startTpl (j.trans (X.step h)) t := by
  change ((X.startTpl j t).tr (X.stepPow h I).hom).grow (X.liftSlot h I E) = _
  rw [startTpl, startTpl, Formula.tr_grow, Formula.tr_tr, ← Formula.grow_comp,
    liftSlot, External.Slot.tens_comp_right, External.Slot.comp_id, stepPow,
    ← XStage.Emb.trans_hom, XStage.Emb.pow_trans]

theorem startTpl_after {r' : XStage .unit Ω} (g : r'.Emb r) (w : Formula e (r'.pow I).cfg E) :
    X.startTpl j (w.tr (g.pow I).hom) = X.startTpl (g.trans j) w := by
  rw [startTpl, startTpl, Formula.tr_tr, ← XStage.Emb.trans_hom, XStage.Emb.pow_trans]

private theorem inj_synch (d : I ↪ J) :
    (r.cfg.inj I J d).trans (j.pow J).hom =
       (j.pow I).hom.trans ((X.stage s).cfg.inj I J d) := rfl

theorem push_startTpl (d : I ↪ J) (p : E.Slot F) :
    X.push s d p (X.startTpl j t) =
      X.startTpl j ((t.tr (r.cfg.inj I J d)).grow p) := by
  change ((X.startTpl j t).tr ((X.stage s).cfg.inj I J d)).grow (X.pushSlot s d p) = _
  rw [startTpl, startTpl, Formula.tr_grow, Formula.tr_tr, Formula.tr_grow,
    Formula.tr_tr, inj_synch, ← Formula.grow_comp, pushSlot, External.Slot.tens_comp_right,
    Formula.grow_comp]

theorem startTpl_const (I : Idx) (W : E.Cut) :
    X.startTpl j (.const e (r.pow I).cfg W) =
      Formula.const e (X.space s I).cfg (⊤ ⊗ₛₓ W) := by
  refine Formula.ext fun g => ?_
  rw [startTpl, Formula.tr_const, Formula.eval_grow, Formula.eval_const, Formula.eval_const,
    External.Slot.tens_cut, External.Slot.cut_top, External.Slot.right_cut]

theorem startTpl_map (f : E ⟶ₓ F) :
    X.startTpl j (t.map f) =
      (X.startTpl j t).map ((X.ampPow s I).id ⊗ₕₓ f) := by
  refine Formula.ext fun g => External.Cut.ext fun k => ?_
  simp only [startTpl, Formula.tr_map, Formula.eval_map,
    External.Hom.map_fin, Formula.fin_eval_grow, extproj]
  exact (Slot.vertical_tens_right (.id _) _ (f.fin k)).map _

theorem startTpl_comap (f : F ⟶ₓ E) :
    X.startTpl j (t.comap f) =
      (X.startTpl j t).comap ((X.ampPow s I).id ⊗ₕₓ f) := by
  refine Formula.ext fun g => External.Cut.ext fun k => ?_
  simp only [startTpl, Formula.tr_comap, Formula.eval_comap,
    External.Hom.comap_fin, Formula.fin_eval_grow, extproj]
  exact (Slot.vertical_tens_right (.id _) _ (f.fin k)).comap _

end XSystem

namespace Outer
variable {X} (O : Outer X P) [O.Good]
variable {r : XStage .unit Ω} {s : X.Sel} (j : r.Emb (X.stage s))
  {I J : Idx} {E F : e.P.External}

def startHom (I : Idx) (E : e.P.External) :
    BoundedLatticeHom (Formula e (r.pow I).cfg E) (P.base I E).Cut :=
  (O.embedHom s I E).comp (X.startTplHom j I E)

@[simp] theorem startHom_apply (t : Formula e (r.pow I).cfg E) :
    O.startHom j I E t = O.start j t := rfl

theorem start_top (I : Idx) (E : e.P.External) :
    O.start j (⊤ : Formula e (r.pow I).cfg E) = ⊤ :=
  (O.startHom j I E).map_top'

theorem start_bot (I : Idx) (E : e.P.External) :
    O.start j (⊥ : Formula e (r.pow I).cfg E) = ⊥ :=
  (O.startHom j I E).map_bot'

theorem start_inf (t u : Formula e (r.pow I).cfg E) :
    O.start j (t ⊓ u) = O.start j t ⊓ O.start j u :=
  (O.startHom j I E).map_inf' _ _

theorem start_sup (t u : Formula e (r.pow I).cfg E) :
    O.start j (t ⊔ u) = O.start j t ⊔ O.start j u :=
  (O.startHom j I E).map_sup' _ _

theorem start_mono (I : Idx) (E : e.P.External) :
    Monotone (O.start j (I := I) (E := E)) :=
  OrderHomClass.monotone (O.startHom j I E)

theorem start_step {s' : X.Sel} (h : s ≤ s') (t : Formula e (r.pow I).cfg E) :
    O.start (j.trans (X.step h)) t = O.start j t := by
  rw [start, start, ← X.lift_startTpl, embed_lift]

omit [O.Good] in
theorem start_after {r' : XStage .unit Ω} (g : r'.Emb r) (t : Formula e (r'.pow I).cfg E) :
    O.start j (t.tr (g.pow I).hom) = O.start (g.trans j) t := by
  rw [start, start, X.startTpl_after]

theorem start_const (I : Idx) (W : E.Cut) :
    O.start j (.const e (r.pow I).cfg W) = ⊤ ⊗ₛ P.F.cut W.lim := by
  rw [start, X.startTpl_const, embed_const]

theorem start_map (f : E ⟶ₓ F) (t : Formula e (r.pow I).cfg E) :
    O.start j (t.map f) = (P.map I f.lim).map (O.start j t) := by
  rw [start, start, X.startTpl_map, embed_map]

theorem start_comap (f : E ⟶ₓ F) (t : Formula e (r.pow I).cfg F) :
    O.start j (t.comap f) = (P.map I f.lim).comap (O.start j t) := by
  rw [start, start, X.startTpl_comap, embed_comap]

theorem start_push (d : I ↪ J) (p : E.Slot F) (t : Formula e (r.pow I).cfg E) :
    O.start j ((t.tr (r.cfg.inj I J d)).grow p) =
      (P.slot I J d p.lim).cut (O.start j t) := by
  rw [start, start, ← X.push_startTpl, embed_push]

variable [M.Full]

theorem start_mapLim (f : E.lim ⟶ₒ F.lim) (t : Formula e (r.pow I).cfg E) :
    O.start j (t.mapLim f) = (P.map I f).map (O.start j t) := by
  rw [start, start, ← O.embed_mapLim s f]
  refine O.embed_congr s fun g => ?_
  rw [XSystem.startTpl, XSystem.startTpl, Formula.tr_mapLim, Formula.lim_eval_grow,
    Formula.lim_eval_mapLim, Formula.lim_eval_mapLim, Formula.lim_eval_grow,
    External.Slot.right_lim, External.Slot.right_lim]
  exact (Slot.vertical_tens_right (.id _) _ f).map _

theorem start_comapLim (f : E.lim ⟶ₒ F.lim) (t : Formula e (r.pow I).cfg F) :
    O.start j (t.comapLim f) = (P.map I f).comap (O.start j t) := by
  rw [start, start, ← O.embed_comapLim s f]
  refine O.embed_congr s fun g => ?_
  rw [XSystem.startTpl, XSystem.startTpl, Formula.tr_comapLim, Formula.lim_eval_grow,
    Formula.lim_eval_comapLim, Formula.lim_eval_comapLim, Formula.lim_eval_grow,
    External.Slot.right_lim, External.Slot.right_lim]
  exact (Slot.vertical_tens_right (.id _) _ f).comap _

open Slot in
theorem start_pushLim (d : I ↪ J) (p : Slot E.lim F.lim) (t : Formula e (r.pow I).cfg E) :
    O.start j ((t.tr (r.cfg.inj I J d)).growLim p) =
      (P.slot I J d p).cut (O.start j t) := by
  rw [start, start, ← O.embed_pushLim s d p]
  refine O.embed_congr s fun g => ?_
  rw [XSystem.startTpl, XSystem.pushLim, XSystem.startTpl,
    Formula.tr_growLim, Formula.tr_grow, Formula.tr_tr, Formula.tr_tr, XSystem.inj_synch,
    Formula.lim_eval_grow, Formula.lim_eval_growLim, Formula.lim_eval_growLim,
    Formula.lim_eval_grow, External.Slot.right_lim, External.Slot.right_lim,
    ← comp_cut, ← comp_cut, ← tens_comp, ← tens_comp, tens_comp_right]

end Outer
end OAI.NumberTheory.BSD.C10
