module

public import OAI.NumberTheory.BSD.C10.Outer.Picture
public import OAI.NumberTheory.BSD.C10.Outer.Grow
public import OAI.NumberTheory.BSD.C10.Stage.PPower
public import OAI.NumberTheory.BSD.C10.Stage.SlotNary

/-!
# Painting on merged sites

Here `paint` is used at `(PConfig.Model.merge I m).view.hom`,
a model of block diagonal covariance. We collect coherence lemmas.

Special case useful in the local readout: if t is transported from a
site or subword, we just get a cylinder.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Transport
open scoped OAI.NumberTheory.ShaFiniteness.Stage.Transport.External

namespace OAI.NumberTheory.BSD.C10.Formula
open PConfig

variable [FormulaLaws] {e : Engine} [e.Coherent] [Slot.Core e.C]
variable {p : PConfig} {I J : Idx} {X : I → QHerm p.A} (m : ∀ i, p.Model (X i))
variable {E : e.P.External}

theorem fin_paint_tr_single (i : I) (t : Formula e p.cfg E) (k : Ind) :
    ((t.tr (p.cfg.single I i)).paint (Model.merge I m).view.hom).fin k =
      ((Slot.single (fun j => (e.sec (m j).q.cfg).fin k) i).tens (.id (E.fin k))).cut
        ((t.eval (m i).view.hom).fin k) := by
  rw [paint_tr, Model.single_merge_view]
  exact fin_paint_inc (d := fun j => (m j).q.cfg) i (m i).view.hom t k

theorem fin_paint_tr_inj (a : J ↪ I) (t : Formula e (p.cfg.pow J) E) (k : Ind) :
    ((t.tr (p.cfg.inj J I a)).paint (Model.merge I m).view.hom).fin k =
      ((Slot.inject (fun j => (e.sec (m j).q.cfg).fin k) a).tens (.id (E.fin k))).cut
        ((t.paint (Model.merge J fun j => m (a j)).view.hom).fin k) := by
  rw [paint_tr, Model.inj_merge_view]
  exact fin_paint_inject (d := fun j => (m j).q.cfg) a (sigInj J I (fun j => (m j).q) a).sep
    (fun j => congrArg Emb.hom (inc_sigInj (fun i => (m i).q) a j))
    (Model.merge J fun j => m (a j)).view.hom t k

theorem paint_tr_single (i : I) (t : Formula e p.cfg E) :
    (t.tr (p.cfg.single I i)).paint (Model.merge I m).view.hom =
      ((External.Slot.single (fun j => e.sec (m j).q.cfg) i).tens (.id E)).cut
        (t.eval (m i).view.hom) := by
  refine External.Cut.ext fun k => ?_
  simp only [extproj, fin_paint_tr_single]

theorem paint_tr_inj (a : J ↪ I) (t : Formula e (p.cfg.pow J) E) :
    (t.tr (p.cfg.inj J I a)).paint (Model.merge I m).view.hom =
      ((External.Slot.inject (fun j => e.sec (m j).q.cfg) a).tens (.id E)).cut
        (t.paint (Model.merge J fun j => m (a j)).view.hom) := by
  refine External.Cut.ext fun k => ?_
  simp only [extproj, fin_paint_tr_inj]

variable [Slot.Core e.L]

theorem lim_paint_tr_single (i : I) (t : Formula e p.cfg E) :
    ((t.tr (p.cfg.single I i)).paint (Model.merge I m).view.hom).lim =
      ((Slot.single (fun j => (e.sec (m j).q.cfg).lim) i).tens (.id E.lim)).cut
        (t.eval (m i).view.hom).lim := by
  simp only [paint_tr_single, extproj]

theorem lim_paint_tr_inj (a : J ↪ I) (t : Formula e (p.cfg.pow J) E) :
    ((t.tr (p.cfg.inj J I a)).paint (Model.merge I m).view.hom).lim =
      ((Slot.inject (fun j => (e.sec (m j).q.cfg).lim) a).tens (.id E.lim)).cut
        (t.paint (Model.merge J fun j => m (a j)).view.hom).lim := by
  simp only [paint_tr_inj, extproj]

end OAI.NumberTheory.BSD.C10.Formula

namespace OAI.NumberTheory.BSD.C10.Formula

variable {e : Engine} [Slot.Core e.C]
variable {c : Cfg} {I : Idx} {d : I → Cfg} {E F : e.P.External}

open Slot in
theorem fin_paint_grow (g : c.Hom (Config.sigma I d))
    (p : E.Slot F) (t : Formula e c E) (k : Ind) :
    ((t.grow p).paint g).fin k =
      ((Slot.id ((e.canvas I d).fin k)).tens (p.fin k)).cut ((t.paint g).fin k) := by
  rw [fin_paint, fin_paint, fin_eval_grow, ← comp_cut, ← comp_cut,
    ← tens_comp, ← tens_comp, id_comp, id_comp, comp_id, comp_id]

theorem paint_grow (g : c.Hom (Config.sigma I d)) (p : E.Slot F) (t : Formula e c E) :
    (t.grow p).paint g =
      ((External.Slot.id (e.canvas I d)).tens p).cut (t.paint g) := by
  refine External.Cut.ext fun k => ?_
  rw [fin_paint_grow, External.Slot.cut_fin, External.Slot.tens_fin, External.Slot.id_fin]

end OAI.NumberTheory.BSD.C10.Formula
