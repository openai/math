module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.CellDress
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.CellRefines
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.RestrictPlay

/-!
# Restriction arrows of dressed cells

The actual arrow uses a PMat cell play (unexposed). Here is its
elementary API for refinements. It can also be calculated by its
window formula in some other cases where all cuts die.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 SharedCat
open _root_.CategoryTheory CategoryTheory Log
namespace Dress

variable {C : Context}

/-- Restriction (meaningful e.g. if valid and `Refines`). -/
noncomputable def res (X Y : Dress C) : X.raw ⟶ Y.raw := by
  exact (PlayG.res C (.clear _)).arrow X Y

namespace Valid
variable {X Y Z : Dress C}

theorem res_id (h : X.Valid) : X.res X = 𝟙 _ := by
  exact ResPlay.id (.clear _) h

@[reassoc]
theorem res_comp (hx : X.Valid) (hy : Y.Valid) (hz : Z.Valid)
    (h : X.cell.Refines Y.cell) (k : Y.cell.Refines Z.cell) :
    X.res Y ≫ Y.res Z = X.res Z := by
  exact ResPlay.comp (.clear _) hx hy hz h k

theorem res_over (hx : X.Valid) (hy : Y.Valid) (h : X.cell.Refines Y.cell) :
    (X.res Y).over (C.inBlock (X.support ∪ Y.support)) := by
  exact ResPlay.over (.clear _) hx hy h

theorem dress_res (h : X.Valid) :
    (X.cell.dress C X.support).res X = X.basis.hom := by
  exact ResPlay.basis (.clear _) h

/-- Isomorphism for two-way refinement. -/
@[expose] def resIso (hx : X.Valid) (hy : Y.Valid)
    (h : X.cell.Refines Y.cell) (k : Y.cell.Refines X.cell) : X.raw ≅ Y.raw where
  hom := X.res Y
  inv := Y.res X
  hom_inv_id := (hx.res_comp hy hx h k).trans hx.res_id
  inv_hom_id := (hy.res_comp hx hy k h).trans hy.res_id

theorem res_isIso (hx : X.Valid) (hy : Y.Valid)
    (h : X.cell.Refines Y.cell) (k : Y.cell.Refines X.cell) :
    IsIso (X.res Y) := (hx.resIso hy h k).isIso_hom

set_option backward.isDefEq.respectTransparency false in
theorem res_dress (h : X.Valid) :
    X.res (X.cell.dress C X.support) = X.basis.inv := by
  erw [← Category.comp_id X.basis.inv, ← h.good.valid.res_id,
    ← h.good.valid.res_comp h h.good.valid (.refl _) (.refl _), h.dress_res,
    ← Category.assoc, h.basis.inv_hom, Category.id_comp]

theorem res_formula (hx : X.Valid) (hy : Y.Valid) (h : X.cell.Refines Y.cell) :
    X.res Y = X.basis.inv ≫ (X.cell.dress C X.support).res
      (Y.cell.dress C Y.support) ≫ Y.basis.hom := by
  erw [← hx.res_dress, ← hy.dress_res,
    hx.good.valid.res_comp hy.good.valid hy h (.refl _),
    hx.res_comp hx.good.valid hy (.refl _) h]

theorem res_same {x : TCell} {s}
    {a b : Gauge (x.raw C s)}
    (hx : (Dress.mk x s a : Dress C).Valid)
    (hy : (Dress.mk x s b : Dress C).Valid) :
    (Dress.mk x s a : Dress C).res (Dress.mk x s b) = a.inv ≫ b.hom := by
  erw [hx.res_formula hy (.refl _), hx.good.valid.res_id, Category.id_comp]

theorem res_regauge (h : X.Valid)
    {g : Gauge X.raw} (hg : g.Over (C.inBlock X.support)) :
    X.res (X.regauge g) = g.hom := by
  erw [res_same h (h.regauge hg)]
  exact (Category.assoc ..).symm.trans
    ((congrArg (· ≫ g.hom) h.basis.inv_hom).trans (Category.id_comp _))

theorem regauge_res (h : X.Valid)
    {g : Gauge X.raw} (hg : g.Over (C.inBlock X.support)) :
    (X.regauge g).res X = g.inv := by
  erw [res_same (h.regauge hg) h]
  exact (Category.assoc ..).trans
    ((congrArg (g.inv ≫ ·) h.basis.inv_hom).trans (Category.comp_id _))

end Valid
end Dress
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
