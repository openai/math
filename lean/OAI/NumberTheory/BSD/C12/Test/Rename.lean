module
public import OAI.NumberTheory.BSD.C12.Test.Subst
public import OAI.NumberTheory.BSD.C06.Rename.Lex
import OAI.NumberTheory.BSD.AG.Widths.ProjectPull

/-!
# Renaming and volume forms
-/

public noncomputable section
open OAI.NumberTheory.ShaFiniteness Stage OAI.NumberTheory.RankCircuits.EC
namespace OAI.NumberTheory.BSD
open EP

variable {s t : Scope} {f : Axis → Axis} {W : Width}

theorem EP.ReadsOn.project_restrict {b} {p : Test → Poly} {g : QPair}
    (h : ReadsOn b s p W g) :
    ReadsOn b s p ((projectWidth W).restrict s s) g where
  supp := h.supp
  spec a d _ _ hx hy := by
    rw [h.spec a d hx hy,
      (FMat.In.restrict (A := projectWidth W)).restrict_eq,
      ← projectWidth_restrict, Poly.project]

theorem QPair.Fits.entry_rename {g g' : QPair}
    (e : Fits t s (graphW s f).adj g g') (h : RenameEq s t f)
    {i j} (hi : i ∈ s) (hj : j ∈ s) :
    g.entry (f i) (f j) = g'.entry i j :=
  e.entry_relabel (h.mem hi) (h.mem hj) (h.div _ hi) (h.div _ hj)
    (by rw [← Axis.row_vecMul, h.adj_row hi])
    (by rw [← Axis.row_vecMul, h.adj_row hj])

theorem RenameEq.back_project (h : RenameEq s t f) (W : Width) :
    pullW h.affine.A (projectWidth (pullW (graphW s f) W)) + h.affine.T =
      (projectWidth W).restrict s s := by
  rw [affine_A, affine_T, add_zero,
    projectWidth_pullW h.goodSubst.toRealSubst h.goodSubst_adj.toRealSubst,
    pullW_pullW, h.mul_adj, pullW_proj]

variable [AG.stage.GradeAPI]
variable {E : Geo} {C : Stage} [C.Tensor] {k : C.KLin Kalg}
  {F : LexMod (widthChart E s) C}

theorem LexMod.Regular.rename (hf : F.Regular k) (h : RenameEq s t f) :
    (F.rename h).Regular k :=
  ⟨hf.linear.rename h, hf.hasGood.rename h⟩

namespace Probes.Good
variable [C.TensorFlat] [C.TensorVol] [SubstAPI] [API] {P : Probes E C}

theorem H_fits_rename (hp : P.Good k) (hf : F.Regular k) (h : RenameEq s t f) (W : Width) :
    QPair.Fits t s (graphW s f).adj
      (P.H (F.rename h) (pullW (graphW s f) W)) (P.H F W) := by
  obtain ⟨V,hV⟩ := hf.hasGood
  have hw : (pullW (graphW s f) W).In t := h.graph_on.2.pullW
  have e := hp.H_fits_any hf.linear (hV.changeGood_rename_pull h) hw
  rw [h.back_project, (hp.api.reads hf _).uniq (hp.api.reads hf W).project_restrict] at e
  exact e

theorem H_rename (hp : P.Good k) (hf : F.Regular k) (h : RenameEq s t f)
    (W : Width) {i j} (hi : i ∈ s) (hj : j ∈ s) :
    (P.H (F.rename h) (pullW (graphW s f) W)).entry (f i) (f j) =
      (P.H F W).entry i j :=
  (hp.H_fits_rename hf h W).entry_rename h hi hj

end Probes.Good
end OAI.NumberTheory.BSD
