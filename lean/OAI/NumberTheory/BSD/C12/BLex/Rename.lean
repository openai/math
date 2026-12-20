module

public import OAI.NumberTheory.BSD.C12.BLex.WidthMove
public import OAI.NumberTheory.BSD.C06.Rename.Lex

/-!
# Renaming for BLex

Adapted from the LexMod version.
-/

-- See BSD.AG.Marks.Hom: for performance when synthesizing `Module Kalg`.
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD

open RankCircuits.EC (Geo)
open ShaFiniteness ShaFiniteness.Stage AG AC

variable {E : Geo} {C : AC}
variable {s t u : Scope} {f g : Axis → Axis} {W U V : Width} {x : MarkVal}

variable [stage.GradeAPI]

namespace BLex

section
variable (F : BLex (widthChart E s) C) (h : RenameEq s t f)

abbrev rename : BLex (widthChart E t) C := F.change h.affine

@[acproj] theorem rename_over : (F.rename h).over = F.over.rename h := rfl
@[acproj] theorem rename_gen : (F.rename h).gen = F.gen.rename h := rfl

theorem rename_eval (W : Width) :
    (F.rename h).eval W = F.eval (pullW (graphW s f).adj W) := rfl

theorem rename_congr (k : RenameEq s t g) (e : Set.EqOn f g s) :
    F.rename h = F.rename k :=
  congrArg F.change (h.affine_congr k e)

def renameEval (hw : W.In s) :
    (F.rename h).eval (pullW (graphW s f) W) ≅ᵦ F.eval W :=
  F.evalCongr (congrArg _ (h.adj_pull hw))

@[simp] theorem renameEval_obj (hw : W.In s) : (F.renameEval h hw).obj = F.over.renameEval h hw := rfl
@[simp] theorem renameEval_fiber (hw : W.In s) :
    (F.renameEval h hw).fiber = F.gen.renameEval h hw := rfl

theorem renameEval_eq (hw : W.In s) :
    F.renameEval h hw = F.evalCongr (congrArg _ (h.adj_pull hw)) := rfl

variable [EncodeAPI]

theorem rename_act_tag (hx : x ∈ tagMarks E t U V) :
    (F.rename h).act U V x =
      F.act (pullW (graphW s f).adj U) (pullW (graphW s f).adj V) (pullM (graphW s f).adj x) :=
  F.change_act_tag h.affine hx

theorem rename_act (hu : GoodWidthIn t U) (hv : GoodWidthIn t V) (hx : x ∈ marks E (V - U)) :
    (F.rename h).act U V x =
      F.act (pullW (graphW s f).adj U) (pullW (graphW s f).adj V) (pullM (graphW s f).adj x) :=
  F.change_act h.affine hu hv hx

theorem renameEval_act_tag (hu : U.In s) (hv : V.In s) (hx : x ∈ tagMarks E s U V) :
    (F.renameEval h hv).hom ∘ᵦ
      (F.rename h).act _ (pullW (graphW s f) V) (pullM (graphW s f) x) =
      F.act U V x ∘ᵦ (F.renameEval h hu).hom :=
  Bundle.Hom.ext (Obj.Hom.ext (F.over.renameEval_act_tag h hu hv hx))

theorem renameEval_act
    (hu : GoodWidthIn s U) (hv : GoodWidthIn s V) (hx : x ∈ marks E (V - U)) :
    (F.renameEval h hv.2).hom ∘ᵦ
      (F.rename h).act _ (pullW (graphW s f) V) (pullM (graphW s f) x) =
      F.act U V x ∘ᵦ (F.renameEval h hu.2).hom :=
  Bundle.Hom.ext (Obj.Hom.ext (F.over.renameEval_act h hu hv hx))

end

section
variable {F G : BLex (widthChart E s) C} (h : RenameEq s t f)

abbrev Hom.rename (e : F.Hom G) : (F.rename h).Hom (G.rename h) := e.change h.affine

theorem Hom.rename_over (e : F.Hom G) : (e.rename h).over = e.over.rename h := rfl
theorem Hom.rename_gen (e : F.Hom G) : (e.rename h).gen = e.gen.rename h := rfl

theorem Hom.rename_eval (e : F.Hom G) (W : Width) :
    (e.rename h).eval W = e.eval (pullW (graphW s f).adj W) := rfl

abbrev Iso.rename (e : F.Iso G) : (F.rename h).Iso (G.rename h) := e.change h.affine

theorem Iso.rename_over (e : F.Iso G) : (e.rename h).over = e.over.rename h := rfl
theorem Iso.rename_gen (e : F.Iso G) : (e.rename h).gen = e.gen.rename h := rfl

theorem Iso.rename_eval (e : F.Iso G) (W : Width) :
    (e.rename h).eval W = e.eval (pullW (graphW s f).adj W) := rfl

theorem Hom.eval_renameEval (e : F.Hom G) (hw : W.In s) :
    e.eval W ∘ᵦ (F.renameEval h hw).hom =
      (G.renameEval h hw).hom ∘ᵦ (e.rename h).eval (pullW (graphW s f) W) :=
  Bundle.Hom.ext (Obj.Hom.ext (e.over.eval_renameEval h hw))

theorem IsLinear.rename [C.Tensor] {σ : C.KLin Kalg} (l : F.IsLinear σ) :
    (F.rename h).IsLinear σ :=
  l.pre (h.affine.isLinear_pre E)

theorem Exact.rename (g : F.Exact) : (F.rename h).Exact := g.change _

theorem IsAcyclic.rename_adj (g : F.IsAcyclic (pullW (graphW s f).adj W)) :
    (F.rename h).IsAcyclic W :=
  IsAcyclic.change _ g

theorem IsAcyclic.rename (g : F.IsAcyclic W) (hw : W.In s) :
    (F.rename h).IsAcyclic (pullW (graphW s f) W) := by
  apply IsAcyclic.rename_adj
  rwa [h.adj_pull hw]

end

section
variable {F : BLex (widthChart E s) C}

omit [stage.GradeAPI] in
theorem Good.changeGood_rename (g : F.Good (pullW (graphW s f).adj W))
    (h : RenameEq s t f) (hw : GoodWidthIn t W) :
    F.ChangeGood h.affine W :=
  g.changeGood_diag _ hw (fun _ => h.adj_diagonal)

omit [stage.GradeAPI] in
theorem Good.changeGood_rename_pull (g : F.Good W) (h : RenameEq s t f) :
    F.ChangeGood h.affine (pullW (graphW s f) W) :=
  Good.changeGood_rename (by rwa [h.adj_pull g.valid.2]) h (h.pull_valid g.valid)

theorem Good.rename_adj (g : F.Good (pullW (graphW s f).adj W))
    (h : RenameEq s t f) (hw : GoodWidthIn t W) :
    (F.rename h).Good W :=
  (g.changeGood_rename h hw).change_good

theorem Good.rename (g : F.Good W) (h : RenameEq s t f) :
    (F.rename h).Good (pullW (graphW s f) W) :=
  (g.changeGood_rename_pull h).change_good

theorem HasGood.rename (g : F.HasGood) (h : RenameEq s t f) : (F.rename h).HasGood :=
  let ⟨_, b⟩ := g
  (b.rename h).hasGood

theorem GoodPD.rename (g : F.GoodPD) (h : RenameEq s t f) : (F.rename h).GoodPD :=
  g.change _ fun _ _ => h.adj_pd

end

/-! ## Functoriality -/

variable [EncodeAPI] [stage.SetupAPI] [LexCogenAPI]
variable (F : BLex (widthChart E s) C)

def renameIdIso : (F.rename (.refl s)).Iso F :=
  (F.changeIso (c := (RenameEq.refl s).affine) (d := .id s)
    (RenameEq.affine_refl_A s) rfl).trans F.changeIdIso

@[simp] theorem renameIdIso_over : F.renameIdIso.over = F.over.renameIdIso := rfl
@[simp] theorem renameIdIso_gen : F.renameIdIso.gen = F.gen.renameIdIso := rfl

theorem renameIdIso_eval (W : Width) :
    (F.renameIdIso).eval W = F.evalCongr (LexMod.round_rename_id s W) :=
  Bundle.Iso.ext (F.over.renameIdIso_eval W)

variable (h : RenameEq s t f)

section
variable (k : RenameEq t u g)

def renameTransIso :
    ((F.rename h).rename k).Iso (F.rename (h.trans k)) :=
  (F.changeTransIso k.affine h.affine).trans
    (F.changeIso (congrArg WidthAffine.A (h.affine_trans k).symm)
      (congrArg WidthAffine.T (h.affine_trans k).symm))

@[simp] theorem renameTransIso_over : (F.renameTransIso h k).over = F.over.renameTransIso h k := rfl
@[simp] theorem renameTransIso_gen : (F.renameTransIso h k).gen = F.gen.renameTransIso h k := rfl

theorem renameTransIso_eval (W : Width) :
    (F.renameTransIso h k).eval W =
      F.evalCongr (U := pullW (graphW s f).adj (pullW (graphW t g).adj W))
        (V := pullW (graphW s (g ∘ f)).adj W)
        (by rw [← h.graph_comp, pullW_pullW, FMat.adj_mul]) :=
  Bundle.Iso.ext (F.over.renameTransIso_eval h k W)

end

def renameSymmIso : ((F.rename h).rename h.symm).Iso F :=
  F.changeCancelIso h.affine h.symm.affine
    (by rw [h.affine_symm_A, h.affine_A, h.mul_adj])
    (by simp)

@[simp] theorem renameSymmIso_over : (F.renameSymmIso h).over = F.over.renameSymmIso h := rfl
@[simp] theorem renameSymmIso_gen : (F.renameSymmIso h).gen = F.gen.renameSymmIso h := rfl

theorem renameSymmIso_eval (W : Width) :
    (F.renameSymmIso h).eval W = F.evalCongr (LexMod.round_rename_symm h W) :=
  Bundle.Iso.ext (F.over.renameSymmIso_eval h W)

section
variable (G : BLex (widthChart E t) C)

def symmRenameIso : ((G.rename h.symm).rename h).Iso G :=
  G.changeCancelIso h.symm.affine h.affine
    (by rw [h.affine_symm_A, h.affine_A, h.adj_mul])
    (by simp)

@[simp] theorem symmRenameIso_over : (G.symmRenameIso h).over = G.over.symmRenameIso h := rfl
@[simp] theorem symmRenameIso_gen : (G.symmRenameIso h).gen = G.gen.symmRenameIso h := rfl

theorem symmRenameIso_eval (W : Width) :
    (G.symmRenameIso h).eval W = G.evalCongr (LexMod.round_symm_rename h W) :=
  Bundle.Iso.ext (G.over.symmRenameIso_eval h W)

end

theorem rename_exact_iff : (F.rename h).Exact ↔ F.Exact :=
  F.over.rename_exact_iff h

theorem rename_isAcyclic_iff (hw : W.In t) :
    (F.rename h).IsAcyclic W ↔ F.IsAcyclic (pullW (graphW s f).adj W) :=
  F.over.rename_isAcyclic_iff h hw

theorem good_of_rename (g : (F.rename h).Good W) : F.Good (pullW (graphW s f).adj W) :=
  F.over.good_of_rename h g

theorem rename_good_iff (hw : GoodWidthIn t W) :
    (F.rename h).Good W ↔ F.Good (pullW (graphW s f).adj W) :=
  F.over.rename_good_iff h hw

theorem rename_hasGood_iff :
    (F.rename h).HasGood ↔ F.HasGood :=
  F.over.rename_hasGood_iff h

theorem rename_goodPD_iff :
    (F.rename h).GoodPD ↔ F.GoodPD :=
  F.over.rename_goodPD_iff h

end BLex
end OAI.NumberTheory.BSD
