module

public import OAI.NumberTheory.BSD.C06.Rename.Basic
public import OAI.NumberTheory.BSD.C06.Lex.WidthMove

/-!
# Renaming modules
`F.rename (h : RenameEq s t f)` relabels the scope along `f`. Its
evaluation at `W` is definitionally `F.eval (pullW (graphW s f).adj W)`.
`renameEval` gives the reverse comparison.

The operation is functorial up to isomorphism (`renameIdIso`,
`renameTransIso`, doubling back: `renameSymmIso`).
-/

attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BSD

open RankCircuits.EC (Geo)
open ShaFiniteness ShaFiniteness.Stage AG

variable {E : Geo} {C : Stage}
variable {s t u : Scope} {f g : Axis → Axis} {W U V : Width} {x : MarkVal}

namespace RenameEq
variable (h : RenameEq s t f)
include h

theorem adj_pullM (hx : x.In s) : pullM (graphW s f).adj (pullM (graphW s f) x) = x := by
  rw [pullM_pullM h.goodSubst.toRatBlock h.goodSubst_adj.toRatBlock,
    h.mul_adj, hx.pullM_proj]

theorem pullM_adj (hx : x.In t) : pullM (graphW s f) (pullM (graphW s f).adj x) = x := by
  rw [pullM_pullM h.goodSubst_adj.toRatBlock h.goodSubst.toRatBlock,
    h.adj_mul, hx.pullM_proj]

omit h in
theorem graph_congr (e : Set.EqOn f g s) : graphW s f = graphW s g :=
  Finset.sum_congr rfl (fun _ hi => by rw [e hi])

variable [stage.GradeAPI] [EncodeAPI]

theorem pull_tag (hx : x ∈ tagMarks E s U V) :
    pullM (graphW s f) x ∈ tagMarks E t (pullW (graphW s f) U) (pullW (graphW s f) V) := by
  have h' := h.symm.affine.pullM_mem_tag hx
  rwa [h.affine_symm_A, h.affine_symm_wt, h.affine_symm_wt] at h'

end RenameEq

variable [stage.GradeAPI]

namespace LexMod

section
variable (F : LexMod (widthChart E s) C) (h : RenameEq s t f)

abbrev rename := F.change h.affine

theorem rename_eval (W : Width) :
    (F.rename h).eval W = F.eval (pullW (graphW s f).adj W) := rfl

theorem rename_congr (k : RenameEq s t g) (e : Set.EqOn f g s) :
    F.rename h = F.rename k :=
  congrArg F.change (h.affine_congr k e)

def renameEval (hw : W.In s) :
    (F.rename h).eval (pullW (graphW s f) W) ≅ₒ F.eval W :=
  F.evalCongr (congrArg _ (h.adj_pull hw))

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

theorem renameEval_act_tag (hu : U.In s) (hv : V.In s) (hx : x ∈ tagMarks E s U V)
    (a : (F.rename h).eval (pullW (graphW s f) U)) :
    F.renameEval h hv
      ((F.rename h).act _ (pullW (graphW s f) V) (pullM (graphW s f) x) a)
      = F.act U V x (F.renameEval h hu a) := by
  have xin : x.In s := by
    rw [← encodeHom_decodeHom hx]
    apply encodeHom_in
  rw [renameEval_eq, renameEval_eq, rename_act_tag _ _ (h.pull_tag hx),
    h.adj_pullM xin, evalCongr_act, act_evalCongr]

theorem renameEval_act
    (hu : GoodWidthIn s U) (hv : GoodWidthIn s V) (hx : x ∈ marks E (V - U))
    (a : (F.rename h).eval (pullW (graphW s f) U)) :
    F.renameEval h hv.2
      ((F.rename h).act _ (pullW (graphW s f) V) (pullM (graphW s f) x) a)
      = F.act U V x (F.renameEval h hu.2 a) :=
  F.renameEval_act_tag h _ _ (hu.mem_tagMarks hv hx) a

end

section
variable {F G : LexMod (widthChart E s) C} (h : RenameEq s t f)

abbrev Hom.rename (e : F.Hom G) : (F.rename h).Hom (G.rename h) := e.change h.affine

theorem Hom.rename_eval (e : F.Hom G) (W : Width) :
    (e.rename h).eval W = e.eval (pullW (graphW s f).adj W) := rfl

abbrev Iso.rename (e : F.Iso G) : (F.rename h).Iso (G.rename h) := e.change h.affine

theorem Iso.rename_eval (e : F.Iso G) (W : Width) :
    (e.rename h).eval W = e.eval (pullW (graphW s f).adj W) := rfl

theorem Hom.eval_renameEval (e : F.Hom G)
    (hw : W.In s) (a : (F.rename h).eval (pullW (graphW s f) W)) :
    e.eval W (F.renameEval h hw a) =
      G.renameEval h hw ((e.rename h).eval (pullW (graphW s f) W) a) :=
  e.eval_evalCongr (congrArg _ (h.adj_pull hw)) a

theorem IsLinear.rename {σ : C.Scalars Kalg} (l : F.IsLinear σ) :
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
variable {F : LexMod (widthChart E s) C}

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
variable (F : LexMod (widthChart E s) C)

def renameIdIso : (F.rename (.refl s)).Iso F :=
  (F.changeIso (c := (RenameEq.refl s).affine) (d := .id s)
    (RenameEq.affine_refl_A s) rfl).trans F.changeIdIso

omit [EncodeAPI] [stage.GradeAPI] [stage.SetupAPI] [LexCogenAPI] in
theorem round_rename_id (s : Scope) (W : Width) :
    roundWidth s (pullW (graphW s id).adj W) = roundWidth s W :=
  round_change (c := (RenameEq.refl s).affine) (d := .id s)
    (RenameEq.affine_refl_A s) rfl W

theorem renameIdIso_eval (W : Width) :
    (F.renameIdIso).eval W = F.evalCongr (round_rename_id s W) := by
  rw [renameIdIso, Iso.trans_eval, changeIso_eval, changeIdIso_eval]
  rfl

variable (h : RenameEq s t f)

section
variable (k : RenameEq t u g)

def renameTransIso :
    ((F.rename h).rename k).Iso (F.rename (h.trans k)) :=
  (F.changeTransIso k.affine h.affine).trans
    (F.changeIso (congrArg WidthAffine.A (h.affine_trans k).symm)
      (congrArg WidthAffine.T (h.affine_trans k).symm))

theorem renameTransIso_eval (W : Width) :
    (F.renameTransIso h k).eval W =
      F.evalCongr (U := pullW (graphW s f).adj (pullW (graphW t g).adj W))
        (V := pullW (graphW s (g ∘ f)).adj W)
        (by rw [← h.graph_comp, pullW_pullW, FMat.adj_mul]) := by
  rw [renameTransIso, Iso.trans_eval, changeTransIso_eval, changeIso_eval]
  rfl

end

omit [EncodeAPI] [stage.GradeAPI] [stage.SetupAPI] [LexCogenAPI] in
theorem round_rename_symm (W : Width) :
    roundWidth s (pullW (graphW s f).adj (pullW (graphW t h.rev).adj W)) =
      roundWidth s W := by
  change roundWidth s ((h.symm.affine.trans h.affine).wt W) = _
  rw [h.affine_trans_symm]
  exact round_rename_id s W

def renameSymmIso : ((F.rename h).rename h.symm).Iso F :=
  F.changeCancelIso h.affine h.symm.affine
    (by rw [h.affine_symm_A, h.affine_A, h.mul_adj])
    (by simp)

theorem renameSymmIso_eval (W : Width) :
    (F.renameSymmIso h).eval W = F.evalCongr (round_rename_symm h W) := by
  rw [renameSymmIso, changeCancelIso, Iso.trans_eval, changeTransIso_eval,
    Iso.trans_eval, changeIso_eval, changeIdIso_eval]
  rfl

section
variable (G : LexMod (widthChart E t) C)

def symmRenameIso : ((G.rename h.symm).rename h).Iso G :=
  G.changeCancelIso h.symm.affine h.affine
    (by rw [h.affine_symm_A, h.affine_A, h.adj_mul])
    (by simp)

omit [EncodeAPI] [stage.GradeAPI] [stage.SetupAPI] [LexCogenAPI] in
theorem round_symm_rename (W : Width) :
    roundWidth t (pullW (graphW t h.rev).adj (pullW (graphW s f).adj W)) =
      roundWidth t W := by
  change roundWidth t ((h.affine.trans h.symm.affine).wt W) = _
  rw [h.affine_symm_trans]
  exact round_rename_id t W

theorem symmRenameIso_eval (W : Width) :
    (G.symmRenameIso h).eval W = G.evalCongr (round_symm_rename h W) := by
  rw [symmRenameIso, changeCancelIso, Iso.trans_eval, changeTransIso_eval,
    Iso.trans_eval, changeIso_eval, changeIdIso_eval]
  rfl

end

theorem rename_exact_iff : (F.rename h).Exact ↔ F.Exact :=
  ⟨fun g => (F.renameSymmIso h).exact (g.rename _), fun g => g.rename _⟩

theorem rename_isAcyclic_iff (hw : W.In t) :
    (F.rename h).IsAcyclic W ↔ F.IsAcyclic (pullW (graphW s f).adj W) := by
  refine ⟨fun g => (F.renameSymmIso h).acyclic ?_, IsAcyclic.rename_adj h⟩
  rw [h.adj_graph]
  exact g.rename _ hw

theorem good_of_rename (g : (F.rename h).Good W) : F.Good (pullW (graphW s f).adj W) := by
  rw [h.adj_graph]
  exact (F.renameSymmIso h).good (g.rename _)

theorem rename_good_iff (hw : GoodWidthIn t W) :
    (F.rename h).Good W ↔ F.Good (pullW (graphW s f).adj W) :=
  ⟨F.good_of_rename h, fun g => g.rename_adj h hw⟩

theorem rename_hasGood_iff :
    (F.rename h).HasGood ↔ F.HasGood :=
  ⟨fun g => (F.renameSymmIso h).hasGood (g.rename _), fun g => g.rename _⟩

theorem rename_goodPD_iff :
    (F.rename h).GoodPD ↔ F.GoodPD :=
  ⟨fun g => (F.renameSymmIso h).goodPD (g.rename _), fun g => g.rename _⟩

end LexMod
end OAI.NumberTheory.BSD
