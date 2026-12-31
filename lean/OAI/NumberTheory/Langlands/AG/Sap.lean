module

public import OAI.NumberTheory.Langlands.AG.Pick

/-! # Reading an operation along the selected sheet -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open CategoryTheory Space

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]
  {U V X Y : Space k} {f : X ⟶ Y}

def Op.sap (α : Op f) : A X := α.pick (Category.id_comp f)

variable [FlatBasic k]
  {a : U ⟶ X} {b : V ⟶ Y} {g : U ⟶ V}

/-- The sheet pull of an operation at a section is the pullback of `sap`. -/
lemma Op.pull_sap (α : Op f) (hf : BRep f) (df : OpenImm (Space.diagonal f))
    (t : IsPullback a g f b) (j : V ⟶ U) (s : j ≫ g = 𝟙 _) :
    OpenImm j ∧ A.pull (j ≫ a) α.sap = (α.base t).thenAs (flatOp j) s :=
  α.pick_base_any (Category.id_comp f) hf df (.id_vert _)
    t (by rw [Category.assoc,t.w,← Category.assoc,s,Category.id_comp]) j rfl s

lemma Op.base_sap (α : Op f) (hf : BRep f) (df : OpenImm (Space.diagonal f))
    (t : IsPullback a g f b) :
    (α.base t).sap = A.pull a α.sap :=
  (α.pick_base (Category.id_comp f) hf df (.id_vert a) t (Category.id_comp g) t.w).symm

lemma A.sap_flat (y : A Y) (hf : BFlat f 0) (df : OpenImm (Space.diagonal f)) :
    (y.thenAs (flatOp f) (Category.comp_id f)).sap = A.pull f y := by
  have t := pb.isPullback f f
  have s := Category.id_comp f
  have h := (openImm_pickGraph s df).bsmooth.flat
  have q := hf.base t
  erw [Op.sap, Op.pick, Op.thenAs_base _ _ (.id _) hf.rep (.id_vert f) t
    (Category.comp_id _), FlatBasic.flatOp_base hf t,
    Op.assoc _ _ _ (.id _) q.rep h.rep _ _ (show pickGraph s ≫ pb.snd .. = 𝟙 _ from rfl)
      (Category.id_comp _), FlatBasic.flatOp_thenAs q h, FlatBasic.flatOp_id, Op.thenAs_unit _ (.id _)]
  rfl

lemma Op.sap_flat (α : Op f) (hf : BRep f) (df : OpenImm (Space.diagonal f))
    (ha : BFlat a 0) (da : OpenImm (Space.diagonal a)) :
    (α.thenAs (flatOp a) rfl).sap = A.pull a α.sap := by
  have w : a ≫ f = _ := rfl
  rw [Op.sap, ← Op.pick_pick _ w (ha.rep.comp hf) df (Category.id_comp a) da (Category.id_comp _),
      Op.thenAs_pick _ _ (Category.id_comp f) hf df ha.rep w w (Category.comp_id a)]
  exact A.sap_flat _ ha da

end OAI.NumberTheory.Langlands.AG
