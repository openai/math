import OAI.Geometry.ExoticSphere.SlotAction.PlacementSquare

/-!
Splitting the sum of two contexts is associative and compatible with the empty context.
-/

namespace OAI

noncomputable section

open _root_.CategoryTheory Category BraidedCategory MonoidalCategory
  OAI.Geometry.ExoticSphere.SlotAction
attribute [local instance] asGrammar
universe v u
variable {C D : Type} [LinearGrammar C] [LinearGrammar D]
variable {W : Type u} [Category.{v} W] [MonoidalCategory W] [SymmetricCategory W]
namespace CategoryTheory.DG.SplitDiagram
variable (F : SplitDiagram (TermContext C) W)

def splitSum (x y : ContextPresentation C) :
    F.obj (x.sum y).ctx ⟶ F.obj x.ctx ⊗ F.obj y.ctx :=
  F.split (x.cuts y)

lemma segal_splitSum [Relative W] (h : F.Segal) (x y : ContextPresentation C) :
    WeakEq (F.splitSum x y) :=
  h _

@[reassoc] theorem Hom.splitSum {F G : SplitDiagram (TermContext C) W} (α : F ⟶ G)
    (x y : ContextPresentation C) :
    α.app (x.sum y).ctx ≫ G.splitSum x y =
      F.splitSum x y ≫ (α.app x.ctx ⊗ₘ α.app y.ctx) :=
  α.split _

@[reassoc] theorem dual_splitSum (x y z w : ContextPresentation C)
    {f : x.toInputs ⟶ z.toInputs} {g : y.toInputs ⟶ w.toInputs}
    (hf : Inputs.Total f) (hg : Inputs.Total g) :
    F.totalMap (x.sum y) (z.sum w) (hf.sumMap hg) ≫ F.splitSum z w =
      F.splitSum x y ≫ (F.totalMap x z hf ⊗ₘ F.totalMap y w hg) := by
  apply F.natural
  · erw [← ContextPresentation.contextMap_comp, ← ContextPresentation.contextMap_comp,
        Inputs.sumMap_fst]
    rfl
  · erw [← ContextPresentation.contextMap_comp, ← ContextPresentation.contextMap_comp,
        Inputs.sumMap_snd]
    rfl

@[reassoc] theorem to_splitSum (a x y : ContextPresentation C) {p : a.ctx ⟶ x.ctx}
    {q : a.ctx ⟶ y.ctx}
    (c : Cuts p q) {f : a.toInputs ⟶ (x.sum y).toInputs} (hf : Inputs.Total f)
    (ep : a.contextMap x (f ≫ Inputs.fst _ _) = p) (eq : a.contextMap y (f ≫ Inputs.snd _ _) = q) :
    F.totalMap a (x.sum y) hf ≫ F.splitSum x y = F.split c := by
  have e := F.natural c (x.cuts y) (a.act (x.sum y) hf) (.id _) (.id _)
  simp only [Category.comp_id, map_id, tensorHom_id, id_whiskerRight] at e
  exact e (by rw [← ContextPresentation.contextMap_comp]; exact ep)
    (by rw [← ContextPresentation.contextMap_comp]; exact eq)

@[reassoc] theorem swap_splitSum (x y : ContextPresentation C) :
    F.totalMap (x.sum y) (y.sum x) (Inputs.total_swap _ _) ≫ F.splitSum y x =
      F.splitSum x y ≫ (β_ _ _).hom := by
  rw [splitSum, splitSum, ← F.flip]
  apply F.to_splitSum
  · rw [Inputs.swap_fst]; rfl
  · rw [Inputs.swap_snd]; rfl

@[reassoc] theorem recast_splitSum {p : C → D} (r : ChangeOfColors p)
    (X : SplitDiagram (TermContext D) W) (x y : ContextPresentation C) :
    X.totalMap ((x.sum y).post p) ((x.post p).sum (y.post p))
      (Inputs.total_reindexToSum p x.toInputs y.toInputs) ≫
        X.splitSum (x.post p) (y.post p) =
      (r.rename.preservesSlots.toPreservesCuts.pullObj X).splitSum x y := by
  apply X.to_splitSum _ _ _ (r.rename.preservesSlots.cuts (x.cuts y))
  · rw [Inputs.reindexToSum_fst r]
    exact ContextPresentation.contextMap_post _ _ r _
  · rw [Inputs.reindexToSum_snd r]
    exact ContextPresentation.contextMap_post _ _ r _

end CategoryTheory.DG.SplitDiagram

namespace Geometry.ExoticSphere.SlotAction.ContextPresentation
open OAI.CategoryTheory.DG

abbrev leftAssociated (x y z : ContextPresentation C) := (x.sum y).sum z

abbrev rightAssociated (x y z : ContextPresentation C) := x.sum (y.sum z)

omit [LinearGrammar C] in
theorem assoc_key (x y z : ContextPresentation C)
    (i : (rightAssociated x y z).ι) :
    ((leftAssociated x y z).key ((Equiv.sumAssoc x.ι y.ι z.ι).symm i)).val =
      ((rightAssociated x y z).key i).val := by
  rcases i with i|i|i
  · change ((leftAssociated x y z).key (.inl (.inl i))).val = _
    rw [key_sum_inl, key_sum_inl, key_sum_inl]
    rfl
  · change ((leftAssociated x y z).key (.inl (.inr i))).val = _
    rw [key_sum_inl, key_sum_inr, key_sum_inr, key_sum_inl]
    rfl
  · change ((leftAssociated x y z).key (.inr i)).val = _
    rw [key_sum_inr, key_sum_inr, key_sum_inr]
    exact Nat.add_assoc ..

theorem projects_assoc (x y z : ContextPresentation C) :
    Projects ((leftAssociated x y z).contextMap (rightAssociated x y z) (Inputs.assoc _ _ _)) := by
  apply projects_contextMap_pick
  intro i j ij
  change ((leftAssociated x y z).key ((Equiv.sumAssoc x.ι y.ι z.ι).symm
      ((rightAssociated x y z).key.symm i))).val <
    ((leftAssociated x y z).key ((Equiv.sumAssoc x.ι y.ι z.ι).symm
      ((rightAssociated x y z).key.symm j))).val
  rw [assoc_key, assoc_key, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact ij

end Geometry.ExoticSphere.SlotAction.ContextPresentation

namespace CategoryTheory.DG.SplitDiagram
variable (F : SplitDiagram (TermContext C) W)

/-- Precompose cut by total projection. -/
theorem via_cuts (x y a b : ContextPresentation C) {p : y.toInputs ⟶ a.toInputs}
    {q : y.toInputs ⟶ b.toInputs}
    (c : Cuts (y.contextMap a p) (y.contextMap b q))
    {f : x.toInputs ⟶ y.toInputs} (hf : Inputs.Total f) (k : Projects (x.contextMap y f)) :
    Cuts (x.contextMap a (f ≫ p)) (x.contextMap b (f ≫ q)) := by
  rw [ContextPresentation.contextMap_comp x y a, ContextPresentation.contextMap_comp x y b]
  exact ⟨proj_comp k c.fst, proj_comp k c.snd, (x.act y hf).comp_live_compl c.compl⟩

open OAI.Geometry.ExoticSphere.SlotAction.ContextPresentation

@[reassoc] theorem assoc_splitSum (x y z : ContextPresentation C) :
    F.splitSum (x.sum y) z ≫ F.splitSum x y ▷ _ ≫ (α_ _ _ _).hom =
    F.totalMap (leftAssociated x y z) (rightAssociated x y z) (Inputs.total_assoc _ _ _) ≫
      F.splitSum x (y.sum z) ≫ _ ◁ F.splitSum y z := by
  have g := via_cuts _ _ _ _ (x.cuts (y.sum z)) (Inputs.total_assoc _ _ _)
    (projects_assoc x y z)
  rw [F.to_splitSum_assoc _ _ _ g _ rfl rfl]
  apply F.coassoc
  · erw [← ContextPresentation.contextMap_comp, Inputs.assoc_fst]
    rfl
  · erw [← ContextPresentation.contextMap_comp, ← ContextPresentation.contextMap_comp,
        Category.assoc, Inputs.assoc_snd_fst]
    rfl
  · erw [← ContextPresentation.contextMap_comp, Category.assoc, Inputs.assoc_snd_snd]
    rfl

theorem blank_nil : IsEmpty (Slot ((nil : ContextPresentation C).ctx)) :=
  ⟨fun i => Fin.elim0 i⟩

theorem cut_nil (x : ContextPresentation C) :
    Cuts (x.contextMap nil (Inputs.zero _ _)) (𝟙 x.ctx) := by
  have p := x.projects_contextMap_pick nil (fun i => i.elim)
    (fun i => i.elim) (fun i => i.elim)
    (fun i => Fin.elim0 i)
  refine ⟨?_, proj_id _, ?_⟩
  · convert p using 1
    congr 1; exact Inputs.hom_ext (fun i => i.elim)
  · have e : DG.live (x.contextMap nil (Inputs.zero _ _)) = ∅ := by
      ext i
      exact ⟨fun ⟨j, _⟩ => Fin.elim0 j, False.elim⟩
    rw [live_id, e, Set.compl_empty]

theorem from_nil (x : ContextPresentation C) :
    Inputs.Total (Inputs.zero ContextPresentation.nil.toInputs x.toInputs) :=
  fun i => i.elim

def unitValue (x : ContextPresentation C) : 𝟙_ W ⟶ F.obj x.ctx :=
  (F.unit blank_nil).inv ≫ F.totalMap nil x (from_nil x)

@[reassoc] theorem right_splitSum (x y : ContextPresentation C) :
    F.totalMap y (x.sum y) (Inputs.total_right _ _) ≫ F.splitSum x y =
      (λ_ _).inv ≫ F.unitValue x ▷ _ := by
  have e := F.natural (cut_nil y) (x.cuts y)
    (y.act (x.sum y) (Inputs.total_right _ _)) (nil.act x (from_nil x)) (.id _)
    (by erw [← ContextPresentation.contextMap_comp, ← ContextPresentation.contextMap_comp, Inputs.right_fst, Inputs.zero_comp])
    (by erw [← ContextPresentation.contextMap_comp, Inputs.right_snd, contextMap_id, Category.comp_id])
  unfold unitValue totalMap splitSum
  rw [e, map_id, tensorHom_id, ← F.cons (cut_nil y) rfl blank_nil,
      Category.assoc, ← comp_whiskerRight, Iso.hom_inv_id_assoc]

@[reassoc] theorem left_splitSum (x y : ContextPresentation C) :
    F.totalMap x (x.sum y) (Inputs.total_left _ _) ≫ F.splitSum x y =
      (ρ_ _).inv ≫ _ ◁ F.unitValue y := by
  have e := F.natural (cut_nil x).flip (x.cuts y)
    (x.act (x.sum y) (Inputs.total_left _ _)) (.id _) (nil.act y (from_nil y))
    (by erw [← ContextPresentation.contextMap_comp, Inputs.left_fst, contextMap_id, Category.comp_id])
    (by erw [← ContextPresentation.contextMap_comp, ← ContextPresentation.contextMap_comp, Inputs.left_snd, Inputs.zero_comp])
  unfold unitValue totalMap splitSum
  rw [e, map_id, id_tensorHom, F.flip (cut_nil x),
      ← leftUnitor_inv_braiding, ← F.cons (cut_nil x) rfl blank_nil]
  simp only [Category.assoc, braiding_naturality_left_assoc]
  rw [← whiskerLeft_comp, Iso.hom_inv_id_assoc]

end CategoryTheory.DG.SplitDiagram

end

end OAI
