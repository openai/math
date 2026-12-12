import OAI.CategoryTheory.HorizontalBar.BarPresentation
import OAI.Geometry.ExoticSphere.HorizontalDescent.CellInclusions

/-!
Changes of the underlying diagram and of the slot involutions act on tiles and on their vertex and
slot entries.
-/

namespace OAI

noncomputable section

set_option genInjectivity false

open _root_.CategoryTheory MonoidalCategory OAI.Geometry.ExoticSphere.SlotAction
  OAI.Geometry.ExoticSphere.Incidence OAI.Geometry.Manifold.TorusGluing
open OAI.CategoryTheory.DG hiding HasSlots.Slot Seam

structure Geometry.ExoticSphere.HorizontalDescent.TileDiagram.EvaluationMap
    (E F : Geometry.ExoticSphere.HorizontalDescent.TileDiagram.Evaluation) where
  admissible {x : Geometry.ExoticSphere.HorizontalDescent.TileDiagram.Tile} : E.Admissible x → F.Admissible x
  app {x : Geometry.ExoticSphere.HorizontalDescent.TileDiagram.Tile} (h : E.Admissible x) :
    E.panelValue x h ⟶ F.panelValue x (admissible h)
  run {x y} (f : Geometry.ExoticSphere.HorizontalDescent.TileDiagram.TileMap x y) (h : E.Admissible y) :
    E.run f h ≫ app h = app (h.sub f.vertices_mono) ≫ F.run f (admissible h)
  splitMap {x y z d} (p : Geometry.ExoticSphere.HorizontalDescent.TileDiagram.TileSplit d x y z) (h : E.Admissible x) :
    app h ≫ F.splitMap p (admissible h) =
      E.splitMap p h ≫ (app (h.sub p.left_vertices_sub) ⊗ₘ app (h.sub p.right_vertices_sub))

variable {σ : Bool} {v : Set Seam}
  {X Y : SplitDiagram (TermContext (VertexColor σ v)) CategoryTheory.BigradedDG.Morita.DGAlgebra}
    {i : Seam} {x : Geometry.ExoticSphere.HorizontalDescent.TileDiagram.Tile}

abbrev Geometry.ExoticSphere.HorizontalDescent.TileDiagram.Evaluation.of (h : X.Segal)
    (χ : Geometry.ExoticSphere.HorizontalDescent.TileDiagram.SlotTurns) :
    Evaluation :=
  ⟨σ, v, χ, X, h⟩

def Geometry.ExoticSphere.HorizontalDescent.TileDiagram.mapEvaluation (f : X ⟶ Y) (hx : X.Segal)
    (hy : Y.Segal) (χ : Geometry.ExoticSphere.HorizontalDescent.TileDiagram.SlotTurns) :
    Geometry.ExoticSphere.HorizontalDescent.TileDiagram.EvaluationMap (.of hx χ) (.of hy χ) where
  admissible h := h
  app _ := f.app _
  run g h := f.natural_totalMap _ _ (g.total (.same h))
  splitMap p h := f.fork (p.contextPartition _ h.vertices_sub).complementary

lemma Geometry.ExoticSphere.HorizontalDescent.TileDiagram.mapEvaluation_vertexInclusion (f : X ⟶ Y)
    (hx : X.Segal) (hy : Y.Segal)
    (χ : Geometry.ExoticSphere.HorizontalDescent.TileDiagram.SlotTurns)
    (h : Geometry.ExoticSphere.HorizontalDescent.TileDiagram.Admissible χ σ v x)
      (k : i ∈ x.vertices) :
    (Geometry.ExoticSphere.HorizontalDescent.TileDiagram.Evaluation.of hx χ).vertexInclusion h k ≫
      (Geometry.ExoticSphere.HorizontalDescent.TileDiagram.mapEvaluation f hx hy χ).app h =
      f.app _ ≫ (Geometry.ExoticSphere.HorizontalDescent.TileDiagram.Evaluation.of hy
          χ).vertexInclusion h k :=
  f.natural_totalMap _ _ (x.vertexEmbedding _ h.vertices_sub k).total

lemma Geometry.ExoticSphere.HorizontalDescent.TileDiagram.mapEvaluation_rowInclusion (f : X ⟶ Y)
    (hx : X.Segal) (hy : Y.Segal)
    (χ : Geometry.ExoticSphere.HorizontalDescent.TileDiagram.SlotTurns)
    (h : Geometry.ExoticSphere.HorizontalDescent.TileDiagram.Admissible χ σ v x) (s : Slot) (n : ℕ)
      (k : n < x.width s) :
    (Geometry.ExoticSphere.HorizontalDescent.TileDiagram.Evaluation.of hx χ).rowInclusion h s n k ≫
      (Geometry.ExoticSphere.HorizontalDescent.TileDiagram.mapEvaluation f hx hy χ).app h =
      f.app _ ≫ (Geometry.ExoticSphere.HorizontalDescent.TileDiagram.Evaluation.of hy
          χ).rowInclusion h s n k :=
  f.natural_totalMap _ _ (x.rowEmbedding _ h.vertices_sub s n k).total

lemma Geometry.ExoticSphere.HorizontalDescent.TileDiagram.all_admissible
    (χ : Geometry.ExoticSphere.HorizontalDescent.TileDiagram.SlotTurns)
    (x : Geometry.ExoticSphere.HorizontalDescent.TileDiagram.Tile) :
    Geometry.ExoticSphere.HorizontalDescent.TileDiagram.Admissible χ true Set.univ x :=
  (Geometry.ExoticSphere.HorizontalDescent.TileDiagram.TileMap.CompatibleTurns.signed x χ χ).fit

abbrev Geometry.ExoticSphere.HorizontalDescent.TileDiagram.Tile.signedContext
    (x : Geometry.ExoticSphere.HorizontalDescent.TileDiagram.Tile) :=
  x.context true (Set.subset_univ _)

namespace Geometry.ExoticSphere.HorizontalDescent.TileDiagram.TileMap

variable {y : Tile}

abbrev reorient (x : Tile) (χ ψ : SlotTurns) :
    x.signedContext.toInputs ⟶ x.signedContext.toInputs :=
  (TileMap.id x).contextMap (.signed x χ ψ)

lemma reorient_reorient (x : Tile) (χ ψ : SlotTurns) :
    reorient x χ ψ ≫ reorient x ψ χ = 𝟙 _ := by
  rw [reorient, reorient, TileMap.contextMap_seq]
  apply Eq.trans _ (TileMap.contextMap_id (all_admissible χ x))
  exact congrArg (β := x.signedContext.toInputs ⟶ x.signedContext.toInputs)
    (fun f : TileMap x x => f.contextMap (.signed x χ χ) :
    TileMap x x → (x.signedContext.toInputs ⟶ x.signedContext.toInputs)) (TileMap.id_seq _)

lemma square (χ ψ : SlotTurns) (f : TileMap x y) :
    f.contextMap (.same (all_admissible χ y)) ≫ reorient y χ ψ =
      reorient x χ ψ ≫ f.contextMap (.same (all_admissible ψ y)) := by
  rw [reorient, reorient, contextMap_seq, contextMap_seq]
  exact congrArg (β := x.signedContext.toInputs ⟶ y.signedContext.toInputs)
    (fun g : TileMap x y => g.contextMap (.signed y χ ψ) :
    TileMap x y → (x.signedContext.toInputs ⟶ y.signedContext.toInputs)) (f.seq_id.trans f.id_seq.symm)

lemma total_reorient (x : Tile) (χ ψ : SlotTurns) : Inputs.Total (reorient x χ ψ) :=
  (TileMap.id x).total _

end Geometry.ExoticSphere.HorizontalDescent.TileDiagram.TileMap

variable {M : SplitDiagram (TermContext SignedColor) CategoryTheory.BigradedDG.Morita.DGAlgebra}

def Geometry.ExoticSphere.HorizontalDescent.TileDiagram.translate (hm : M.Segal)
    (χ ψ : Geometry.ExoticSphere.HorizontalDescent.TileDiagram.SlotTurns) :
    Geometry.ExoticSphere.HorizontalDescent.TileDiagram.EvaluationMap (.of hm χ) (.of hm ψ) where
  admissible _ := Geometry.ExoticSphere.HorizontalDescent.TileDiagram.all_admissible ψ _
  app {x} _ := M.totalMap x.signedContext x.signedContext (Geometry.ExoticSphere.HorizontalDescent.TileDiagram.TileMap.total_reorient x χ ψ)
  run {x y} f h := by
    unfold Geometry.ExoticSphere.HorizontalDescent.TileDiagram.Evaluation.run
    erw [M.totalMap_comp, M.totalMap_comp]
    exact M.totalMap_congr _ _ _ _
      (Geometry.ExoticSphere.HorizontalDescent.TileDiagram.TileMap.square _ _ _)
  splitMap {x y z d} p _ := by
    apply CategoryTheory.HorizontalBar.ContextPartition.natural
    · have e := Geometry.ExoticSphere.HorizontalDescent.TileDiagram.TileMap.square χ ψ p.includeLeft
      rw [p.contextMap_includeLeft (Geometry.ExoticSphere.HorizontalDescent.TileDiagram.all_admissible χ x),
          p.contextMap_includeLeft (Geometry.ExoticSphere.HorizontalDescent.TileDiagram.all_admissible ψ
            x)] at e
      exact e
    · have e :=
        Geometry.ExoticSphere.HorizontalDescent.TileDiagram.TileMap.square χ ψ p.includeRight
      rw [p.contextMap_includeRight (Geometry.ExoticSphere.HorizontalDescent.TileDiagram.all_admissible χ x),
          p.contextMap_includeRight (Geometry.ExoticSphere.HorizontalDescent.TileDiagram.all_admissible ψ
            x)] at e
      exact e

lemma Geometry.ExoticSphere.HorizontalDescent.TileDiagram.translate_inverse (hm : M.Segal)
    (χ ψ : Geometry.ExoticSphere.HorizontalDescent.TileDiagram.SlotTurns)
    (x : Geometry.ExoticSphere.HorizontalDescent.TileDiagram.Tile) :
    (Geometry.ExoticSphere.HorizontalDescent.TileDiagram.translate hm χ ψ).app
      (Geometry.ExoticSphere.HorizontalDescent.TileDiagram.all_admissible χ x) ≫
      (Geometry.ExoticSphere.HorizontalDescent.TileDiagram.translate hm ψ χ).app
        (Geometry.ExoticSphere.HorizontalDescent.TileDiagram.all_admissible ψ x) = 𝟙 _ := by
  dsimp only [Geometry.ExoticSphere.HorizontalDescent.TileDiagram.translate]
  erw [M.totalMap_comp, ← M.totalMap_id x.signedContext]
  exact M.totalMap_congr _ _ _ _
    (Geometry.ExoticSphere.HorizontalDescent.TileDiagram.TileMap.reorient_reorient ..)

lemma Geometry.ExoticSphere.HorizontalDescent.TileDiagram.translate_iso (hm : M.Segal)
    (χ ψ : Geometry.ExoticSphere.HorizontalDescent.TileDiagram.SlotTurns)
    (x : Geometry.ExoticSphere.HorizontalDescent.TileDiagram.Tile) :
    IsIso ((Geometry.ExoticSphere.HorizontalDescent.TileDiagram.translate hm χ ψ).app
        (Geometry.ExoticSphere.HorizontalDescent.TileDiagram.all_admissible χ x)) :=
  ⟨_, Geometry.ExoticSphere.HorizontalDescent.TileDiagram.translate_inverse ..,
      Geometry.ExoticSphere.HorizontalDescent.TileDiagram.translate_inverse ..⟩

lemma Geometry.ExoticSphere.HorizontalDescent.TileDiagram.translate_vertexInclusion (hm : M.Segal)
    (χ ψ : Geometry.ExoticSphere.HorizontalDescent.TileDiagram.SlotTurns) (k : i ∈ x.vertices) :
    (Geometry.ExoticSphere.HorizontalDescent.TileDiagram.Evaluation.of hm χ).vertexInclusion
      (Geometry.ExoticSphere.HorizontalDescent.TileDiagram.all_admissible χ x) k ≫
      (Geometry.ExoticSphere.HorizontalDescent.TileDiagram.translate hm χ ψ).app
        (Geometry.ExoticSphere.HorizontalDescent.TileDiagram.all_admissible χ x) =
      (Geometry.ExoticSphere.HorizontalDescent.TileDiagram.Evaluation.of hm ψ).vertexInclusion
        (Geometry.ExoticSphere.HorizontalDescent.TileDiagram.all_admissible ψ x) k := by
  unfold Geometry.ExoticSphere.HorizontalDescent.TileDiagram.Evaluation.vertexInclusion
    CategoryTheory.HorizontalBar.ContextEmbedding.send
  dsimp only [Geometry.ExoticSphere.HorizontalDescent.TileDiagram.translate]
  erw [M.totalMap_comp]
  apply SplitDiagram.totalMap_congr
  exact (Geometry.ExoticSphere.HorizontalDescent.TileDiagram.TileMap.id x).vertexImage
    (.signed x χ ψ) k

abbrev Geometry.ExoticSphere.HorizontalDescent.TileDiagram.includeColors (σ : Bool) (v : Set Seam) :
    VertexColor σ v → SignedColor :=
  VertexColor.lift (by cases σ <;> decide) (Set.subset_univ _)

abbrev Geometry.ExoticSphere.HorizontalDescent.TileDiagram.colorEmbedding (σ : Bool)
    (v : Set Seam) :
    ChangeOfColors (Geometry.ExoticSphere.HorizontalDescent.TileDiagram.includeColors σ v) :=
  VertexColor.changeOfColors ..

abbrev Geometry.ExoticSphere.HorizontalDescent.TileDiagram.restrictDiagram (σ : Bool) (v : Set Seam)
    (M : SplitDiagram (TermContext SignedColor) CategoryTheory.BigradedDG.Morita.DGAlgebra) :
    SplitDiagram (TermContext (VertexColor σ v)) CategoryTheory.BigradedDG.Morita.DGAlgebra :=
  (Geometry.ExoticSphere.HorizontalDescent.TileDiagram.colorEmbedding σ
      v).rename.preservesSlots.toPreservesCuts.pullObj M

def Geometry.ExoticSphere.HorizontalDescent.TileDiagram.restrictEvaluation (σ : Bool) (v : Set Seam)
    (hm : M.Segal) (χ : Geometry.ExoticSphere.HorizontalDescent.TileDiagram.SlotTurns) :
    Evaluation :=
  .of (X := Geometry.ExoticSphere.HorizontalDescent.TileDiagram.restrictDiagram σ v M) (hm.pull _) χ

def Geometry.ExoticSphere.HorizontalDescent.TileDiagram.includeContext (σ : Bool)
    (h : x.vertices ⊆ v) :
    CategoryTheory.HorizontalBar.ContextEmbedding ((x.context σ h).post
        (Geometry.ExoticSphere.HorizontalDescent.TileDiagram.includeColors σ v))
      x.signedContext where
  atCell := id
  injective := Function.injective_id
  preservesColor := by intro i; cases i <;> rfl

lemma Geometry.ExoticSphere.HorizontalDescent.TileDiagram.TileMap.includeContext_relabel
    {χ : Geometry.ExoticSphere.HorizontalDescent.TileDiagram.SlotTurns}
    {y : Geometry.ExoticSphere.HorizontalDescent.TileDiagram.Tile}
    (f : Geometry.ExoticSphere.HorizontalDescent.TileDiagram.TileMap x y)
    (h : Geometry.ExoticSphere.HorizontalDescent.TileDiagram.Admissible χ σ v y) :
    CategoryTheory.HorizontalBar.ContextEmbedding.Relabel
      (Geometry.ExoticSphere.HorizontalDescent.TileDiagram.includeContext σ
        (f.vertices_mono.trans h.vertices_sub))
      (Geometry.ExoticSphere.HorizontalDescent.TileDiagram.includeContext σ h.vertices_sub)
      ((Geometry.ExoticSphere.HorizontalDescent.TileDiagram.colorEmbedding σ v).arrow
          (f.contextMap (.same h)))
      (f.contextMap (.same (Geometry.ExoticSphere.HorizontalDescent.TileDiagram.all_admissible χ
              y))) where
  root a := by
    rw [show (Geometry.ExoticSphere.HorizontalDescent.TileDiagram.includeContext σ
          (f.vertices_mono.trans h.vertices_sub)).atCell = _root_.id from rfl, Option.map_id]
    cases a <;> rfl
  inputs a s := by
    rw [show (Geometry.ExoticSphere.HorizontalDescent.TileDiagram.includeContext σ
          (f.vertices_mono.trans h.vertices_sub)).mapMarkedCell = _root_.id from rfl, List.map_id]
    cases a <;> rfl

def Geometry.ExoticSphere.HorizontalDescent.TileDiagram.inclusionMap (σ : Bool) (v : Set Seam)
    (hm : M.Segal) (χ : Geometry.ExoticSphere.HorizontalDescent.TileDiagram.SlotTurns) :
    Geometry.ExoticSphere.HorizontalDescent.TileDiagram.EvaluationMap
      (Geometry.ExoticSphere.HorizontalDescent.TileDiagram.restrictEvaluation σ v hm χ)
      (.of hm χ) where
  admissible _ := Geometry.ExoticSphere.HorizontalDescent.TileDiagram.all_admissible χ _
  app h := (Geometry.ExoticSphere.HorizontalDescent.TileDiagram.includeContext σ h.vertices_sub).send M
  run {x y} f h := by
    let e := f.includeContext_relabel h
    have w := e.send_square M
      (((Geometry.ExoticSphere.HorizontalDescent.TileDiagram.colorEmbedding σ v).total_arrow _).mpr (f.total (.same h)))
      (f.total (.same (Geometry.ExoticSphere.HorizontalDescent.TileDiagram.all_admissible χ y)))
    rw [SplitDiagram.totalMap_recast] at w
    exact w.symm
  splitMap {x y z d} p h := by
    erw [Geometry.ExoticSphere.HorizontalDescent.TileDiagram.Evaluation.splitMap,
        Geometry.ExoticSphere.HorizontalDescent.TileDiagram.Evaluation.splitMap,
      (p.contextPartition σ h.vertices_sub).post_splitMap (Geometry.ExoticSphere.HorizontalDescent.TileDiagram.colorEmbedding σ v) M]
    exact CategoryTheory.HorizontalBar.ContextPartition.natural_send _ _ _ _ _ _ rfl rfl

lemma Geometry.ExoticSphere.HorizontalDescent.TileDiagram.inclusionMap_iso (hm : M.Segal)
    (χ : Geometry.ExoticSphere.HorizontalDescent.TileDiagram.SlotTurns)
    (h : Geometry.ExoticSphere.HorizontalDescent.TileDiagram.Admissible χ σ v x) :
    IsIso ((Geometry.ExoticSphere.HorizontalDescent.TileDiagram.inclusionMap σ v hm χ).app h) :=
  (Geometry.ExoticSphere.HorizontalDescent.TileDiagram.includeContext σ h.vertices_sub).send_iso M
    Function.surjective_id

attribute [local instance] asGrammar

lemma CategoryTheory.HorizontalBar.ContextEmbedding.send_post {C D : Type} [LinearGrammar C]
    [LinearGrammar D]
    {p : C → D} (r : ChangeOfColors p) {x y : ContextPresentation C}
      (i : CategoryTheory.HorizontalBar.ContextEmbedding x y)
    (Y : SplitDiagram (TermContext D) CategoryTheory.BigradedDG.Morita.DGAlgebra) :
    i.send (r.rename.preservesSlots.toPreservesCuts.pullObj Y) = (i.post p).send Y := by
  rw [CategoryTheory.HorizontalBar.ContextEmbedding.send,
      CategoryTheory.HorizontalBar.ContextEmbedding.send, ← Y.totalMap_recast r]
  exact Y.totalMap_congr _ _ _ _ (i.insert_post r)

lemma Geometry.ExoticSphere.HorizontalDescent.TileDiagram.inclusionMap_vertexInclusion
    (hm : M.Segal) (χ : Geometry.ExoticSphere.HorizontalDescent.TileDiagram.SlotTurns)
    (h : Geometry.ExoticSphere.HorizontalDescent.TileDiagram.Admissible χ σ v x)
    (k : i ∈ x.vertices) :
    (Geometry.ExoticSphere.HorizontalDescent.TileDiagram.restrictEvaluation σ v hm
        χ).vertexInclusion h k ≫ (Geometry.ExoticSphere.HorizontalDescent.TileDiagram.inclusionMap σ
        v hm χ).app h =
      (Geometry.ExoticSphere.HorizontalDescent.TileDiagram.Evaluation.of hm χ).vertexInclusion
        (Geometry.ExoticSphere.HorizontalDescent.TileDiagram.all_admissible χ x) k := by
  unfold Geometry.ExoticSphere.HorizontalDescent.TileDiagram.Evaluation.vertexInclusion
  dsimp only [Geometry.ExoticSphere.HorizontalDescent.TileDiagram.inclusionMap]
  erw [(x.vertexEmbedding σ h.vertices_sub k).send_post
      (Geometry.ExoticSphere.HorizontalDescent.TileDiagram.colorEmbedding σ v) M,
      CategoryTheory.HorizontalBar.ContextEmbedding.send_seq]
  rfl

lemma Geometry.ExoticSphere.HorizontalDescent.TileDiagram.inclusionMap_rowInclusion (hm : M.Segal)
    (χ : Geometry.ExoticSphere.HorizontalDescent.TileDiagram.SlotTurns)
    (h : Geometry.ExoticSphere.HorizontalDescent.TileDiagram.Admissible χ σ v x)
    (s : Slot) (n : ℕ) (k : n < x.width s) :
    (Geometry.ExoticSphere.HorizontalDescent.TileDiagram.restrictEvaluation σ v hm χ).rowInclusion h
      s n k ≫ (Geometry.ExoticSphere.HorizontalDescent.TileDiagram.inclusionMap σ v hm χ).app h =
      (Geometry.ExoticSphere.HorizontalDescent.TileDiagram.Evaluation.of hm χ).rowInclusion
        (Geometry.ExoticSphere.HorizontalDescent.TileDiagram.all_admissible χ x) s n k := by
  unfold Geometry.ExoticSphere.HorizontalDescent.TileDiagram.Evaluation.rowInclusion
  dsimp only [Geometry.ExoticSphere.HorizontalDescent.TileDiagram.inclusionMap]
  erw [(x.rowEmbedding σ h.vertices_sub s n k).send_post
      (Geometry.ExoticSphere.HorizontalDescent.TileDiagram.colorEmbedding σ v) M,
      CategoryTheory.HorizontalBar.ContextEmbedding.send_seq]
  rfl

end

end OAI

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace HorizontalDescent.TileDiagram
open _root_.CategoryTheory SlotAction Incidence Manifold.TorusGluing
open OAI.CategoryTheory.DG hiding HasSlots.Slot Seam
open BigradedTrace

section

variable {C : Type} [LinearGrammar C]

attribute [local instance] asGrammar

lemma total_decode (x y : ContextPresentation C) {f : x.ctx ⟶ y.ctx} (hf : Active f) :
    Inputs.Total (x.decode y f) := by rwa [← x.active_contextMap y,x.contextMap_decode]

lemma run_decoded (X : SplitDiagram (TermContext C) CategoryTheory.BigradedDG.Morita.DGAlgebra)
    (x y : ContextPresentation C) {f : x.ctx ⟶ y.ctx} (hf : Active f) :
    X.totalMap x y (total_decode x y hf) = X.map hf := by
  unfold SplitDiagram.totalMap
  simp only [ContextPresentation.contextMap_decode]

def contextEmbedding (x : ContextPresentation C) :
    CategoryTheory.HorizontalBar.ContextEmbedding (.ofCtx x.ctx) x :=
  ⟨_, x.key.symm.injective, x.read⟩

def positionEmbedding (x : ContextPresentation C) :
    CategoryTheory.HorizontalBar.ContextEmbedding x (.ofCtx x.ctx) :=
  ⟨_, x.key.injective, x.spell⟩

end

variable {σ : Bool} {v : Set Seam}

section
variable (x y : ContextPresentation (VertexColor σ v)) (f : x.ctx ⟶ y.ctx)

lemma decode_root (i) :
    ((x.decode y f).term i).vertexInput = (f.term (y.key i)).vertexInput.map x.key.symm := by
  let g :
      (ContextPresentation.ofCtx x.ctx).toInputs ⟶ (ContextPresentation.ofCtx y.ctx).toInputs :=
        asInputs f
  change (((contextEmbedding x).select ≫ g ≫ (positionEmbedding y).select).term i).vertexInput = _
  rw [CategoryTheory.HorizontalBar.ContextEmbedding.root_select_comp,
      CategoryTheory.HorizontalBar.ContextEmbedding.root_comp_select]
  rfl

lemma decode_inputs (i s) :
    ((x.decode y f).term i).bandWord s =
      ((f.term (y.key i)).bandWord s).map (fun p => (x.key.symm p.1, p.2)) := by
  let g :
      (ContextPresentation.ofCtx x.ctx).toInputs ⟶ (ContextPresentation.ofCtx y.ctx).toInputs :=
        asInputs f
  change (((contextEmbedding x).select ≫ g ≫ (positionEmbedding y).select).term i).bandWord s = _
  rw [CategoryTheory.HorizontalBar.ContextEmbedding.inputs_select_comp,
      CategoryTheory.HorizontalBar.ContextEmbedding.inputs_comp_select]
  rfl

end

abbrev bandContext : ContextPresentation (VertexColor σ v) := .atom .band

lemma slot_mem (b : VertexColor σ v) (s : Slot) (hs : s ∈ b.slots)
    (t : TorusMatrix) (ht : σ = false → t = 1) :
    ((), t) ∈ ((bandContext.decode (.atom b) (slotOperation σ v b s hs t ht)).term ()).bandWord
      s := by
  rw [decode_inputs, List.mem_map]
  refine ⟨(⟨0, Nat.zero_lt_succ _⟩, t), ?_, rfl⟩
  change _ ∈ if s = s then _ else []
  rw [ite_eq_left rfl]
  exact List.mem_singleton.mpr rfl

variable {i : Seam}

def turnAction (X : SplitDiagram (TermContext (VertexColor σ v))
      CategoryTheory.BigradedDG.Morita.DGAlgebra) (t : TorusMatrix) (ht : σ = false → t = 1) :
    X.obj bandContext.ctx ⟶ X.obj bandContext.ctx :=
  X.map (slotOperation_active .band 0 rfl t ht)

lemma turnAction_one (X : SplitDiagram (TermContext (VertexColor σ v))
      CategoryTheory.BigradedDG.Morita.DGAlgebra) :
    turnAction X 1 (fun _ => rfl) = 𝟙 _ := by
  rw [turnAction, ← run_decoded X bandContext bandContext, ← X.totalMap_id bandContext]
  refine X.totalMap_congr bandContext bandContext _ _
    (CategoryTheory.HorizontalBar.ContextEmbedding.eqOfFullTerm_inputs (x := bandContext)
      (y := bandContext)
    _ _ () 0 () 1 (slot_mem ..) ?_)
  rw [Inputs.term_id, VertexOperation.var_eq', VertexOperation.bandWord_var, ite_eq_left ⟨rfl, rfl⟩]
  exact List.mem_singleton.mpr rfl

section

variable {x y z : ContextPresentation (VertexColor σ v)}

lemma bandContext_mem_comp (f : (@bandContext σ v).toInputs ⟶ bandContext.toInputs)
    (g : bandContext.toInputs ⟶ y.toInputs)
    {a s t u} (h : ((), u) ∈ (g.term a).bandWord s)
    (k : ((), t) ∈ (f.term ()).bandWord 0) :
    ((), u*t) ∈ ((f ≫ g).term a).bandWord s := by
  rw [Inputs.term_comp, VertexOperation.sub_eq', VertexOperation.bandWord_sub, List.mem_append,
      mem_relabel]
  exact Or.inr ⟨_, _, h, _, k, rfl⟩

lemma bandContext_run_leg (X : SplitDiagram (TermContext (VertexColor σ v))
      CategoryTheory.BigradedDG.Morita.DGAlgebra)
    (p : CategoryTheory.HorizontalBar.ContextEmbedding bandContext x) {f : x.toInputs ⟶ y.toInputs}
      (tf : Inputs.Total f)
    (hi : i ∈ v) (l : IncidentSlots i)
    (j : CategoryTheory.HorizontalBar.ContextEmbedding (.atom (.vertex i hi)) y)
    (t : TorusMatrix) (ht : σ = false → t = 1)
    (e : (p.atCell (), t) ∈ (f.term (j.atCell ())).bandWord l.val) :
    p.send X ≫ X.totalMap x y tf =
      turnAction X t ht ≫ X.map (leg_active σ v i hi l) ≫ j.send X := by
  rw [turnAction, ← run_decoded X bandContext bandContext,
    ← run_decoded X bandContext (ContextPresentation.atom (.vertex i hi)),
    CategoryTheory.HorizontalBar.ContextEmbedding.send, CategoryTheory.HorizontalBar.ContextEmbedding.send, X.totalMap_comp, ← Category.assoc, X.totalMap_comp, X.totalMap_comp]
  refine X.totalMap_congr bandContext y _ _
    (CategoryTheory.HorizontalBar.ContextEmbedding.eqOfFullTerm_inputs (x := bandContext) (y := y)
    _ _ _ _ _ _ (p.carry_inputs (z := y) f e) ?_)
  rw [CategoryTheory.HorizontalBar.ContextEmbedding.inputs_comp_insert]
  have q := bandContext_mem_comp (y := ContextPresentation.atom (.vertex i hi)) _ _
    (slot_mem (.vertex i hi) l.val l.property 1 (fun _ => rfl))
    (slot_mem .band 0 rfl t ht)
  rw [TorusMatrix.left_one] at q
  exact q

lemma bandContext_run_turnAction (X : SplitDiagram (TermContext (VertexColor σ v))
      CategoryTheory.BigradedDG.Morita.DGAlgebra)
    (p : CategoryTheory.HorizontalBar.ContextEmbedding bandContext x) {f : x.toInputs ⟶ y.toInputs}
      (tf : Inputs.Total f)
    (j : CategoryTheory.HorizontalBar.ContextEmbedding bandContext y)
    (t : TorusMatrix) (ht : σ = false → t = 1)
    (e : (p.atCell (), t) ∈ (f.term (j.atCell ())).bandWord 0) :
    p.send X ≫ X.totalMap x y tf = turnAction X t ht ≫ j.send X := by
  rw [turnAction, ← run_decoded X bandContext bandContext,
      CategoryTheory.HorizontalBar.ContextEmbedding.send,
      CategoryTheory.HorizontalBar.ContextEmbedding.send,
    X.totalMap_comp, X.totalMap_comp]
  refine X.totalMap_congr bandContext y _ _
    (CategoryTheory.HorizontalBar.ContextEmbedding.eqOfFullTerm_inputs (x := bandContext) (y := y)
    _ _ _ _ _ _ (p.carry_inputs (z := y) f e) ?_)
  rw [CategoryTheory.HorizontalBar.ContextEmbedding.inputs_comp_insert]
  exact slot_mem ..

end

variable {x y : Tile} {χ ψ : SlotTurns}

lemma TileMap.mem_rowInputs (f : TileMap x y) (b : TileMap.CompatibleTurns σ v y χ ψ)
    {s : Slot} {n m : ℕ}
    (hx : n < x.width s) (hy : m < y.width s)
    (h₁ : f.rowMap s m ≤ n) (h₂ : n < f.rowMap s (m+1)) :
    (Cell.row s n hx, ψ.turn s * χ.turn s) ∈
      ((f.contextMap b).term (.row s m hy)).bandWord 0 := by
  rw [inputs_row, ite_eq_left rfl, rowWord]
  exact Tile.mem_tint_rowWord.mpr ⟨n, hx, h₁, h₂, rfl, rfl⟩

namespace Evaluation

variable (E : Evaluation)

lemma incidentTurn_mul_eq_one {s : Slot} (h : E.Admissible y)
    (hi : i ∈ y.vertices) (l : Incident i s) (u : E.sign = false) :
    bridge i s * E.slotTurns.turn s = 1 := by
  rw [← (h hi).2 u _ l, E.slotTurns.square]

lemma map_rowInclusion_at_endpoint (f : TileMap x y) (h : E.Admissible y) (hi : i ∈ y.vertices)
    {s : Slot} {n : ℕ} (hx : n < x.width s) (w : f.MapsToEndpoint i s n) :
    E.rowInclusion (h.sub f.vertices_mono) s n hx ≫ E.run f h =
      turnAction E.diagram (bridge i s * E.slotTurns.turn s)
        (E.incidentTurn_mul_eq_one h hi w.inc) ≫
        E.diagram.map (leg_active _ _ i (h.vertices_sub hi) ⟨s, w.inc⟩) ≫
          E.vertexInclusion h hi := by
  apply bandContext_run_leg
  exact f.mem_leg.mpr ⟨n, hx, w, rfl, rfl⟩

lemma map_rowInclusion_interior (f : TileMap x y) (h : E.Admissible y) {s : Slot} {n m : ℕ}
    (hx : n < x.width s) (hy : m < y.width s)
    (h₁ : f.rowMap s m ≤ n) (h₂ : n < f.rowMap s (m+1)) :
    E.rowInclusion (h.sub f.vertices_mono) s n hx ≫ E.run f h = E.rowInclusion h s m hy := by
  have k := f.mem_rowInputs (.same h) hx hy h₁ h₂
  rw [E.slotTurns.square] at k
  refine Eq.trans (bandContext_run_turnAction E.diagram _ _
      (y.rowEmbedding E.sign h.vertices_sub s m hy)
    1 (fun _ => rfl) k) ?_
  rw [turnAction_one, Category.id_comp]
  rfl

end Evaluation

lemma translate_rowInclusion {M : SplitDiagram (TermContext SignedColor)
      CategoryTheory.BigradedDG.Morita.DGAlgebra}
    (hm : M.Segal) (χ ψ : SlotTurns) (s : Slot) (n : ℕ) (k : n < x.width s) :
    (Evaluation.of hm χ).rowInclusion (all_admissible χ x) s n k ≫
      (translate hm χ ψ).app (all_admissible χ x) =
      turnAction M (ψ.turn s * χ.turn s) (by simp) ≫
        (Evaluation.of hm ψ).rowInclusion (all_admissible ψ x) s n k := by
  apply bandContext_run_turnAction M _ (TileMap.total_reorient _ _ _)
  exact (TileMap.id x).mem_rowInputs (.signed x χ ψ) k k (min_le_right ..)
    (lt_min k (Nat.lt_succ_self n))

end HorizontalDescent.TileDiagram

end

end OAI.Geometry.ExoticSphere

namespace OAI

noncomputable section

open OAI.Geometry.ExoticSphere.Incidence _root_.CategoryTheory MonoidalCategory
open OAI.CategoryTheory.DG hiding HasSlots.Slot Seam

section

open OAI.Geometry.ExoticSphere.SlotAction
variable {C : Type} [LinearGrammar C]
attribute [local instance] asGrammar

@[reassoc] lemma CategoryTheory.HorizontalBar.ContextPartition.left_comp_split
    {x y z : ContextPresentation C} (p : CategoryTheory.HorizontalBar.ContextPartition x y z)
    (X : SplitDiagram (TermContext C) CategoryTheory.BigradedDG.Morita.DGAlgebra) :
    p.left.send X ≫ p.splitMap X = CategoryTheory.HorizontalBar.inLeft _ _ := by
  rw [CategoryTheory.HorizontalBar.ContextPartition.send_left,
      CategoryTheory.HorizontalBar.InitialUnit.uniq (CategoryTheory.HorizontalBar.contextUnit ..)
      (unitMap _)]
  rfl

@[reassoc] lemma CategoryTheory.HorizontalBar.ContextPartition.right_comp_split
    {x y z : ContextPresentation C} (p : CategoryTheory.HorizontalBar.ContextPartition x y z)
    (X : SplitDiagram (TermContext C) CategoryTheory.BigradedDG.Morita.DGAlgebra) :
    p.right.send X ≫ p.splitMap X = CategoryTheory.HorizontalBar.inRight _ _ := by
  rw [CategoryTheory.HorizontalBar.ContextPartition.send_right,
      CategoryTheory.HorizontalBar.InitialUnit.uniq (CategoryTheory.HorizontalBar.contextUnit ..)
      (unitMap _)]
  rfl

end

variable {x y z : Geometry.ExoticSphere.HorizontalDescent.TileDiagram.Tile} {d : Bool} {i : Seam}

namespace Geometry.ExoticSphere.HorizontalDescent.TileDiagram.Evaluation

variable (E : Evaluation)

@[reassoc] lemma left_comp_split (p : TileSplit d x y z) (h : E.Admissible x) :
    E.run p.includeLeft h ≫ E.splitMap p h = CategoryTheory.HorizontalBar.inLeft _ _ := by
  rw [E.run_includeLeft]
  exact CategoryTheory.HorizontalBar.ContextPartition.left_comp_split ..

@[reassoc] lemma right_comp_split (p : TileSplit d x y z) (h : E.Admissible x) :
    E.run p.includeRight h ≫ E.splitMap p h = CategoryTheory.HorizontalBar.inRight _ _ := by
  rw [E.run_includeRight]
  exact CategoryTheory.HorizontalBar.ContextPartition.right_comp_split ..

@[reassoc] lemma vertexInclusion_left (p : TileSplit d x y z) (h : E.Admissible x)
    (k : i ∈ y.vertices) :
    E.vertexInclusion h (p.left_vertices_sub k) ≫ E.splitMap p h = E.vertexInclusion
      (h.sub p.left_vertices_sub) k ≫ CategoryTheory.HorizontalBar.inLeft _ _ := by
  rw [← E.vertexInclusion_run p.includeLeft h k, Category.assoc, E.left_comp_split]

@[reassoc] lemma vertexInclusion_right (p : TileSplit d x y z) (h : E.Admissible x)
    (k : i ∈ z.vertices) :
    E.vertexInclusion h (p.right_vertices_sub k) ≫ E.splitMap p h = E.vertexInclusion
      (h.sub p.right_vertices_sub) k ≫ CategoryTheory.HorizontalBar.inRight _ _ := by
  rw [← E.vertexInclusion_run p.includeRight h k, Category.assoc, E.right_comp_split]

lemma rowInclusion_includeLeft (p : TileSplit d x y z) (h : E.Admissible x)
    {s : Slot} {n m : ℕ} (e : offset d (z.width s) + n = m)
    (k : n < y.width s) (l : m < x.width s) :
    E.rowInclusion (h.sub p.left_vertices_sub) s n k ≫ E.run p.includeLeft h =
      E.rowInclusion h s m l := by
  apply E.map_rowInclusion_interior <;> dsimp only [TileSplit.includeLeft, RowMap.restrictInterval] <;> omega

lemma rowInclusion_includeRight (p : TileSplit d x y z) (h : E.Admissible x)
    {s : Slot} {n m : ℕ} (e : offset (!d) (y.width s) + n = m)
    (k : n < z.width s) (l : m < x.width s) :
    E.rowInclusion (h.sub p.right_vertices_sub) s n k ≫ E.run p.includeRight h =
      E.rowInclusion h s m l :=
  E.rowInclusion_includeLeft p.flip h e k l

@[reassoc] lemma rowInclusion_left (p : TileSplit d x y z) (h : E.Admissible x)
    {s : Slot} {n m : ℕ} (e : offset d (z.width s) + n = m)
    (k : n < y.width s) (l : m < x.width s) :
    E.rowInclusion h s m l ≫ E.splitMap p h =
      E.rowInclusion (h.sub p.left_vertices_sub) s n k ≫ CategoryTheory.HorizontalBar.inLeft _
        _ := by
  rw [← E.rowInclusion_includeLeft p h e k l, Category.assoc, E.left_comp_split]

@[reassoc] lemma rowInclusion_right (p : TileSplit d x y z) (h : E.Admissible x)
    {s : Slot} {n m : ℕ} (e : offset (!d) (y.width s) + n = m)
    (k : n < z.width s) (l : m < x.width s) :
    E.rowInclusion h s m l ≫ E.splitMap p h =
      E.rowInclusion (h.sub p.right_vertices_sub) s n k ≫ CategoryTheory.HorizontalBar.inRight _
        _ := by
  rw [← E.rowInclusion_includeRight p h e k l, Category.assoc, E.right_comp_split]

end Geometry.ExoticSphere.HorizontalDescent.TileDiagram.Evaluation

lemma Geometry.ExoticSphere.HorizontalDescent.TileDiagram.Tile.ext (c : x.vertices = y.vertices)
    (w : ∀ s, x.width s = y.width s) :
    x = y := by
  cases x; cases y; exact congr( Geometry.ExoticSphere.HorizontalDescent.TileDiagram.Tile.mk $c $(funext w) )

end

end OAI
