import OAI.CategoryTheory.HorizontalBar.ContextInclusions
import OAI.Geometry.ExoticSphere.HorizontalDescent.TileEvaluation

/-!
The inclusion of a vertex commutes with tile maps. A vertex or row inclusion
is invertible when the tile consists of that cell alone.
-/

namespace OAI

noncomputable section

set_option genInjectivity false

open _root_.CategoryTheory OAI.Geometry.ExoticSphere.SlotAction OAI.Geometry.ExoticSphere.Incidence
  OAI.Geometry.Manifold.TorusGluing
open OAI.CategoryTheory.DG hiding HasSlots.Slot

variable {x y z : Geometry.ExoticSphere.HorizontalDescent.TileDiagram.Tile} {σ : Bool}
  {v : Set Geometry.ExoticSphere.Incidence.Seam}
  {i : Geometry.ExoticSphere.Incidence.Seam} {χ ψ : Geometry.ExoticSphere.HorizontalDescent.TileDiagram.SlotTurns}

abbrev Geometry.ExoticSphere.HorizontalDescent.TileDiagram.Tile.vertexEmbedding
    (x : Geometry.ExoticSphere.HorizontalDescent.TileDiagram.Tile) (σ : Bool) (h : x.vertices ⊆ v)
    (k : i ∈ x.vertices) :
    CategoryTheory.HorizontalBar.ContextEmbedding (.atom (.vertex i (h k))) (x.context σ h) :=
  .single (x.context σ h) (.site i k)

abbrev Geometry.ExoticSphere.HorizontalDescent.TileDiagram.Tile.rowEmbedding
    (x : Geometry.ExoticSphere.HorizontalDescent.TileDiagram.Tile) (σ : Bool) (h : x.vertices ⊆ v)
    (s : Slot) (n : ℕ)
    (k : n < x.width s) : CategoryTheory.HorizontalBar.ContextEmbedding (.atom .band)
      (x.context σ h) :=
  .single (x.context σ h) (.row s n k)

lemma Geometry.ExoticSphere.HorizontalDescent.TileDiagram.TileMap.vertexImage
    (f : Geometry.ExoticSphere.HorizontalDescent.TileDiagram.TileMap x y)
    (b : Geometry.ExoticSphere.HorizontalDescent.TileDiagram.TileMap.CompatibleTurns σ v y χ ψ)
    (k : i ∈ x.vertices) :
    (x.vertexEmbedding σ (b.src f).vertices_sub k).insert ≫ f.contextMap b =
      (y.vertexEmbedding σ b.fit.vertices_sub (f.vertices_mono k)).insert := by
  refine CategoryTheory.HorizontalBar.ContextEmbedding.eqOfFullTerm_root
    (y := y.context σ b.fit.vertices_sub)
    (x := ContextPresentation.atom (.vertex i _)) _ _ (.site i (f.vertices_mono k)) () ?_ ?_
  · apply CategoryTheory.HorizontalBar.ContextEmbedding.carry_root
      (z := y.context σ b.fit.vertices_sub)
    rw [Geometry.ExoticSphere.HorizontalDescent.TileDiagram.TileMap.root_site,
        Geometry.ExoticSphere.HorizontalDescent.TileDiagram.Tile.root, dite_eq_left k]
    rfl
  · exact CategoryTheory.HorizontalBar.ContextEmbedding.insert_root (y.vertexEmbedding σ b.fit.vertices_sub (f.vertices_mono k)) () (by intro e; cases e)

namespace Geometry.ExoticSphere.HorizontalDescent.TileDiagram.Evaluation

variable (E : Evaluation)

def vertexInclusion (h : E.Admissible x) (k : i ∈ x.vertices) :
    E.diagram.obj (ContextPresentation.atom (.vertex i (h.vertices_sub k))).ctx ⟶
      E.panelValue x h :=
  (x.vertexEmbedding _ h.vertices_sub k).send E.diagram

def rowInclusion (h : E.Admissible x) (s : Slot) (n : ℕ) (k : n < x.width s) :
    E.diagram.obj (ContextPresentation.atom .band).ctx ⟶ E.panelValue x h :=
  (x.rowEmbedding _ h.vertices_sub s n k).send E.diagram

lemma vertexInclusion_run (f : TileMap x y) (h : E.Admissible y) (k : i ∈ x.vertices) :
    E.vertexInclusion (h.sub f.vertices_mono) k ≫ E.run f h =
      E.vertexInclusion h (f.vertices_mono k) := by
  unfold vertexInclusion run CategoryTheory.HorizontalBar.ContextEmbedding.send
  erw [E.diagram.totalMap_comp]
  apply SplitDiagram.totalMap_congr
  exact f.vertexImage (.same h) k

lemma vertexInclusion_iso (h : E.Admissible x) (k : i ∈ x.vertices)
    (one : x.vertices = {i}) (narrow : ∀ s, x.width s = 0) :
    IsIso (E.vertexInclusion h k) := by
  apply CategoryTheory.HorizontalBar.ContextEmbedding.send_iso
  rintro (⟨j,jx⟩|⟨s,n,nx⟩)
  · have q : j = i := by rw [one] at jx; exact jx
    subst j
    exact ⟨(), rfl⟩
  · exfalso; rw [narrow] at nx; omega

lemma rowInclusion_iso (h : E.Admissible x) (s : Slot)
    (core : x.vertices = ∅) (one : x.width s = 1)
    (narrow : ∀ t, t ≠ s → x.width t = 0) :
    IsIso (E.rowInclusion h s 0 (by omega)) := by
  apply CategoryTheory.HorizontalBar.ContextEmbedding.send_iso
  rintro (⟨j,jx⟩|⟨t,n,nx⟩)
  · exfalso; rw [core] at jx; exact jx
  · by_cases q : t = s
    · subst t
      have : n = 0 := by omega
      subst n
      exact ⟨(), rfl⟩
    · exfalso; rw [narrow t q] at nx; omega

end Geometry.ExoticSphere.HorizontalDescent.TileDiagram.Evaluation

end

end OAI
