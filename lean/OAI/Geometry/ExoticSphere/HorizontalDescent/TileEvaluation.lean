import OAI.CategoryTheory.HorizontalBar.ContextPartitions
import OAI.Geometry.ExoticSphere.HorizontalDescent.TileMaps

/-!
A Segal diagram assigns algebras to tiles and maps to row substitutions. Splitting a tile induces a
weak equivalence to a tensor product.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false

namespace HorizontalDescent.TileDiagram
open _root_.CategoryTheory MonoidalCategory SlotAction Incidence
open OAI.CategoryTheory.DG hiding HasSlots.Slot

variable {x y z w : Tile} {d e : Bool} {σ : Bool} {v : Set Incidence.Seam}

abbrev Tile.context (x : Tile) (σ : Bool) (h : x.vertices ⊆ v) :=
  ContextPresentation.any (Cell.color σ h)

structure TileEmbedding (x y : Tile) where
  start : Slot → ℕ
  contained : x.vertices ⊆ y.vertices
  fitsWidth (s) : start s + x.width s ≤ y.width s

namespace TileEmbedding

variable (f : TileEmbedding x y)

lemma fitsWidth_lt {s : Slot} {n} (h : n < x.width s) :
    f.start s + n < y.width s :=
  lt_of_lt_of_le (Nat.add_lt_add_left h _) (f.fitsWidth s)

def cell : Cell x → Cell y
  | .site i h => .site i (f.contained h)
  | .row s _ h => .row s _ (f.fitsWidth_lt h)

lemma mono : Function.Injective f.cell := by
  rintro (⟨i,h⟩|⟨s,n,h⟩) (⟨j,k⟩|⟨t,m,k⟩) e
  · cases e; rfl
  · cases e
  · cases e
  · obtain ⟨rfl, p⟩ := Cell.row.inj e
    cases Nat.add_left_cancel p
    rfl

lemma site {i h} : .site i h ∈ Set.range f.cell ↔ i ∈ x.vertices := by
  constructor
  · rintro ⟨(⟨_,k⟩|⟨_,_,_⟩),e⟩ <;> cases e
    exact k
  · exact fun k => ⟨.site i k, rfl⟩

lemma row {s n h} :
    .row s n h ∈ Set.range f.cell ↔
      f.start s ≤ n ∧ n < f.start s + x.width s := by
  constructor
  · rintro ⟨(⟨_,_⟩|⟨_,_,_⟩),e⟩ <;> cases e
    omega
  · intro p
    refine ⟨.row s (n - f.start s) (by omega), ?_⟩
    simp [cell, Nat.add_sub_of_le p.left]

def seq (g : TileEmbedding y z) : TileEmbedding x z where
  start s := g.start s + f.start s
  contained := f.contained.trans g.contained
  fitsWidth s := by
    have := f.fitsWidth s
    have := g.fitsWidth s
    omega

def id (x : Tile) : TileEmbedding x x :=
  ⟨fun _ => 0, le_rfl, by simp⟩

def contextEmbedding (σ : Bool) (k : y.vertices ⊆ v) :
    CategoryTheory.HorizontalBar.ContextEmbedding (x.context σ (f.contained.trans k))
      (y.context σ k) where
  atCell := f.cell
  injective := f.mono
  preservesColor := by intro i; cases i <;> rfl

lemma contextEmbedding_id (σ : Bool) (k : x.vertices ⊆ v) :
    (id x).contextEmbedding σ k = CategoryTheory.HorizontalBar.ContextEmbedding.identity _ := by
  refine CategoryTheory.HorizontalBar.ContextEmbedding.ext ?_
  rintro (⟨_,_⟩|⟨s,n,l⟩)
  · rfl
  · change Cell.row s (0 + n) _ = Cell.row s n _
    simp

lemma contextEmbedding_seq (g : TileEmbedding y z) (σ : Bool) (k : z.vertices ⊆ v) :
    (f.contextEmbedding σ (g.contained.trans k)).seq (g.contextEmbedding σ k) =
      (f.seq g).contextEmbedding σ k := by
  refine CategoryTheory.HorizontalBar.ContextEmbedding.ext ?_
  rintro (⟨_,_⟩|⟨s,n,l⟩)
  · rfl
  · change g.cell (f.cell (.row s n l)) = (f.seq g).cell (.row s n l)
    simp only [seq, cell, Cell.row.injEq]
    exact ⟨trivial, (Nat.add_assoc ..).symm⟩

lemma contextEmbedding_eq (g : TileEmbedding x y) (σ : Bool) (k : y.vertices ⊆ v)
    (e : ∀ s, 0 < x.width s → f.start s = g.start s) :
    f.contextEmbedding σ k = g.contextEmbedding σ k := by
  refine CategoryTheory.HorizontalBar.ContextEmbedding.ext ?_
  rintro (⟨_,_⟩|⟨s,n,l⟩)
  · rfl
  · change f.cell (.row s n l) = g.cell (.row s n l)
    simp [cell, e s (by omega)]

end TileEmbedding

lemma TileMap.contextMap_insert {χ : SlotTurns} (f : TileMap x y) (h : Admissible χ σ v y)
    (p : CategoryTheory.HorizontalBar.ContextEmbedding
        (x.context σ (f.vertices_mono.trans h.vertices_sub)) (y.context σ h.vertices_sub))
    (whole : ∀ s, f.rowMap s 0 = 0 ∧ f.rowMap s (y.width s) = x.width s)
    (site : ∀ i (k : i ∈ x.vertices),
      p.atCell (.site i k) = .site i (f.vertices_mono k))
    (row : ∀ s n (k : n < x.width s), ∃ t, ∃ l : t < y.width s,
      p.atCell (.row s n k) = .row s t l ∧
      f.rowMap s t = n ∧ f.rowMap s (t+1) = n+1) :
    f.contextMap (.same h) = p.insert := by
  apply p.insert_unique
  intro i
  apply VertexOperation.ext
  · change _ = (LinearGrammar.var (x.context σ (f.vertices_mono.trans h.vertices_sub)).toInputs
        i).vertexInput
    cases i with
    | site i k =>
      erw [site]
      exact congrArg VertexOperation.vertexInput (f.site_var (.same h) whole i k)
    | row s n k =>
      obtain ⟨t, l, e, q, r⟩ := row s n k
      erw [e]
      exact congrArg VertexOperation.vertexInput (f.row_var (.same h) k l q r)
  · change _ = (LinearGrammar.var (x.context σ (f.vertices_mono.trans h.vertices_sub)).toInputs
        i).bandWord
    cases i with
    | site i k =>
      erw [site]
      exact congrArg VertexOperation.bandWord (f.site_var (.same h) whole i k)
    | row s n k =>
      obtain ⟨t, l, e, q, r⟩ := row s n k
      erw [e]
      exact congrArg VertexOperation.bandWord (f.row_var (.same h) k l q r)

namespace TileSplit

def leftEmbedding (p : TileSplit d x y z) : TileEmbedding y x :=
  ⟨_, p.left_vertices_sub, p.offset_add_width_le⟩

abbrev rightEmbedding (p : TileSplit d x y z) := p.flip.leftEmbedding

def contextPartition (p : TileSplit d x y z) (σ : Bool) (k : x.vertices ⊆ v) :
    CategoryTheory.HorizontalBar.ContextPartition (x.context σ k)
      (y.context σ (p.left_vertices_sub.trans k)) (z.context σ (p.right_vertices_sub.trans k)) where
  left := p.leftEmbedding.contextEmbedding σ k
  right := p.rightEmbedding.contextEmbedding σ k
  covers := by
    change Set.range p.rightEmbedding.cell = (Set.range p.leftEmbedding.cell)ᶜ
    ext i
    rw [Set.mem_compl_iff]
    cases i with
    | site i h =>
      rw [TileEmbedding.site, TileEmbedding.site]
      rw [← p.vertices] at h
      exact ⟨fun h => Set.disjoint_left.mp p.disj.symm h, h.resolve_left⟩
    | row s n h =>
      rw [TileEmbedding.row, TileEmbedding.row]
      have := p.width s
      cases d <;> dsimp [rightEmbedding, leftEmbedding, offset] <;> omega

lemma leftEmbedding_start (p : TileSplit d x y z) (s) :
    p.leftEmbedding.start s = offset d (z.width s) := rfl

lemma contextMap_includeLeft {χ : SlotTurns} (p : TileSplit d x y z) (h : Admissible χ σ v x) :
    p.includeLeft.contextMap (.same h) = (p.contextPartition σ h.vertices_sub).left.insert := by
  refine p.includeLeft.contextMap_insert h _ ?_ (fun _ _ => rfl) ?_
  · intro s
    have := p.offset_add_width_le s
    dsimp only [includeLeft, RowMap.restrictInterval]; omega
  · intro s n k
    refine ⟨_, p.leftEmbedding.fitsWidth_lt k, rfl, ?_, ?_⟩ <;>
      dsimp only [includeLeft, RowMap.restrictInterval, leftEmbedding] <;> omega

lemma contextMap_includeRight {χ : SlotTurns} (p : TileSplit d x y z) (h : Admissible χ σ v x) :
    p.includeRight.contextMap (.same h) = (p.contextPartition σ h.vertices_sub).right.insert :=
  p.flip.contextMap_includeLeft h

end TileSplit

structure Evaluation where
  sign : Bool
  vertices : Set Incidence.Seam
  slotTurns : SlotTurns
  diagram : SplitDiagram (TermContext (VertexColor sign vertices)) CategoryTheory.BigradedDG.Morita.DGAlgebra
  segal : diagram.Segal

namespace Evaluation

variable (E : Evaluation)

abbrev Admissible (x : Tile) := TileDiagram.Admissible E.slotTurns E.sign E.vertices x

abbrev panel (x : Tile) (h : E.Admissible x) := x.context E.sign h.vertices_sub

def panelValue (x : Tile) (h : E.Admissible x) : CategoryTheory.BigradedDG.Morita.DGAlgebra :=
  E.diagram.obj (E.panel x h).ctx

local notation "ℙ" => panelValue

def run (f : TileMap x y) (h : E.Admissible y) :
    ℙ E x (h.sub f.vertices_mono) ⟶ ℙ E y h :=
  E.diagram.totalMap _ _ (f.total (.same h))

def splitMap (p : TileSplit d x y z) (h : E.Admissible x) :
    ℙ E x h ⟶ ℙ E y (h.sub p.left_vertices_sub) ⊗ ℙ E z (h.sub p.right_vertices_sub) :=
  (p.contextPartition E.sign h.vertices_sub).splitMap E.diagram

lemma splitMap_weakEq (p : TileSplit d x y z) (h : E.Admissible x) :
    WeakEq (E.splitMap p h) :=
  (p.contextPartition E.sign h.vertices_sub).weakEq E.diagram E.segal

lemma run_id (h : E.Admissible x) :
    E.run (.id x) h = 𝟙 _ := by
  exact (E.diagram.totalMap_congr _ _ _ (.id _) (TileMap.contextMap_id h)).trans
    (E.diagram.totalMap_id _)

lemma run_seq (f : TileMap x y) (g : TileMap y z) (h : E.Admissible z) :
    E.run f (h.sub g.vertices_mono) ≫ E.run g h = E.run (f.seq g) h :=
  (E.diagram.totalMap_comp _ _ _ _ _).trans
    (E.diagram.totalMap_congr _ _ _ _ (f.contextMap_seq _ g _))

lemma run_congr {f g : TileMap x y} (h : E.Admissible y)
    (e : ∀ s, f.rowMap s = g.rowMap s) :
    E.run f h = E.run g h := by cases TileMap.ext e; rfl

variable {a b c i j k : Tile}

lemma splitMap_natural
    (p : TileSplit d x a b) (q : TileSplit d y i j) (h : E.Admissible y)
    (f : TileMap x y) (l : TileMap a i) (r : TileMap b j)
    (t : RespectsSplit d f l r) :
    E.run f h ≫ E.splitMap q h =
      E.splitMap p (h.sub f.vertices_mono) ≫
        (E.run l (h.sub q.left_vertices_sub) ⊗ₘ E.run r (h.sub q.right_vertices_sub)) := by
  apply CategoryTheory.HorizontalBar.ContextPartition.natural
  · rw [← p.contextMap_includeLeft (h.sub f.vertices_mono), ← q.contextMap_includeLeft h,
      TileMap.contextMap_seq, TileMap.contextMap_seq, t.left p q]
  · rw [← p.contextMap_includeRight (h.sub f.vertices_mono), ← q.contextMap_includeRight h,
      TileMap.contextMap_seq, TileMap.contextMap_seq, t.right p q]

lemma run_includeLeft (p : TileSplit d x a b) (h : E.Admissible x) :
    E.run p.includeLeft h = (p.contextPartition E.sign h.vertices_sub).left.send E.diagram :=
  E.diagram.totalMap_congr _ _ _ _ (p.contextMap_includeLeft h)

lemma run_includeRight (p : TileSplit d x a b) (h : E.Admissible x) :
    E.run p.includeRight h = (p.contextPartition E.sign h.vertices_sub).right.send E.diagram :=
  E.diagram.totalMap_congr _ _ _ _ (p.contextMap_includeRight h)

lemma splitMap_flip (p : TileSplit d x y z) (h : E.Admissible x) :
    E.splitMap p.flip h = E.splitMap p h ≫ (β_ _ _).hom := by

  cases d <;> exact (p.contextPartition E.sign h.vertices_sub).splitMap_flip E.diagram

end Evaluation

structure EmptyTile (x : Tile) : Prop where
  noVertices : x.vertices = ∅
  width_zero (s) : x.width s = 0

lemma EmptyTile.empty (t : EmptyTile x) : IsEmpty (Cell x) := by
  constructor
  rintro (⟨_,h⟩|⟨_,_,h⟩)
  · rw [t.noVertices] at h
    exact h
  · rw [t.width_zero] at h; omega

lemma EmptyTile.context (t : EmptyTile x) (σ : Bool) (h : x.vertices ⊆ v) :
    IsEmpty (OAI.CategoryTheory.DG.HasSlots.Slot (x.context σ h).ctx) :=
  ⟨fun i => t.empty.false ((x.context σ h).key.symm i)⟩

namespace Evaluation
variable (E : Evaluation)

def unit (t : EmptyTile x) (h : E.Admissible x) :
    E.panelValue x h ≅ 𝟙_ CategoryTheory.BigradedDG.Morita.DGAlgebra :=
  E.diagram.unit (t.context _ _)

lemma splitMap_empty_right (p : TileSplit d x x y) (t : EmptyTile y) (h : E.Admissible x) :
    E.splitMap p h = (ρ_ _).inv ≫ _ ◁ (E.unit t (h.sub p.right_vertices_sub)).inv := by
  apply CategoryTheory.HorizontalBar.ContextPartition.empty_right
  rw [← TileEmbedding.contextEmbedding_id]
  apply TileEmbedding.contextEmbedding_eq
  intro s _
  rw [p.leftEmbedding_start, t.width_zero, offset_zero]; rfl

lemma splitMap_empty_left (p : TileSplit d x y x) (t : EmptyTile y) (h : E.Admissible x) :
    E.splitMap p h = (λ_ _).inv ≫ (E.unit t (h.sub p.left_vertices_sub)).inv ▷ _ := by
  apply CategoryTheory.HorizontalBar.ContextPartition.empty_left
  rw [← TileEmbedding.contextEmbedding_id]
  apply TileEmbedding.contextEmbedding_eq
  intro s _
  rw [p.flip.leftEmbedding_start, t.width_zero, offset_zero]; rfl

end Evaluation

def AgreeOnOverlap (a b : Tile) (d e : Bool) : Prop :=
  ∀ s, 0 < a.width s → 0 < b.width s → d = e

lemma AgreeOnOverlap.same : AgreeOnOverlap x y d d := fun _ _ _ => rfl

lemma AgreeOnOverlap.first (h : AgreeOnOverlap x y d e) {s} (g : 0 < x.width s) :
    offset d (y.width s) = offset e (y.width s) := by
  rcases Nat.eq_zero_or_pos (y.width s) with k|k
  · rw [k, offset_zero, offset_zero]
  · rw [h s g k]

lemma AgreeOnOverlap.second (h : AgreeOnOverlap x y d e) {s} (g : 0 < y.width s) :
    offset (!d) (x.width s) = offset (!e) (x.width s) := by
  rcases Nat.eq_zero_or_pos (x.width s) with k|k
  · rw [k, offset_zero, offset_zero]
  · rw [h s k g]

lemma TileSplit.offset_add (p : TileSplit d x y z) (s) (e : Bool) :
    offset e (x.width s) = offset e (y.width s) + offset e (z.width s) := by
  rw [← p.width]
  cases e <;> rfl

namespace Evaluation

set_option backward.isDefEq.respectTransparency false

variable (E : Evaluation)
variable {a b c : Tile} {f d' e' f' : Bool}

lemma splitMap_triple (p : TileSplit d x y c) (q : TileSplit e y a b)
    (r : TileSplit d' x a z) (t : TileSplit e' z b c) (h : E.Admissible x)
    (ab : AgreeOnOverlap a b e d')
    (ac : AgreeOnOverlap a c d d')
    (bc : AgreeOnOverlap b c d e') :
    E.splitMap p h ≫ E.splitMap q (h.sub p.left_vertices_sub) ▷ _ ≫ (α_ _ _ _).hom =
      E.splitMap r h ≫ _ ◁ E.splitMap t (h.sub r.right_vertices_sub) := by
  apply CategoryTheory.HorizontalBar.ContextPartition.triple <;>
    simp only [TileSplit.contextPartition, TileEmbedding.contextEmbedding_seq] <;>
    apply TileEmbedding.contextEmbedding_eq <;>
    intro s g <;>
    dsimp only [TileEmbedding.seq, TileSplit.rightEmbedding, TileSplit.leftEmbedding]
  · rw [t.offset_add,ac.first g,ab.first g]
    exact Nat.add_comm ..
  · rw [bc.first g,ab.second g]
    exact Nat.add_comm ..
  · rw [q.offset_add, ac.second g, bc.second g]

lemma splitMap_twist (p : TileSplit d x y c) (q : TileSplit e y a b)
    (r : TileSplit d' x z b) (t : TileSplit e' z a c) (h : E.Admissible x)
    (ab : AgreeOnOverlap a b e d')
    (ac : AgreeOnOverlap a c d e')
    (bc : AgreeOnOverlap b c d (!d')) :
    E.splitMap p h ≫ E.splitMap q (h.sub p.left_vertices_sub) ▷ _ ≫
        (α_ _ _ _).hom ≫ _ ◁ (β_ _ _).hom =
      E.splitMap r h ≫ E.splitMap t (h.sub r.left_vertices_sub) ▷ _ ≫ (α_ _ _ _).hom := by
  apply CategoryTheory.HorizontalBar.ContextPartition.twist <;>
    simp only [TileSplit.contextPartition, TileEmbedding.contextEmbedding_seq] <;>
    apply TileEmbedding.contextEmbedding_eq <;>
    intro s g <;>
    dsimp only [TileEmbedding.seq, TileSplit.rightEmbedding, TileSplit.leftEmbedding]

  · rw [ac.first g,ab.first g]
    exact Nat.add_comm ..
  · rw [t.offset_add,bc.first g,ab.second g]
    exact Nat.add_comm ..
  · rw [q.offset_add, ac.second g, bc.second g, Bool.not_not]
    exact Nat.add_comm ..

lemma splitMap_quad {l bd : Tile}
    (p : TileSplit d x y z) (p₁ : TileSplit e y a b) (p₂ : TileSplit f z c l)
    (q : TileSplit d' x w bd) (q₁ : TileSplit e' w a c) (q₂ : TileSplit f' bd b l)
    (h : E.Admissible x)
    (ab : AgreeOnOverlap a b e d')
    (ac : AgreeOnOverlap a c d e')
    (al : AgreeOnOverlap a l d d')
    (bc : AgreeOnOverlap b c d (!d'))
    (bl : AgreeOnOverlap b l d f')
    (cl : AgreeOnOverlap c l f d') :
    E.splitMap p h ≫
        (E.splitMap p₁ (h.sub p.left_vertices_sub) ⊗ₘ E.splitMap p₂ (h.sub p.right_vertices_sub)) ≫
          tensorμ _ _ _ _ =
      E.splitMap q h ≫
        (E.splitMap q₁ (h.sub q.left_vertices_sub) ⊗ₘ E.splitMap q₂
            (h.sub q.right_vertices_sub)) := by
  apply CategoryTheory.HorizontalBar.ContextPartition.quad <;>
    simp only [TileSplit.contextPartition, TileEmbedding.contextEmbedding_seq] <;>
    apply TileEmbedding.contextEmbedding_eq <;>
    intro s g <;>
    dsimp only [TileEmbedding.seq, TileSplit.rightEmbedding, TileSplit.leftEmbedding]
  · rw [p₂.offset_add,q₂.offset_add,ac.first g,al.first g,ab.first g]; ac_rfl
  · rw [p₂.offset_add,q₁.offset_add,bc.first g,bl.first g,ab.second g]; ac_rfl
  · rw [p₁.offset_add,q₂.offset_add,ac.second g,bc.second g,cl.first g,Bool.not_not]; ac_rfl
  · rw [p₁.offset_add, q₁.offset_add, al.second g, bl.second g, cl.second g]; ac_rfl

end Evaluation

end HorizontalDescent.TileDiagram

end

end OAI.Geometry.ExoticSphere
