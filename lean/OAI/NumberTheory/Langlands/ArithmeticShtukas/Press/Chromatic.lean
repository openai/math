module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Press.Color
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Press.Wash
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Press.Album

/-!
# Lifting to a colored plate

Extend a represented plate by giving arrows for the extra active
arrows; longer edges then act by composites. When changing canvas with
a ticking frame, the extra arrows can be supplied just by reading
squares with no wire collisions, since the clocks are passive.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Press

open Filter
open scoped Ac

open CategoryTheory DG

variable {K : Ac} [Tensor K] {Y : Type} {R : Store} (V : Stock K R)

/-- The old syntax in the new. -/
abbrev Plate.base (P : Plate K Y) : P.graph.Map (P.color V).graph :=
  ⟨fun u => u, fun e => Dye.base e⟩

variable {P : Plate K Y}

section

variable {D : Type} [SmallCategory D]

structure Colors (r : P.graph.Rep D) where
  aux (y : Y) {X X'} (f : V.arr X X') : r.obj ⟨y, X⟩ ⟶ r.obj ⟨y, X'⟩

namespace Colors

variable {V} {r : P.graph.Rep D} (k : Colors V r)

def map {u v} : Dye P V u v → (r.obj u ⟶ r.obj v)
  | .base e => r.map e
  | .aux y f => k.aux y f
  | .seq e d => map e ≫ map d

/-- The extended representation. -/
abbrev rep : (P.color V).graph.Rep D := ⟨r.obj, k.map⟩

theorem rep_base {u v} (e : P.edge u v) : k.rep.map (Dye.base e) = r.map e :=
  map.eq_1 ..

theorem rep_aux (y : Y) {X X'} (f : V.arr X X') :
    k.rep.map (Dye.aux y f) = k.aux y f :=
  map.eq_2 ..

theorem rep_seq {u v w} (e : Dye P V u v) (d : Dye P V v w) :
    k.rep.map (Dye.seq e d) = k.rep.map e ≫ k.rep.map d :=
  map.eq_3 ..

def isoBase : k.rep.pre (P.base V) ≅ r :=
  Graph.Rep.isoMk (fun u => Iso.refl (r.obj u)) fun e => by
    rw [Iso.refl_hom, Category.comp_id, Iso.refl_hom, Category.id_comp]
    exact k.rep_base e

end Colors

end

variable {V} {S : Store} {W : Stock K S}
  {L : Type} [Preorder L] {p : Print W P L} (σ : W.Fuse V)
  {tick : L → L → Type} {c : p.Clock tick}

namespace Print.Clock

omit [Preorder L] in
theorem track_color (c : p.Clock tick) (u) :
    (c.color σ).track u = (c.track u).change (.fuse σ) := by
  dsimp only [track, Track.change, Recipe.fuse]
  congr 1
  funext i j r
  exact (σ.passive (c.row u r)).symm

end Print.Clock

variable {D : Type} [SmallCategory D] [Preadditive D] {C : Canvas V L D}
  {τ : C.Time tick}

def Colors.frame {r : P.graph.Rep D} (k : Colors V r)
    (a : ∀ u, C.Tag (r.obj u) (p.row u))
    (h : ∀ ⦃u v⦄ (e : P.edge u v),
      (a u).Spells (a v) (r.map e) (fun i => σ.map (p.stroke e i)))
    (hk : ∀ y, ∀ ⦃X X'⦄ (f : V.arr X X'),
      (a ⟨y, X⟩).Spells (a ⟨y, X'⟩)
        (k.aux y f) (fun i => V.A.wr f (p.page y i))) :
    Frame C (p.color σ) k.rep where
  tag := a
  edge e := by
    induction e with
    | base e =>
      rw [rep_base]
      exact (h e).congr (Eventually.of_forall fun i => (p.stroke_base σ e i).symm)
    | aux y f =>
      rw [rep_aux]
      exact (hk y f).congr (Eventually.of_forall fun i => (p.stroke_aux σ y f i).symm)
    | seq e d he hd =>
      rw [rep_seq]
      exact (he.comp hd).congr (Eventually.of_forall fun i => (p.stroke_seq σ e d i).symm)

variable {D₀ : Type} [SmallCategory D₀] [Preadditive D₀] {C₀ : Canvas W L D₀}
  {τ₀ : C₀.Time tick} {r : P.graph.Rep D₀}

theorem Frame.extend {a : Frame C₀ p r} (ha : a.Ticks τ₀ c) (read : τ.Reads)
    {F : D₀ ⥤ D} (m : C₀.Wash C (.fuse σ) F) (hm : m.Set τ₀ τ) :
    ∃ (k : Colors V (r.post F)) (b : Frame C (p.color σ) k.rep),
      b.Ticks τ (c.color σ) ∧ ∀ u, b.tag u = (a.tag u).change m := by
  let t (u) := (a.tag u).change m
  have ht (u) : (t u).Ticks τ ((c.color σ).track u) := by
    rw [Print.Clock.track_color]
    exact (ha u).change hm
  choose g hg using fun (y) (X X') (f : V.arr X X') =>
    read.lift (ht _) (ht _) ((c.color σ).square y f)
  let k : Colors V (r.post F) := ⟨fun y X X' f => g y X X' f⟩
  exact ⟨k, k.frame σ t (fun _ _ e => (a.edge e).change m) hg, ht, fun _ => rfl⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Press
