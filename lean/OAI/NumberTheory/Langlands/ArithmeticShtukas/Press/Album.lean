module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Press.Time
public import OAI.NumberTheory.Langlands.DG.QuiverRep
import OAI.NumberTheory.Langlands.Active.ActiveBasic

/-!
# Pictures of quiver representations

A frame for a print being realized as a representation tags each
vertex, compatibly with strokes. If the represented image is sufficiently
sharp (checked from the high pictures), one can read off properties of
the represented arrows from footprints.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Press

open Filter
open scoped Ac

open CategoryTheory DG

variable {K : Ac} {Y : Type}

/-- The syntax as a DG quiver. -/
abbrev Plate.graph (P : Plate K Y) : Graph := ⟨Cell K Y, P.edge⟩

variable [Tensor K] {S : Store} {W : Stock K S} {P : Plate K Y}

/-- Renaming on a seed graph. -/
abbrev Staff.rename (s : Staff W P) (m : S.Move) :
    P.graph.Map P.graph := ⟨fun u => u, fun e => s.move m e⟩

variable {L : Type} [Preorder L] {D : Type} [SmallCategory D] [Preadditive D]
  (C : Canvas W L D) (p : Print W P L)

structure Frame (r : P.graph.Rep D) where
  tag (u : Cell K Y) : C.Tag (r.obj u) (p.row u)
  edge {u v} (e : P.edge u v) : (tag u).Spells (tag v) (r.map e) (p.stroke e)

/-- Enough reflection on a fixed represented seed set. -/
structure Canvas.Certain (r : P.graph.Rep D) : Prop where
  checks (u v) : C.Checks (r.obj u) (r.obj v)
  reflects (u v) : C.Reflects (r.obj u) (r.obj v)

variable {C p} {r r' : P.graph.Rep D}

namespace Frame

variable {tick : L → L → Type} {τ : C.Time tick} {c : p.Clock tick}

def Ticks (a : Frame C p r) (τ : C.Time tick) (c : p.Clock tick) : Prop :=
  ∀ u, (a.tag u).Ticks τ (c.track u)

section pre

variable {D' : Type} [SmallCategory D'] [Preadditive D']
  {F : D' ⥤ D} [F.Additive] {q : P.graph.Rep D'}

def ofPost (a : Frame C p (q.post F)) : Frame (C.pre F) p q where
  tag u := (a.tag u).pre F
  edge e := (a.edge e).pre F

def post (a : Frame (C.pre F) p q) : Frame C p (q.post F) where
  tag u := (a.tag u).ofPre
  edge e := (a.edge e).ofPre

theorem Ticks.ofPost {a : Frame C p (q.post F)} (h : a.Ticks τ c) :
    a.ofPost.Ticks (τ.pre F) c := h

theorem Ticks.post {a : Frame (C.pre F) p q} (h : a.Ticks (τ.pre F) c) :
    a.post.Ticks τ c := h

end pre

variable (a : Frame C p r)

def carry (f : r ≅ r') : Frame C p r' where
  tag u := (a.tag u).carry (Graph.Rep.isoAt f u)
  edge {u v} e := by
    filter_upwards [a.edge e] with i hi
    change C.dye _ ≫ (a.tag v).ink i ≫ (C.see i).map (f.hom.app v) =
      ((a.tag u).ink i ≫ (C.see i).map (f.hom.app u)) ≫ _
    rw [← Category.assoc, hi, Category.assoc, Category.assoc,
      ← Functor.map_comp, ← Functor.map_comp, f.hom.naturality]

theorem Ticks.carry {a : Frame C p r} (h : a.Ticks τ c) (f : r ≅ r') :
    (a.carry f).Ticks τ c :=
  fun u => (h u).carry _

include a in
theorem certain (h : τ.Reads) : C.Certain r where
  checks u v := h.checks (a.tag u) (a.tag v)
  reflects _ _ := h.reflects

/-- Two ticking frames for the same print realize isomorphic quiver representations. -/
theorem compare (h : τ.Reads) (b : Frame C p r')
    (ha : a.Ticks τ c) (hb : b.Ticks τ c) :
    ∃ f : r ≅ r', ∀ u, (a.tag u).Spells (b.tag u) (f.hom.app u) (fun _ => aid _) := by
  choose f hf using fun u => h.lift (ha u) (hb u) (c.track u).square_id
  have inst (u) : IsIso (f u) :=
    (hf u).iso (Eventually.of_forall fun _ => Mor.IsIso.aid _) h.reflects
  refine ⟨Graph.Rep.isoMk (fun u => asIso (f u)) ?_, hf⟩
  intro u v e
  apply ((a.edge e).comp (hf v)).eq _ (h.checks (a.tag u) (b.tag v))
  exact ((hf u).comp (b.edge e)).congr
    (Eventually.of_forall fun _ => by rw [Mor.aid_seq, Mor.seq_aid])

variable {s : Staff W P}

theorem spells_emit (hs : s.Clear p) (y : Y) {X X'} (f : W.arr X X') :
    (a.tag ⟨y, X⟩).Spells (a.tag ⟨y, X'⟩)
      (r.map (s.emit y f)) (fun i => W.A.wr f (p.page y i)) :=
  (a.edge _).congr (hs.emit y f)

include a in
theorem comp (h : C.Certain r) {c : P.Chain} (hc : c.Clear p)
    {u v w} (e : P.edge u v) (d : P.edge v w) :
    r.map (c.seq e d) = r.map e ≫ r.map d :=
  ((a.edge _).congr (hc e d)).eq ((a.edge e).comp (a.edge d)) (h.checks ..)

end Frame

/-- For each word, the seed representation on auxiliaries gives an additive functor. -/
structure Staff.Acts (s : Staff W P) (r : P.graph.Rep D) : Prop where
  id (y X) : r.map (s.emit y (aid (W.F X))) = 𝟙 _
  add (y) {X X'} (f g : W.arr X X') :
    r.map (s.emit y (f + g)) = r.map (s.emit y f) + r.map (s.emit y g)
  seq (y) {X X' X''} (f : W.arr X X') (g : W.arr X' X'') :
    r.map (s.emit y (f ≫ₐ g)) = r.map (s.emit y f) ≫ r.map (s.emit y g)

theorem Frame.acts (a : Frame C p r) (h : C.Certain r)
    {s : Staff W P} (hs : s.Clear p) : s.Acts r where
  id y X := ((a.spells_emit hs _ _).congr (Eventually.of_forall fun i =>
    W.A.wr_aid X (p.page y i))).eq (a.tag _).spells_id (h.checks ..)
  add y _ _ f g := ((a.spells_emit hs _ _).congr (Eventually.of_forall fun i =>
    W.A.wr_add f g (p.page y i))).eq
      ((a.spells_emit hs _ _).add (a.spells_emit hs _ _)) (h.checks ..)
  seq y _ _ _ f g := ((a.spells_emit hs _ _).congr (Eventually.of_forall fun i =>
    W.A.wr_seq f g (p.page y i))).eq
      ((a.spells_emit hs _ _).comp (a.spells_emit hs _ _)) (h.checks ..)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Press
