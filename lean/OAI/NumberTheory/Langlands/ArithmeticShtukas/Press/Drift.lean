module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Press.Album
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Press.Wash
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Press.Color

/-!
# Lifting positive symmetries

A wire substitution and quiver renaming give isomorphic representations
if they agree on footprints.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Press

open Filter
open scoped Ac

open CategoryTheory DG

variable {K : Ac} [Tensor K] {S : Store} {W : Stock K S} {Y : Type} {P : Plate K Y}

structure Drift (P : Plate K Y) where
  edge {u v} : P.edge u v → P.edge u v

abbrev Drift.map (b : Drift P) : P.graph.Map P.graph := ⟨fun u => u, b.edge⟩

abbrev Staff.drift (s : Staff W P) (m : S.Move) : Drift P := ⟨s.move m⟩

variable {L : Type} [Preorder L]

/-- The lifted edges realize the requested motion on high strokes. -/
def Drift.Clear (b : Drift P) (p : Print W P L) (σ : W.Fuse W) : Prop :=
  ∀ ⦃u v⦄ (e : P.edge u v), ∀ᶠ i in atTop, p.stroke (b.edge e) i = σ.map (p.stroke e i)

variable {p : Print W P L}

theorem Staff.Clear.drift {s : Staff W P} (h : s.Clear p) (m : S.Move) :
    (s.drift m).Clear p (W.moving m) :=
  fun _ _ e => h.move m e

variable {D : Type} [SmallCategory D] [Preadditive D] {C : Canvas W L D}
  {r : P.graph.Rep D}
  {tick : L → L → Type} {τ : C.Time tick} {c : p.Clock tick}

@[implicit_reducible]
def Print.drift (p : Print W P L) (b : Drift P) : Print W P L where
  page := p.page
  stroke e := p.stroke (b.edge e)

@[implicit_reducible]
def Print.Clock.drift (c : p.Clock tick) (b : Drift P) : (p.drift b).Clock tick :=
  ⟨c.line⟩

@[implicit_reducible]
def Frame.drift (a : Frame C p r) (b : Drift P) :
    Frame C (p.drift b) (r.pre b.map) :=
  ⟨a.tag, fun e => a.edge (b.edge e)⟩

omit [Preorder L] in
private theorem tick_eq (c : p.Clock tick) (b : Drift P) (u) (σ : W.Fuse W) :
    (c.drift b).track u = (c.track u).change (.fuse σ) := by
  dsimp only [Track.change, Recipe.fuse, Print.Clock.track]
  congr 1
  funext i j r
  exact (σ.passive (c.row u r)).symm

theorem Frame.drift_lift (a : Frame C p r) (ha : a.Ticks τ c) (h : τ.Reads)
    {b : Drift P} {σ : W.Fuse W} (hb : b.Clear p σ)
    {F : D ⥤ D} (m : C.Wash C (.fuse σ) F) (hm : m.Set τ τ) :
    ∃ f : r.post F ≅ r.pre b.map, ∀ u,
      ((a.tag u).change m).Spells (a.tag u) (f.hom.app u) (fun _ => aid _) := by
  let d : Frame C (p.drift b) (r.post F) :=
    ⟨fun u => (a.tag u).change m, fun e =>
      ((a.edge e).change m).congr (by filter_upwards [hb e] with i hi; exact hi.symm)⟩
  have hd : d.Ticks τ (c.drift b) := by
    intro u
    rw [tick_eq c b u σ]
    exact (ha u).change hm
  exact d.compare h (a.drift b) hd ha

namespace Drift

def id : Drift P := ⟨fun e => e⟩

theorem clear_id : (id : Drift P).Clear p (Stock.Fuse.id W) :=
  fun _ _ _ => Eventually.of_forall fun _ => rfl

variable {R : Store} {V : Stock K R}

def colorEdge (b : Drift P) (δ : V.Fuse V) {u v} : Dye P V u v → Dye P V u v
  | .base e => .base (b.edge e)
  | .aux y f => .aux y (δ.map f)
  | .seq e d => .seq (b.colorEdge δ e) (b.colorEdge δ d)

abbrev color (b : Drift P) (δ : V.Fuse V) : Drift (P.color V) := ⟨b.colorEdge δ⟩

theorem Clear.color {b : Drift P} {τ : W.Fuse W}
    (h : b.Clear p τ) (σ : W.Fuse V) (δ : V.Fuse V)
    (comm : τ.seq σ = σ.seq δ) :
    (b.color δ).Clear (p.color σ) δ := by
  intro u v e
  change ∀ᶠ i in atTop, (p.color σ).stroke (b.colorEdge δ e) i = _
  induction e with
  | base e =>
    filter_upwards [h e] with i hi
    rw [colorEdge, Print.stroke_base, Print.stroke_base, hi, ← Stock.Fuse.seq_map,
      comm, Stock.Fuse.seq_map]
  | aux y f =>
    filter_upwards with i
    rw [colorEdge, Print.stroke_aux, Print.stroke_aux, δ.map_wr]
  | seq e d he hd =>
    filter_upwards [he, hd] with i he hd
    rw [colorEdge, Print.stroke_seq, Print.stroke_seq, he, hd, δ.map_seq]

end Drift

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Press
