module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Cut
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Padder
public import OAI.NumberTheory.Langlands.DG.Graph.Rep.Pad

/-!
# Cropping to a unit seat gives padding

Applies to any grove (e.g., full or a clipping grove).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Cut
open LatticeModifications PIT _root_.CategoryTheory DG Graph

variable {I : Type} {M : Machine I} {G : Grove M} (c : Cut G)

/-- The subinventory includes a unit variant of every seed. -/
def Seats := ∀ x, ∃ y, G.grain (c.vertex y) = (G.grain x).ag.root M

def Wires := ∀ x,
    ∃ y n, ∃ (p : Fin n → G.edge x (c.vertex y))
      (q : Fin n → G.edge (c.vertex y) x),
      (Shoot.id M _).Same G.hedge.st.U (∑ i, (p i).shoot.seq (q i).shoot)

variable {c}

lemma wires (s : c.Seats) (b : G.hedge.Basic) (h : G.Good) : c.Wires := by
  intro x
  obtain ⟨y,e⟩ := s x
  refine ⟨y,?_⟩
  unfold Grove.edge
  rw [e]
  exact b.wires _ (h x)

variable {C : Type} [SmallCategory C] [Preadditive C] {J : Graph}
    {X : (G.graph.box J).Rep C}

lemma padded_using (s : c.Wires) (z : G.hedge.Coherent)
    (r : X.Quiet) (a : ∀ d, G.Plants (X.row d)) :
    X.Padded (c.graph.box (.id _)) := by
  choose y n p q eq using s
  let join {x y z' : G.V} (e : G.edge x y) (f : G.edge y z') : G.edge x z' :=
    Hedge.Arrow.seq e z f
  have concat (d) {x y z} (e : G.edge x y) (f : G.edge y z) :
      (X.row d).map (join e f) = (X.row d).map e ≫ (X.row d).map f :=
    (a d).seq _ _ _ rfl
  have total (x d) : ∑ i, (X.row d).map (p x i) ≫ (X.row d).map (q x i) =
      𝟙 ((X.row d).obj x) := by
    let t : G.edge x x := Hedge.Arrow.id z _
    rw [← (a d).id t rfl,(a d).sums (fun i => join (p x i) (q x i)) t (eq x)]
    exact Finset.sum_congr rfl fun _ _ => (concat ..).symm
  let Z := X.pre (c.graph.box (.id _))
  have step (d) {u v} (e : G.edge (c.vertex u) (c.vertex v)) :
      Z.Span (i := (u,d)) (j := (v,d)) ((X.row d).map e) :=
    Rep.Span.edge (X := Z) (.horizontal (x := u) (y := v) (G := c.grove.graph) e d)
  have mat (x d i j) :
      Z.Span (i := (y x,d)) (j := (y x,d)) ((X.row d).map (q x i) ≫ (X.row d).map (p x j)) := by
    erw [← concat]; exact step _ _
  refine ⟨fun v => n v.1, fun v _ => (y v.1,v.2),
    fun v => ⟨fun i => (X.row v.2).map (q v.1 i), fun i => (X.row v.2).map (p v.1 i),
      total _ _⟩, fun v => mat v.1 v.2, ?_, fun v i => step v.2 (q (c.vertex v.1) i)⟩
  intro u v e i j
  cases e with
  | @horizontal x w f d =>
    change Z.Span (i := (y x,d)) (j := (y w,d))
      ((X.row d).map (q x i) ≫ (X.row d).map f ≫ (X.row d).map (p w j))
    erw [← concat, ← concat]
    exact step _ _
  | @vertical x d d' f =>
    change Z.Span (i := (y x,d)) (j := (y x,d'))
      ((X.row d).map (q x i) ≫ X.map (.vertical x f) ≫ X.map (.horizontal (p x j) d'))
    erw [r (p x j) f, ← Category.assoc]
    exact (mat x d i j).comp (Rep.Span.edge (X := Z) (
      .vertical (G := c.grove.graph) (y x) f))

lemma padded (s : c.Seats) (b : G.hedge.Basic) (h : G.Good)
    (r : X.Quiet) (a : ∀ d, G.Plants (X.row d)) :
    X.Padded (c.graph.box (.id _)) :=
  padded_using (wires s b h) (b.guard.mono fun _ i => i.1) r a

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Cut
