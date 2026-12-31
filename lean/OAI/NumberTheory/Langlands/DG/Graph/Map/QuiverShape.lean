module

public import OAI.NumberTheory.Langlands.DG.QuiverRep
public import OAI.NumberTheory.Langlands.DG.Restrict

/-!
# Passing a quiver map to shapes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG.Graph.Map

variable {G H I : Graph}

/-- Shape map of a graph map. -/
@[instance_reducible]
def shape (f : G.Map H) : G.shape.Hom H.shape :=
  Shape.Hom.ofMarked
    (G.raw f.obj (fun e => H.gen (f.map e)) (fun _ => H.arrow_gen _))
    (fun _ => False.elim)

theorem shape_gen (f : G.Map H) {u v} (e : G.edge u v) :
    f.shape.map (G.gen e) = H.gen (f.map e) :=
  G.raw_gen (K := H.shape) f.obj (fun e => H.gen (f.map e)) (fun _ => H.arrow_gen _) e

theorem shape_id : (id G).shape = .id _ := by
  refine Shape.Hom.raw_injective (G.raw_ext rfl fun e => ?_)
  exact heq_of_eq ((id G).shape_gen e)

theorem shape_comp (f : G.Map H) (g : H.Map I) :
    (f.comp g).shape = g.shape.comp f.shape := by
  refine Shape.Hom.raw_injective (G.raw_ext rfl fun e => ?_)
  change (f.comp g).shape.map _ ≍ g.shape.map (f.shape.map (G.gen e))
  rw [shape_gen, shape_gen, shape_gen]
  rfl

theorem shape_sketch (f : G.Map H) {D : DGCat} (x : Diag H.shape D) :
    ((f.shape.pull D).obj x).sketch = x.sketch.pre f := by
  unfold Rep.pre DGCat.Obj.sketch
  congr 1
  funext i j e
  have step {a b : H.shape.edge (f.obj i) (f.obj j)}
      (h : a = b) (ha : H.shape.Arrow a) (hb : H.shape.Arrow b) :
      x.arm ha = x.arm hb := by cases h; rfl
  exact (f.shape.pull_arm x _).trans (step (f.shape_gen e) _ _)

/-- Equivalence criterion. -/
structure Bijective (f : G.Map H) : Prop where
  obj : Function.Bijective f.obj
  edge (u v) : Function.Bijective (@Map.map _ _ f u v)

private theorem eq_id (f : G.Map G) (ho : ∀ u, f.obj u = u)
    (he : ∀ ⦃u v⦄ (e : G.edge u v), f.map e ≍ e) : f = id G := by
  rcases f with ⟨o, m⟩
  have : o = fun u => u := funext ho
  subst o
  have : @m = fun _ _ e => e := by funext u v e; exact eq_of_heq (he e)
  cases this
  rfl

private theorem edge_inv {f : G.Map H} (h : f.Bijective) {u v i j}
    (hi : f.obj u = i) (hj : f.obj v = j) (e : H.edge i j) :
    ∃ d : G.edge u v, f.map d ≍ e := by
  subst i j
  obtain ⟨d, e⟩ := (h.edge u v).surjective e
  exact ⟨d, heq_of_eq e⟩

private theorem edge_inj {f : G.Map H} (h : f.Bijective) {u v i j}
    (hi : u = i) (hj : v = j) {d : G.edge u v} {e : G.edge i j} (he : f.map d ≍ f.map e) :
    d ≍ e := by
  subst i j
  exact heq_of_eq ((h.edge u v).injective (eq_of_heq he))

theorem Bijective.inverse {f : G.Map H} (h : f.Bijective) :
    ∃ g : H.Map G, f.comp g = id G ∧ g.comp f = id H := by
  choose o ho using h.obj.surjective
  choose m hm using fun i j => edge_inv h (ho i) (ho j)
  have ho' (u) : o (f.obj u) = u := h.obj.injective (ho _)
  refine ⟨⟨o, m _ _⟩, eq_id _ ho' ?_, eq_id _ ho hm⟩
  exact fun u v e => edge_inj h (ho' u) (ho' v) (hm _ _ (f.map e))

theorem Bijective.shape_inverse {f : G.Map H} (h : f.Bijective) :
    ∃ g : H.shape.Hom G.shape, g.comp f.shape = .id _ ∧ f.shape.comp g = .id _ := by
  obtain ⟨g, a, b⟩ := h.inverse
  exact ⟨g.shape, by rw [← shape_comp, a, shape_id], by rw [← shape_comp, b, shape_id]⟩

end OAI.NumberTheory.Langlands.DG.Graph.Map
