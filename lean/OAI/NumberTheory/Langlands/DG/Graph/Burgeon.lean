module

public import OAI.NumberTheory.Langlands.DG.Graph.Rep.Span

/-! # Resolution through adding edges -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.DG.Graph

open CategoryTheory

variable (G : Graph)

/-- Full induced subgraph. -/
abbrev onVertices (q : G.Obj → Prop) : Graph :=
  ⟨Subtype q, fun i j => G.edge i.1 j.1⟩

abbrev onMap (q : G.Obj → Prop) : Map (G.onVertices q) G :=
  ⟨Subtype.val,fun e => e⟩

/-- Change of edges. -/
abbrev edged (E : G.Obj → G.Obj → Type) : Graph := ⟨G.Obj,E⟩

variable {G} {E : G.Obj → G.Obj → Type}

abbrev addMap
    (f : ∀ {i j}, G.edge i j → E i j) : Map G (G.edged E) :=
  ⟨id,f⟩

namespace Rep.Resolves

variable {C : Type} [Category C] [Preadditive C]

/-- If some vertices resolve, they still do if adding edges only among them. -/
theorem expands {q : G.Obj → Prop} {X : (G.edged E).Rep C}
    {f : ∀ {i j}, G.edge i j → E i j}
    (h : (X.pre (addMap f)).Resolves (G.onMap q))
    (he : ∀ {i j} (e : E i j), (∃ a, f a = e) ∨ q i ∧ q j) :
    X.Resolves ((G.edged E).onMap q) := by
  choose r p s using h.cover
  let u : Map (G.onVertices q) ((G.edged E).onVertices q) := ⟨id,f⟩
  let Y := X.pre ((G.edged E).onMap q)
  have small (i : (G.onVertices q).Obj) : Y.Span (p i.val).hom := Span.of_pre u (h.full (s _))
  refine resolves_of _ _ r p (fun i => (s i).of_pre _) small ?_
  intro i j e
  rcases he e with ⟨a,rfl⟩ | ⟨v,w⟩
  · exact Span.of_pre u (h.full ((s i).comp ((Span.edge a).comp (Span.inv _ (s j)))))
  · exact (small ⟨i,v⟩).comp
      ((Span.edge (X := Y) (i := ⟨i,v⟩) (j := ⟨j,w⟩) e).comp (Span.inv _ (small ⟨j,w⟩)))

end Rep.Resolves
end OAI.NumberTheory.Langlands.DG.Graph
