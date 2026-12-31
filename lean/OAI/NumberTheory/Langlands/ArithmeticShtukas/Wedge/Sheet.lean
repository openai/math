module

public import OAI.NumberTheory.Langlands.LatticeModifications.Portrait
public import OAI.NumberTheory.Langlands.AcToCategory
public import OAI.NumberTheory.Langlands.Ac.Quiver.AbelBasic

/-!
# Positive grid

Given a graph G (typically seed generators) and a category T (e.g. tester
packets), a sheet p chooses live tests at each vertex. We associate a single
graph of the positive grid, with one vertex (i,t) per live test, and all
vertical and horizontal edges, but no relations. Restricting the data of a
roll gives a diagram there; relations will be recovered separately.

The graph is also presented as a quiver indexed to work directly with
the abelian quiver library.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge

open CategoryTheory DG LatticeModifications

/-- Testing domains. -/
structure Sheet (G : DG.Graph) (T : Type) where
  live : G.Obj → T → Prop

namespace Sheet

variable {G : DG.Graph} {T : Type} (p : Sheet G T)

/-- A positive test. -/
structure Node where
  i : G.Obj
  t : T
  ok : p.live i t

variable [SmallCategory T]

/-- Generator edge. Vertical: a packet map. Horizontal: an original edge. -/
inductive Edge : p.Node → p.Node → Type where
  | test (i) {t u : T} (k : t ⟶ u) (ht : p.live i t) (hu : p.live i u) :
      Edge ⟨i,t,ht⟩ ⟨i,u,hu⟩
  | stroke {i j} (e : G.edge i j) (t) (hi : p.live i t) (hj : p.live j t) :
      Edge ⟨i,t,hi⟩ ⟨j,t,hj⟩

abbrev grid : DG.Graph where
  Obj := p.Node
  edge := p.Edge

abbrev Q : Ac.Quiver where
  Vertex := p.Node
  Edge := Σ i j, p.Edge i j
  src e := e.1
  tgt e := e.2.1

variable {C D : Type*} [Category* C] [Category* D] {A : Ac}

/-- Unfold an abelian quiver diagram as an ordinary representation. -/
abbrev plot (Y : p.Q.cat A) : p.grid.Rep A where
  obj v := p.Q.eval v Y
  map e := p.Q.arrow ⟨_,_,e⟩ Y

def plotMap {X Y : p.Q.cat A} (f : Mor X Y) : p.plot X ⟶ p.plot Y where
  app v := (p.Q.eval v).map f
  naturality e := (p.Q.natural ⟨_,_,e⟩ f).symm

def plotIso {X Y : p.Q.cat A} (f : IsoA X Y) : p.plot X ≅ p.plot Y where
  hom := p.plotMap f.hom
  inv := p.plotMap f.inv
  hom_inv_id := Graph.Rep.hom_ext fun v => congrArg (p.Q.eval v).map f.hom_inv
  inv_hom_id := Graph.Rep.hom_ext fun v => congrArg (p.Q.eval v).map f.inv_hom

/-- Restrict an ordinary representation on all packets to the grid. -/
def extract (x : G.Rep (T ⥤ C)) : p.grid.Rep C where
  obj v := (x.obj v.i).obj v.t
  map
    | .test i k _ _ => (x.obj i).map k
    | .stroke e t _ _ => (x.map e).app t

def extractMap {x y : G.Rep (T ⥤ C)} (f : x ⟶ y) : p.extract x ⟶ p.extract y where
  app v := (f.app v.i).app v.t
  naturality
    | .test i k _ _ => (f.app i).naturality k
    | .stroke e t _ _ => NatTrans.congr_app (f.naturality e) t

def extractor : G.Rep (T ⥤ C) ⥤ p.grid.Rep C where
  obj := p.extract
  map := p.extractMap
  map_id _ := Graph.Rep.hom_ext fun _ => rfl
  map_comp _ _ := Graph.Rep.hom_ext fun _ => rfl

/-- Encode raw positive data. The sheet will be within the roll's live domains,
but this isn't needed to give the diagram. -/
def diagram (R : Roll G T A) : p.Q.cat A :=
  p.Q.obj (fun v => R.obj v.i v.t) fun
    | ⟨_,_,.test i k _ _⟩ => R.map i k
    | ⟨_,_,.stroke e t _ _⟩ => R.stroke e t

end Sheet
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge
