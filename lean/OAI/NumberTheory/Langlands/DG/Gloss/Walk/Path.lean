module

public import Mathlib.CategoryTheory.PathCategory.Basic
public import OAI.NumberTheory.Langlands.DG.OrdinaryJ
public import OAI.NumberTheory.Langlands.DG.DGCat.BarCell
public import OAI.NumberTheory.Langlands.DG.QuiverHom
public import OAI.NumberTheory.Langlands.DG.Morita

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Gloss

open CategoryTheory Limits


namespace Walk

/-- Give vertices the quiver structure of Q. -/
def V (Q : Graph) := Q.Obj

instance (Q : Graph) : Quiver.{0} (V Q) := ⟨Q.edge⟩

abbrev Cat (Q : Graph) := Paths (V Q)

variable (Q : Graph)

def step {i j : Cat Q} (e : Q.edge i j) : i ⟶ j := (Paths.of (V Q)).map e

abbrev Free := ordinary (Cat Q)

def letter {i j : Q.Obj} (e : Q.edge i j) :
    (Free Q).Z ⟨i⟩ ⟨j⟩ :=
  ⟨Linearization.gen (step Q e),rfl,rfl⟩

/-- Path extension presentation: vertex to vertex,
generator to its length-one path (as bar letter). -/
@[instance_reducible]
def edgeMap : Q.shape.Hom (Free Q).bar :=
  .ofMarked (Q.raw (fun i => ⟨i⟩) (fun e => (Free Q).single (letter Q e).1)
    (fun e => (Free Q).arrow_single (letter Q e))) (fun _ h => h.elim)

theorem edgeMap_gen {i j : Q.Obj} (e : Q.edge i j) :
    (edgeMap Q).map (Q.gen e) = (Free Q).single (letter Q e).1 :=
  Q.raw_gen (K := (Free Q).bar) (fun i => ⟨i⟩)
    (fun e => (Free Q).single (letter Q e).1)
    (fun e => (Free Q).arrow_single (letter Q e)) e

end Walk

end Gloss
end OAI.NumberTheory.Langlands.DG
