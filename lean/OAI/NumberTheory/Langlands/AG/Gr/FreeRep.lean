module

public import OAI.NumberTheory.Langlands.AG.Gr.Linear
public import OAI.NumberTheory.Langlands.AG.Gr.Ac.Torsor
public import OAI.NumberTheory.Langlands.AG.AffSpace.Basic
public import OAI.NumberTheory.Langlands.AG.ProjectiveDefs
public import OAI.NumberTheory.Langlands.AG.DimensionRelative

/-! # Linear approximations -/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.Gr
open Space

variable {k : Type} [Field k]

/-- A linear approximation: representation with invariant free open,
with a quasi-projective quotient (Zariski locally trivial torsor). -/
structure FreeRep (G : Space k) [Gr G] where
  ι : Type
  [finite : Finite ι]
  rep : Rep G ι
  U : Space k
  j : U ⟶ AffSpace (pt k) ι
  isOpen : OpenImm j
  a : Ac G U
  eqv {A} (g : G A) (x : U A) : (j.app (a.act g x)).2 = rep.act g (j.app x).2
  B : Space k
  [qp : QP B]
  π : U ⟶ B
  torsor : a.IsTorsor π

namespace FreeRep
attribute [instance] finite qp

variable {G : Space k} [Gr G] (q : FreeRep G)

def dim : ℕ := Nat.card q.ι

/-- Complement has codimension at least N. -/
def High (N : ℤ) : Prop :=
  dimSet (Set.range (ptMap q.j))ᶜ ≤ dimBound (q.dim - N)

end FreeRep
end OAI.NumberTheory.Langlands.AG.Gr
