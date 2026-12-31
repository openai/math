module

public import OAI.NumberTheory.Langlands.LatticeModifications.Aglet

/-!
# Unit seeds

These use the unit as auxiliary, so need only be specified by the tokens and width.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart
open LatticeModifications PIT Supply DG
open scoped Ac

variable {I J D : Type} {M : Machine I}

@[instance_reducible]
def _root_.OAI.NumberTheory.Langlands.LatticeModifications.PIT.Aglet.reweave (x : Aglet I) (π : J → I) : Aglet J :=
  ⟨x.w ∘ π,x.width⟩

variable (H : Hedge M)

abbrev Grown (x : Aglet I) := H.Grown (x.root M)

abbrev Sparse := {x : Aglet I // Grown H x}

abbrev sparse : Grove M where
  hedge := H
  V := Sparse H
  grain x := x.val.root M

@[instance_reducible]
def useSparse : (sparse H).graph.Map H.grove.graph where
  obj x := ⟨_,x.property⟩
  map e := e

abbrev putSparse [AddCommGroup D] (eff : D → Prop) :=
  (useSparse H).box (Graph.Map.id (relief eff))

abbrev Edge (x y : Aglet I) := H.Arrow (x.root M) (y.root M)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart
