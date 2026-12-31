module

public import OAI.NumberTheory.Langlands.DG.Shape.ShapeJoin
public import OAI.NumberTheory.Langlands.Fock.Layout

/-! Finite tensor of DG shapes, with coherent splitting. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Fock

open DG.Shape

variable {ι : Type} (F : ι → DG.Shape)

/-- A grid of shapes. -/
@[instance_reducible]
def grid (a : Finset ι) : DG.Shape :=
  unK (batch (fun i => sgK (F i)) a)

namespace grid

theorem empty : grid F ∅ = DG.Shape.one := rfl
theorem singleton (i : ι) : grid F {i} = F i := rfl

variable {a b c : Finset ι}

@[instance_reducible]
def cut (p : Cut a b c) : IsoK (grid F c) (grid F a ⋄ₖ grid F b) :=
  batch.split (fun i => sgK (F i)) p

@[instance_reducible]
def split (p : Cut a b c) : Spl (grid F a) (grid F b) (grid F c) :=
  (cut F p).hom

theorem cocomm (p : Cut a b c) : Cocomm (split F p) (split F p.flip) :=
  of_sg (batch.braid (fun i => sgK (F i)) p)

theorem coassoc {ab bc abc : Finset ι} (p : Cut a b ab) (q : Cut ab c abc)
    (r : Cut b c bc) (s : Cut a bc abc) :
    Coassoc (split F p) (split F q) (split F r) (split F s) :=
  of_sg (batch.assoc (fun i => sgK (F i)) p q r s)

theorem lunit (a : Finset ι) : split F (.lunit a) = DG.Shape.one.inc (grid F a) :=
  of_sg (batch.lunit (fun i => sgK (F i)) a)

theorem runit (a : Finset ι) : split F (.runit a) = (grid F a).inl DG.Shape.one.v :=
  of_sg (batch.runit (fun i => sgK (F i)) a)

theorem zero : split F (.lunit ∅) = diagOne := runit F ∅

end grid
end OAI.NumberTheory.Langlands.Fock
