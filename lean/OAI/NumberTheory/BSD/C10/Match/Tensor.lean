module

public import OAI.NumberTheory.BSD.C10.Match.Span
public import OAI.NumberTheory.BSD.Cat.Grid.CutDefs

/-!
# Tensor product span

Top endpoint is tensor cut; bottom endpoint is the cross clipped into top.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.BSD.C10
open ShaFiniteness.Stage ShaFiniteness.Stage.Obj

variable {C : ShaFiniteness.Stage} [C.Tensor] {ι : Type*} [Finite ι]
    {X : ι → C.Obj}

@[simps]
def Span.tensor (s : ∀ i, Span (X i)) : Span (Obj.tensor X) where
  hi := Cut.tensor fun i => (s i).hi
  lo := (Cut.tensor fun i => (s i).hi) ⊓ Cut.crossMany fun i => (s i).lo
  le := inf_le_left

end OAI.NumberTheory.BSD.C10
