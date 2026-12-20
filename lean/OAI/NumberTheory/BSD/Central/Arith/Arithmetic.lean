module

public import OAI.NumberTheory.BSD.Central.Arith.Scalars
public import OAI.NumberTheory.BSD.Central.Arith.Here
public import OAI.NumberTheory.BSD.Central.Arith.Eval
import OAI.NumberTheory.BSD.C03.Coord.Red

/-! # Constructor for arithmetic data -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AC.Coord

open BarePlace

variable {A : AC} [A.Tensor] (c : A.Coord ⊤) [c.HasPlaces] [EvalGap]

def arithmetic (ρ : ∀ p, (c.place p).Spec) : A.Arithmetic where
  coord := c
  ratSpec := ρ
  spotSpec {F} _ {p} v :=
    Place.sectorSpec (v := ⟨_, ρ p⟩) ((c.splits le_top p).branch v)
  down_spec _ _ _ _ := rfl
  n_rat := c.n_place
  n_spot v := c.n_loc v le_top
  coprime_rat := by exact c.coprime_place
  splits _ _ := c.splits le_top
  k := c.klin
  map_scalar := c.map_scalar_alg

end OAI.NumberTheory.BSD.AC.Coord
