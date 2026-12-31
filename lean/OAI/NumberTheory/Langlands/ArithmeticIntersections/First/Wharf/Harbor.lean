module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Wharf.Stock
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Rated.Dynamo
public import OAI.NumberTheory.Langlands.Loose

/-! # Stock at a level of the first engine, including the loose extension -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Wharf

open EN Arrows

variable {o : OrdFrame} {B : Base} (T : PlaceTower) {N : Sky o.kit B.R}
    [B.Regular] [N.Good] [EmAtlasTheorem] [AtlasTheorem] (hN : Rated N) (n : ℕ)

local notation "R" => Engine.ar (Rated.engine T hN) n
local notation "W" => Rated.world T N n

attribute [local instance] Rated.goodWorld

/-- Literally presented by generic indicators and local window readers of the engine. -/
def harbor : Shelf W R (AF.id o.plan.rows) where
  face w x := (hN.generic w x).state
  page v _ _ _ w x := (hN.locRead w (B.place _ v.toPlace) x).state

theorem harbor_valid : (harbor T hN n).Valid (hN.shift T n) :=
  { stock_valid W hN.ratesOK (hN.atlas T n).n_pos with }

def fleet : Shelf W ((R).loose .all) ((R).includeWhole .all (by simp)) :=
  { harbor T hN n with }

theorem fleet_valid : (fleet T hN n).Valid ((hN.shift T n).loose .all) :=
  { harbor_valid T hN n with }

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Wharf
