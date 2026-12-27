module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Reflex.Spatter
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.StrokeInk
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shore.Lantern
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sound.Link

/-!
# Whorl

Reading a marking into the Betti lanes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Opposite
namespace BSD.P4.Basin

open Shore P3.Raw Reflex

variable (B : Basin) (Y : Primary) (p : Nat.Primes)

abbrev bettiTower :=
  (B.pair Y).map (buoys B.R p)

abbrev bettiCX :=
  (Splice.Sweep.final _).obj (B.bettiTower Y p)

variable {Y} (M : Marking Y)

abbrev whorlArrow : (Sheet.base B.toContext).candle ⟶ (B.lane M.E 1).B :=
  M.inkB _ (B.rock_valid (shoreTip B)) ≫ (float B M.E).betti

abbrev whorlLane : Torch B.toContext p ⟶
    (currents B.R p ⋙ lim).obj (B.lane M.E 1).B :=
  (Sound.lk (Sheet.base B.toContext) p).hom ≫ (currents B.R p ⋙ lim).map (B.whorlArrow M)

/-- Column in degree-zero Betti complex (via right leg). -/
abbrev whorl : Torch B.toContext p ⟶ (B.bettiCX M.E p).X 0 :=
  B.whorlLane p M ≫ biprod.inr

end BSD.P4.Basin

end OAI.NumberTheory.BirchSwinnertonDyer
