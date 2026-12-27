module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Local.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Gravel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.GelPlate
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing.Wing

/-!
# Series presentations of lane stages
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Gravel
open _root_.CategoryTheory CategoryTheory Subobject
open P2 Shore Rope Soundings Splice Local

variable {B : Basin} (g : B.Gravel) (Y : Primary) (p : Nat.Primes) (d : ℤ → ℝ) (i : ℤ)

def film : ((g.raft Y p d).slot.lane i).Film :=
  (g.hubExposure D₀ Y i p (d i)).film fun r => (((g.lane Y p i).slot (d i)).xt_split r
    (Landing.stage_split (g.lane Y p i) (d i) r (by norm_num))).exists_splitMono.some

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Gravel
