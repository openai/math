module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation.Pair
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Mint.Exchange
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Zero
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Main
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Arithmetic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Chosen

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation

open Common

/-- Rank-zero case, via specialization. -/
theorem rankZero : RankZero := by
    apply RankZero.of EC.rank_zero_corner
    intro E hr
    obtain ⟨q,star,a⟩ := Prim.mint.compare P4.Basin.chosen Star.rank_one E hr
    have eq := star.unique (EC.Center.one.mpr CAL.zero_value)
    exact EC.Center.one.mp (eq ▸ a)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation
