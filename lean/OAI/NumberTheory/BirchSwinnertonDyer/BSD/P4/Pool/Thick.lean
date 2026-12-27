module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Finite
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Real
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Choir
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Division
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.BeadHdr


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool

open Log Common Module

theorem choir {C : Context} (P : Pool C)
    (Y : GS ℚ) [Y.IsSplitSemiAV] (p : Nat.Primes)
    {ι : Type} [Fintype ι] [DecidableEq ι] (b : Basis ι ℚ Y.Lie) :
    P.Choir p (P.J Y.primary).rational.proj (P.cp Y p b) (P.cr Y b) := by
  exact P.choirImpl Y p b (fun B hd => (B.hdrLaw P Y.primary hd 2).toReads)

theorem trials {C : Context} (P : Pool C)
    (Y : GS ℚ) [Y.IsSplitSemiAV] (p : Nat.Primes)
    {ι : Type} [Fintype ι] [DecidableEq ι] (b : Basis ι ℚ Y.Lie) :
    (C.R.lie p).Teams (P.J Y.primary).rational.proj (P.cp Y p b) (P.cr Y b) :=
  (P.choir Y p b).teams

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
