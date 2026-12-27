module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.RangeDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Size
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery.Final
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.StableAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.OddTest.Challenge


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery

theorem stable {C : P4.Context} (p : Nat.Primes) :
    Raw.StableInput C p := by
  exact (results (Stable.output C)).all (OddTest.challenge C) p

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery
