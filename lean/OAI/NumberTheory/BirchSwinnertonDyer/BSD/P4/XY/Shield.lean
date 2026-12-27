module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XY.Cards
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW.Suite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XY.Post.Dispatch


namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XY

public theorem exists_shield {C : Context} (B : Bead C) :
    ∃ n₀, ∃ s : Shield B, s.Good n₀ :=
  Post.yields (Classical.choice Y.MW.exists_suite) B

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XY
