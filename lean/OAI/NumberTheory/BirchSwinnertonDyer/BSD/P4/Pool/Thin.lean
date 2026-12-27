module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Kit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pack.WalkKit


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool

noncomputable def coloredKit (C : Context) (s : Bead.Spec) : FullKit C s := by
  exact Pack.WalkKit.chosen C s

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
