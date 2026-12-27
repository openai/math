module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Machine
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Plant

/-!
# Ports — fixed common machine per Basin
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec

open BSDSpec.Ports
open P3.Spec

/-- Common Machine associated to an arbitrary Basin. -/
abbrev machine (B : Basin) : Machine where
  M := menu
  P := plaza B.toContext
  L := alphabet B.toContext
  C := chamber B.toContext
  D := dock B.toContext
  plant := plant B

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec
