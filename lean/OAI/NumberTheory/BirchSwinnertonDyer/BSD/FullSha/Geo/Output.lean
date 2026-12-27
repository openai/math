module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Geo.Ferry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Mat.Output
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Shifts
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Geo.Transfer.Proof

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Geo

open P2 P2.H Filter

/-- A ferry exists for all plans and masks with marker/dial of mass one. -/
theorem eventually_ready {A : Arith} [Shifts A] [P2.H.Good A]
    (w : BSD.H.Mat.World A) : ∀ᶠ k in huge, ∀ᶠ s in k.life, Ready A s := by
  exact Transfer.proof w

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Geo
