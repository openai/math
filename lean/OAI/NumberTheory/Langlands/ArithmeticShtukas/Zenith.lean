module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay
import OAI.NumberTheory.Langlands.LatticeModifications.KitClosure
import OAI.ArithmeticGeometry.Langlands.BrewProof
import OAI.NumberTheory.Langlands.BlendProof
import OAI.ArithmeticGeometry.Langlands.ReampClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PairInvariantClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveStabilizers.Stabilizers

/-! Activating the kit -/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open ArithmeticGeometry ArithmeticGeometry.Langlands FundamentalCurve

open LatticeModifications AG
open scoped AG.Concrete LatticeModifications.Concrete

private theorem threaded : Threaded := by
  constructor
  intro p _ k _ _ _ n E _
  exact Concrete.rationalInvariance ..

public theorem zenith_exists : Nonempty Zenith := by
  obtain ⟨kit⟩ := dayKit_exists
  have := brew_proof
  exact ⟨{
    toDayKit := kit
    brew := brew_proof
    blend := blend_theorem
    threaded := threaded
    reamp := reamp
    stab := HaveStabilizers.proved
  }⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas
