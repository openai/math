module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Orbit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.JumpOrdinary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Read
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.OrdinaryProof

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P2.Realization

open P3 SharedCat QSlot TowerEnd

variable (R : Realization) [R.World]
variable {I : Type} [Finite I] [LinearOrder I] {i j : I}
variable (p : Nat.Primes) (n : ℕ) (B : AxBlock ℝ I)

/-- Simultaneous finite-coefficient observations hitting an edge. -/
theorem orbit (ij : Twins i j) {E : Cut Seam} (he : E.val.Compact)
    (ps : List (Cut (Twist I Pole Seam)))
    (h : Killed (QSlot ((R.framem (p.val ^ n)).mat B) ps) (seamCut i j E))
    (lx : Live ((R.framem (p.val ^ n)).mat B) [window p i 1] ps)
    (ly : Live ((R.framem (p.val ^ n)).mat B) [window p j 1] ps) :
    ((R.windowActs p n B i).map (slot ps lx)).Orbit
      ((R.windowActs p n B j).map (slot ps ly)) (tsupport E.val) := by
  exact R.orbit_proof p n B ij he ps h lx ly

end BSD.P2.Realization

end OAI.NumberTheory.BirchSwinnertonDyer
