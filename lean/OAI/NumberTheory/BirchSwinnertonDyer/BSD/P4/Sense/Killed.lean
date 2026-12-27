module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Incidence.Bounds
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Slot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WCuts

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Incidence.Bridge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Incidence.Pass


public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense

open P2 P3 SharedCat TopologicalSpace
variable {R : Realization} [R.World] {ℓ : Nat.Primes}
variable {I : Type} [Finite I] [LinearOrder I]
variable (S : Sense R ℓ I) {i j : I}

theorem killed_bounds_sector (hij : i ≠ j) (p : Nat.Primes) (E G : Cut Seam)
    (hc : E.val.Compact) (gc : G.val.Compact)
    (a : Cut ℝ) (U : Clopens (PlaceOver (.finite p))) (P : Cut Pole)
    (e : P.val = a.val • Pole.sector (.finite p) U)
    (h : Incidence.Bounds p U E G a) :
    S.Killed [LegTwist.edgeCut i j E, STw.ordPin ℓ i P] (LegTwist.edgeCut i j G) := by
  exact Incidence.pass S hij hc gc a U e (Incidence.local_cast hc gc h)

theorem killed_bounds (hij : i ≠ j) (p : Nat.Primes) (E G : Cut Seam)
    (hc : E.val.Compact) (gc : G.val.Compact)
    (a : Cut ℝ)
    (h : Incidence.Bounds p ⊤ E G a) :
    S.Killed [LegTwist.edgeCut i j E, STw.ordPin ℓ i (WKey.duration (.finite p) a)]
      (LegTwist.edgeCut i j G) :=
  S.killed_bounds_sector hij p E G hc gc a ⊤ _ (by rw [Pole.sector_top]; rfl) h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
