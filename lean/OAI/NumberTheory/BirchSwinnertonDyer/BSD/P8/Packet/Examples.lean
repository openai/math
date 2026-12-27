module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Input
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Curves
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Packet.Examples
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Packet.Marks
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Triple
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Exact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Mod


public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Packet

open Common P6.Three89
open BSDSpec.Conductor

theorem exists_isTheta {q : Nat.Primes} {n : ℕ} (χ : Character q n)
    (hg : F1.GoodAt (ratPlace q)) :
    ∃ Θ, χ.IsTheta F1.spec Θ := by
  exact (marks Quintic.triple exactF0).some.integral χ hg exactF1.1

theorem examples_three89 : BSDSpec.P8.Packet.Examples F1.spec := by
  exact (marks Quintic.triple exactF0).some.examples389 conductorF1

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Packet
