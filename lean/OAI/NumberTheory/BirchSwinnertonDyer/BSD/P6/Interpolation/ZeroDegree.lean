module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Charge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Peer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed.Pot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Parity
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Accrual
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Main
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Arithmetic


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation
open Common P4

theorem calibratedParity (B : Basin) (E : EC ℚ) (hp : E.HasPeer) :
    B.degree (GS.Gm ℚ) = 0 ∧ ∀ p, E.Parity p :=
  Prim.mint.parity (EC.hasPeer_zero Star.rank_one) B E hp

theorem zeroDegree (B : Basin) : B.degree (GS.Gm ℚ) = 0 :=
  (calibratedParity B _ (EC.hasPeer_zero Star.rank_one)).1

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation
