module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Systems
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Bridge

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato

open Common
open Nat (Primes)

public theorem Rig.chart_quay {E : EC ℚ} {W : WeierstrassCurve ℤ} {p : Primes}
    (R : Rig E W p) : ∃ c : Chart E W p, c.R = R := by
  exact R.chart_impl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato
