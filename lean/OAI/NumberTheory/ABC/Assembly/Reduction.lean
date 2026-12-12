module

public import OAI.NumberTheory.ABC.Assembly.Spec
import OAI.NumberTheory.ABC.Assembly.Assemble
import OAI.NumberTheory.ABC.Assembly.NetworkProof
import OAI.NumberTheory.ABC.Polar
import OAI.NumberTheory.ABC.Decoder.Main
import OAI.NumberTheory.ABC.Transport.BoxMain
import OAI.NumberTheory.ABC.Transport.ExpansionMain

/-!
# Conclusion of §8

Assembly is unconditional (`assembly`). Incompatibility of transport and
saving therefore implies the finite obstruction (`reduction`).
-/

public section

namespace OAI.NumberTheory.ABC.Assembly

open Transport

/-- Assembly: forbidden probes give transport data. -/
theorem assembly : Spec :=
  assemble Polar.signs Polar.polar Decoder.decoder boxTheorems
    (networksExist boxTheorems Expansion.proved)

/-- Reduce the finite obstruction to price-theoretic incompatibility. -/
theorem reduction : Cost.NoTransport → FiniteObstruction :=
  obstruct assembly

end OAI.NumberTheory.ABC.Assembly
