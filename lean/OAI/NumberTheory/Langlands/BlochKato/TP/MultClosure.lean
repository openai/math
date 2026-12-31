module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Powered
public import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Fleet.Mult
import OAI.NumberTheory.Langlands.BlochKato.TP.MultPower
import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.RoyalClosure

/-!
# Batteries with movement laws

Same existence argument as the battery part of `powered` (`PowerClosure`),
now recording the needed multiplier laws at each fee.
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Studio Scale

variable {epochIndex : Unit} [epoch : Epoch epochIndex]
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  [ArtinContact K] [ContactMarginal K] [PrimeDistribution K]

public theorem battery_mult {R : Rates K} [R.Valid]
    {A : Aura K} {l : LieQuotient K} {S : Finset (Place ℚ)}
    (stage : A.StageLights R) (face : A.dye.Face R) (taxed : Pixel.Taxed l S)
    (I : Batch) :
    ∃ b : Battery A R l S I, b.fleet.Mult l S (b.a.coef I) := by
  have s := (Crown.treasury (epoch := epoch) R).troupe
  exact s.summit.multBattery s.pixel s.morning.sound stage face taxed I

end OAI.NumberTheory.Langlands.BlochKato.TP
