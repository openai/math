module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharpEval
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Rings

/-!
# Prices on arithmetic matrices

The price of an arrow between projectives over the rational or integral
arithmetic endomorphism ring is defined to be that of its evaluation at
infinity (with the max gauge).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Price

open Log P3.Vol
variable {P : Probe} [P.Saturated] {W : Lat P}

instance : Price (Raw W.Λ) := evalRaw W.actArch
instance : Price (Raw W.A) := evalRaw W.actArchA

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Price
