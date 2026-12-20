module
public import OAI.NumberTheory.HeckeWeil.Prism.ForgeAPI
public import OAI.NumberTheory.HeckeWeil.Prism.Wire
public import OAI.NumberTheory.HeckeWeil.T.WidthAPI
public import OAI.NumberTheory.HeckeWeil.T.ScoreAPI
import OAI.NumberTheory.HeckeWeil.Prism.Forge.Proof
import OAI.NumberTheory.HeckeWeil.Prism.Sale.Proof
import OAI.NumberTheory.HeckeWeil.Prism.Wire.Conclusion
import OAI.NumberTheory.HeckeWeil.Prism.Mask.Proof
import OAI.NumberTheory.HeckeWeil.Prism.Pupil.Kernel
import OAI.NumberTheory.HeckeWeil.T.Volume

/-!
# Reuse of prior results

Shortcuts to unconditional APIs, including a quantitative cold wire
estimate. This file is private to the implementation of ordinary contact
estimates, not needed by clients of that construction.
-/

public section

namespace OAI.NumberTheory.BSD.C02.Contact

open HeckeWeil Prism T

scoped instance : ForgeAPI := forgeAPI
scoped instance : SaleAPI := inferInstance
scoped instance : WireAPI := inferInstance
scoped instance : WidthAPI := inferInstance
scoped instance : ScoreAPI := inferInstance

end OAI.NumberTheory.BSD.C02.Contact
