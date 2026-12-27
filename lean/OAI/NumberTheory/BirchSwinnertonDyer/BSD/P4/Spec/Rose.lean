module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Rose
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Compass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Machine
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Charge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.RoseImpl

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec

open BSDSpec Common

public theorem rose (B : Basin) :
    Ports.Rose (machine B) compass (B.degree (GS.Gm ℚ)) := by
  exact roseImpl B

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec
