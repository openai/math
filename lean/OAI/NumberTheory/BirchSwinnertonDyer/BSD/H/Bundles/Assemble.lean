module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Assembly
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.StableDef
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Joint.AssemblyConstruction

/-!
# Homogeneous to heterogeneous
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles
open H2

theorem assemble {P : Places} {R : Rig} (S : HSystem P R) (h : Stable S) :
    Nonempty (Assembly S) := by
  exact Joint.assemble S h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles
