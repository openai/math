module

public import OAI.NumberTheory.ABC.Transport.ExpansionSpec
import OAI.NumberTheory.ABC.Transport.ExpansionPath
import OAI.NumberTheory.ABC.Transport.BoxMain
import OAI.NumberTheory.ABC.Transport.HermiteMain

/-!
# Box expansion (end of §7)
-/

namespace OAI.NumberTheory.ABC.Transport.Expansion

public theorem proved : Spec :=
  of_geometry_hermite boxTheorems Hermite.established

end OAI.NumberTheory.ABC.Transport.Expansion
