module

public import OAI.NumberTheory.Langlands.Reamp
import OAI.NumberTheory.Langlands.WireSys.Amplifier.ReampPull
import OAI.NumberTheory.Langlands.WireSys.Amplifier.ReampSpectate

/-!
# Amplifier reindexing kit proof
-/

namespace OAI.ArithmeticGeometry.Langlands

open NumberTheory.Langlands

public theorem reamp : Reamp where
  pull A c := A.exists_pull c
  spectate A h := A.exists_spectate h

end OAI.ArithmeticGeometry.Langlands
