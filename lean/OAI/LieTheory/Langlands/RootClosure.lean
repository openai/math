module

public import OAI.LieTheory.Langlands.RootAPI
import OAI.LieTheory.Langlands.GeometryClosure
import OAI.LieTheory.Langlands.WeylIntegration

/-! # Closure: root theory -/

universe u

namespace OAI.LieTheory.Langlands

public instance rootTheory : RootTheory.{u} where
  toRootGeometry := inferInstance
  instRootTheory := rootTheoryFor

end OAI.LieTheory.Langlands
