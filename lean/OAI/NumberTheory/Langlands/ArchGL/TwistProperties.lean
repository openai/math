module

public import OAI.NumberTheory.Langlands.ArchGL.Compare
import OAI.NumberTheory.Langlands.ArchGL.Twist
import OAI.RepresentationTheory.Langlands.CoreClosure

namespace OAI.NumberTheory.Langlands.ArchGL

open RepresentationTheory.Langlands

public theorem haveTwistProperties : TwistProperties := by
  exact @twistProperties hasArchInd

end OAI.NumberTheory.Langlands.ArchGL
