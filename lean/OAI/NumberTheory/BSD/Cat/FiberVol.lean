module

public import OAI.NumberTheory.BSD.Cat.FiberKit
public import OAI.NumberTheory.BSD.Cat.Link

public section

namespace OAI.NumberTheory.ShaFiniteness.Stage.FiberKit

variable {G : Stage} (K : G.FiberKit)

instance : K.forget.Vol where
  vol_obj _ := rfl

end OAI.NumberTheory.ShaFiniteness.Stage.FiberKit
