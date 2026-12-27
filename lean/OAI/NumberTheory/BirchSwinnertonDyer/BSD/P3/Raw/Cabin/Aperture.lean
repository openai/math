module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin.Camera
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CameraWX

/-!
# Chosen inscription
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin

noncomputable def camera {C : P4.Context} (b : Cabin C) : b.Camera := by
  exact b.cameraCase.val

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin
