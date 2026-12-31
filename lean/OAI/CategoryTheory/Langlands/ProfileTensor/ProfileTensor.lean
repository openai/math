module

public import OAI.NumberTheory.Langlands.Length.ProfileDefs
public import OAI.NumberTheory.Langlands.TensorSb

/-!
# Profile tensor

A scalar-evaluated window category with central depths and right-exact tensor,
multiplicative on profiles.
-/

@[expose] public section

namespace OAI.CategoryTheory.Langlands

open NumberTheory.Langlands

open scoped Ac

class ProfileTensor (C : Ac) [Abel C] [Measured C] [TauDepth C] [SemTensor C] : Prop
    extends TensorRightExact C, (len C).DepthBounded where
  tau_tensor (t : ℝ) (X Y : C) : tau t (X ⊗ₒ Y) = X ◁ₐ tau t Y
  profile_tensor (X Y : C) (t : ℝ) :
    (len C).profile (X ⊗ₒ Y) t = (len C).profile X t * (len C).profile Y t

end OAI.CategoryTheory.Langlands
