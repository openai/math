module

public import OAI.ArithmeticGeometry.Langlands.AvatarAPI.GlobalAPI
public import OAI.NumberTheory.Langlands.Period.Closure
public import OAI.NumberTheory.Langlands.LocalWD.Canonical.GeoClosure
import OAI.NumberTheory.Langlands.GlobalReciprocityClosure
import OAI.NumberTheory.Langlands.LocalReciprocityClosure
import OAI.ArithmeticGeometry.Langlands.Avatar.Step
import OAI.ArithmeticGeometry.Langlands.LocalFinal
import OAI.NumberTheory.Langlands.Period.Canonical.HTClosure
import OAI.ArithmeticGeometry.Langlands.Geo.Canonical.Closure

/-!
# Global avatar, closure
-/

public section

namespace OAI.ArithmeticGeometry.Langlands

open NumberTheory.Langlands
open scoped Period.Canonical LocalWD.Canonical
open scoped Geo.Canonical

theorem avatarAPI : AvatarAPI := by
  have := globalReciprocity
  have := localReciprocity
  have := localAvatar
  exact Avatar.step

end OAI.ArithmeticGeometry.Langlands
