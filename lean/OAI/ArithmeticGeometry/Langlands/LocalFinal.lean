module

public import OAI.ArithmeticGeometry.Langlands.LocalAvatar.LocalAPI
public import OAI.ArithmeticGeometry.Langlands.UnramifiedComparison.Unramified
public import OAI.NumberTheory.Langlands.Period.Closure
public import OAI.NumberTheory.Langlands.LocalWD.Canonical.GeoClosure
public import OAI.ArithmeticGeometry.Langlands.Sen.InertiaAPI
import OAI.ArithmeticGeometry.Langlands.AvatarLocal.LocalProof
import OAI.ArithmeticGeometry.Langlands.Sen.InertiaClosure
import OAI.NumberTheory.Langlands.RamificationClosure
import OAI.NumberTheory.Langlands.LocalReciprocityClosure
import OAI.NumberTheory.Langlands.Period.Canonical.HTClosure
import OAI.ArithmeticGeometry.Langlands.Geo.Canonical.Closure
import OAI.NumberTheory.Langlands.LocalWD.Canonical.TheoryClosure

/-!
# Local avatars, closure
-/

public section

namespace OAI.ArithmeticGeometry.Langlands

open NumberTheory.Langlands
open scoped Period.Canonical LocalWD.Canonical
open scoped Geo.Canonical FF.Canonical

theorem localAvatarInertia : Sen.InertiaAPI := by
  have := localRamificationLaw
  exact Sen.inertiaAPI

theorem unramifiedComparison : UnramifiedComparison := by
  exact AvatarLocal.proofUnram

theorem localAvatar : LocalAvatar := by
  have := localReciprocity
  have := lubinLaw
  have := localAvatarInertia
  exact AvatarLocal.proofAvatar

end OAI.ArithmeticGeometry.Langlands
