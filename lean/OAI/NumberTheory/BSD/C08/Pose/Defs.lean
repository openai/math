module

public import OAI.NumberTheory.BSD.C03.Maps

/-!
# Interval presentation

Used in the extension and alignment parts. We carry an actual bundle `X` and
present it on a cut interval of a fixed ambient bundle `B`. This is like
`B.link` fixing a fiber other than the canonical one. Keeping the bundle
rather than taking a canonical cut quotient lets operations on presentations
commute definitionally with the underlying bundle operations.

Precisely: take a quotient, then embed as a saturated subobject. A cut of the
represented bundle `X` therefore also gives a cut of `B` on the chosen
interval (its `pre`image). The quotient has kernel the lower endpoint.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj Function

namespace OAI.NumberTheory.BSD.AC.Bundle

variable {A : AC}

structure Pose (B X : A.Bundle) where
  bar : A.Bundle
  π : B ⟶ᵦ bar
  ι : X ⟶ᵦ bar
  surjective : Surjective π.obj
  injective : Injective ι.obj
  strict : TF ι.obj.range.quot

namespace Pose

variable {B X : A.Bundle} (P : B.Pose X)

def pre (U : X.Cut) : B.Cut :=
  P.π.fiber.comap (P.ι.fiber.map U)

def lo : B.Cut :=
  P.pre ⊥

def hi : B.Cut :=
  P.pre ⊤

end Pose
end OAI.NumberTheory.BSD.AC.Bundle
