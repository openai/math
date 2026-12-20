module

public import OAI.NumberTheory.BSD.C07.Profile.Raw
public import OAI.NumberTheory.BSD.C08.Induce.Key

/-!
# Families to be renewed and extended

Full-fledged restriction families with masks compatible with the
given rotations. The objects in the input and output of renewal.
-/

@[expose] public section

namespace OAI.NumberTheory.BSD

variable {A : AC} [A.Tensor] {pr : Set Nat.Primes}
variable {V : PlaceEnv A pr} {G : PhaseGroup}

/-- A full restriction family with good masks. -/
structure MObj (R : Rot V G) where
  x : RDiag A pr
  masks : Masks x G
  good : masks.Good R
  full : x.Full V

namespace MObj

variable {R : Rot V G} (X : MObj R)

theorem base : X.masks.Base V := X.good.toBase

theorem pre : X.x.Pre V := X.full.toPre

noncomputable abbrev bag (B : Box) (K : SlotKey G) (w : ℝ) : A.Bundle :=
  X.masks.bag B K w

end MObj
end OAI.NumberTheory.BSD
