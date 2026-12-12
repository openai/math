module

public import OAI.AlgebraicGeometry.ZilberPink.Period.Pair
public import OAI.AlgebraicGeometry.ZilberPink.Period.Nonempty
public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Main

/-!
# Bundled internal instruments

For shorthand with dependent indices.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Period

open OAI.NumberTheory.Transcendence
open Groups PeriodBounds MarkedSystems Matrix

open Nonstandard

/-- An instrument including its base index. -/
structure SystemData where
  i : FI
  X : AffineSystem i

instance (i) : Nonempty (AffineSystem i) := by
  obtain ⟨H⟩ := (inferInstance : Nonempty Hall)
  exact ⟨⟨H, 0, .of Unit, .tate _ _ 0, 0, 0, 0, Empty, Empty.elim, Empty.elim, 0⟩⟩

instance : Nonempty SystemData := by
  obtain ⟨X⟩ := (inferInstance : Nonempty (AffineSystem (.of Unit)))
  exact ⟨⟨_,X⟩⟩

def SystemData.pair (A B : SystemData) (k : FI) (e : k ≃ (A.i ⊕ B.i)) : SystemData :=
  ⟨k, A.X.pair B.X e⟩

variable [M : Nonstandard.World]

abbrev InternalSystem := ★SystemData

end OAI.AlgebraicGeometry.ZilberPink.Period
