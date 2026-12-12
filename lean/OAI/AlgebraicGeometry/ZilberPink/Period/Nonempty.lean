module

import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.MarkedBase

/-!
# Inhabited collections

The Hall singleton witness is adapted from GeometricPeriods.Voyage.Transit
(OpenAI period program release), `point`.
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Period

open OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems

instance : Nonempty Hall :=
  ⟨{ E := ⊥
     A := (⊥ : IntermediateField ℚ ℂ)
     smooth := {}
     geometric := fun F _ _ => (Algebra.TensorProduct.lid _ F).injective.isDomain _
     a := ⟨algebraMap _ ℂ, fun _ => rfl⟩ }⟩

instance (H : Hall) : Nonempty H.Mark := ⟨H.zero⟩

end OAI.AlgebraicGeometry.ZilberPink.Period
