module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LatToFormal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.BoundedSlopes

/-!
# Frames through a local port
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Arith
open scoped Ac

variable {R : Arith} (v : R.Place) [v.Central] {A B : R.Bundle}

/-- A bounded lattice displayed by an invertible local port connector. -/
structure Crate (A : R.Bundle) where
  port : R.Bundle
  g : IsoA (v.atL port.inB) (v.atL A.inB)
  x : v.Lat A
  act : BF.act (v.bounded.iso g) (BL.base _) = v.formalLat A x

namespace Crate

variable {v}

abbrev Good (C : Crate v A) := C.port.BoundedSlopes

@[instance_reducible] def origin (v : R.Place) [v.Central] (A : R.Bundle) : Crate v A where
  port := A
  g := .refl _
  x := 0
  act := (BF.act_refl _).trans (v.formalLat_zero A).symm

@[instance_reducible] def canonical (x : v.Lat A) : Crate v A where
  port := x.form.rep
  g := ⟨x.repIso.hom, x.repIso.inv, x.repIso.hom_inv, x.repIso.inv_hom⟩
  x := x
  act := rfl

end Crate
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
