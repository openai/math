module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf.Spindle.Press

/-!
# Static resized station years
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf

open _root_.CategoryTheory LatticeModifications Supply PIT Emission Cuisine DG Cache Filter Topology

open scoped Ac
open Reservoir

variable [Serre.Available.{0}] [Wires.ExtensionKit.{0,0}]
variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
  {M : Type}


namespace Spindle

open Bench Thread TriCat

variable [GeneralizedBooleanAlgebra M]
variable (d : Spindle K S M)

abbrev reset (r : ∀ i, Galley.Layout (d.R.bench i).S) : CloudYears K S d.R.A :=
  { d.x with
    rolesSeed := fun i => (r i).rolesSeed
    rolesTest := fun i => (r i).rolesTest
    regionSeed := fun i => (r i).regionSeed
    regionTest := fun i => (r i).regionTest }

abbrev xYears := d.reset d.c.A
abbrev yYears := d.reset d.c.B

end Spindle
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf
