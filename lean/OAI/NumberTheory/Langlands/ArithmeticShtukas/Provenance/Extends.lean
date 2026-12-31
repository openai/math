module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Stage
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Measured

/-!
An inclusion of stocks: generator inclusion & gauge readings.
Used for exact characterization of entry arrows.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance

open LatticeModifications Supply Emission _root_.CategoryTheory Lab

variable {I : Type} {S : Theme I}
variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]

variable (U : UFrame I) (x : Years K S)

/-- Horizontal extensions.

`inc`: actual literal inclusion of the seed graphs, given endpoint records
and face relation.
`seeds`: arrow takes the old generators (entire diagram,
vertices **and** edges) to those on the included graph.
`gauges`: arrow takes gauge to gauge, in the indicated relation.
-/
structure Extends (mode : Seal.Mode) (F : Face) (m : S.Records) (G : Face) (n : S.Records)
    (R : (F → ℂ) → (G → ℂ) → Prop)
    (f : (x.venue U mode F m).C ⟶ (x.venue U mode G n).C) : Prop where
  inc : (x.stage U).Includes F m G n
  seeds : Nonempty
    (((x.scene U F m).gen mode).post f.h ≅
      ((x.scene U G n).gen mode).pre (inc.seeds F.plainHead.eff))
  gauges : Measured (x.venue U mode F m) (x.venue U mode G n) R f

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
