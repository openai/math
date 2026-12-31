module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas.Promenade
public import OAI.NumberTheory.Langlands.LatticeModifications.Income

/-!
# License for ordinary trials

These conditions on worlds in the salary construction ensure
we're entitled to the direct-assay verdicts. Further legitimacy
conditions to be applied to those verdicts (e.g. for the
physical assay) are independent of this license.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.OTrial

open ArithmeticIntersections

open LatticeModifications Supply
open Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F] {g : Config F}
    [Arith.HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
    {s : Stage g.d.N} {I : Type}

structure Recognized (W : Pallas g) [VelocityKit.{0}] : Prop where
  secant : W.T.SecantLaws
  promenade : W.Promenade
  income (d : Donor W.T.K) (hd : d.p ∉ g.S₀) : (W.o d hd).Income (W.scope d hd)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.OTrial
