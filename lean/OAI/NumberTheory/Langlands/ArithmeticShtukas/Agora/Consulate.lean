module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Agora.Depot
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service
public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Actual.Plate
public import OAI.NumberTheory.Langlands.LatticeModifications.Poster

/-!
# Year services

Attach the donor's actual foreground, widths and agenda to the
consulate. Syntax only. On polished actual venues this is
definitionally the plate service.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Agora

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}] [VelocityKit.{0}]
variable (W : Agora g) (d : Donor W.T.K)

abbrev visa := W.poster d.p d.eval

/-- The year actual service. -/
@[instance_reducible] def Q (hd : d.p ∉ g.S₀) :
    Service g.setup W.bg.N.op d.p where
  scope := W.scope d hd
  script := (W.act d hd).script g.setup
  film := {
    year := fun w => W.hall.year (W.visa d w)
    ask := (W.act d hd).ask
  }
  dials := fun w => W.hall.buttons (W.visa d w)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Agora
