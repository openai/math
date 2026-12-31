module
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Performance
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Signal
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Agora.Depot

/-! # Horizontal eligibility across width extension -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
open ArithmeticIntersections Arith LatticeModifications Supply Clearance Latitude Regional WireSys

variable {F : Type} [Field F] [NumberField F]
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {g : Config F} {I J : Type}

variable [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]

/-- Width qualification for a horizontal booking. -/
abbrev plays (W : Agora g) {X : WireSys W.bg.N} {U : UFrame I} {V : UFrame J}
    (z : Booking W.toPallas (fun _ => X) U V) (P : Seat W.toPalace X U) : Prop :=
  P.Encore z.q.eval z.b z.T z.p (g.clock.vol z.δ)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
