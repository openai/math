module

public import OAI.NumberTheory.Langlands.LatticeModifications.Anchor.Portico
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Core
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo.Claim
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Fair
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Seat.Purchaser
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Rate
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Sign.Band
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Booking
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Room

/-!
# Regional vouchers
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig

open Regional
open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Supply Gig
open Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
  {W : Agora g}
variable {I J : Type} {U : UFrame I} {V : UFrame J}

open Anchor Cuisine

namespace Seat
variable {S : FieldSetup F} {A : Palace S}
variable {X : WireSys A.bg.N}

abbrev Dancer (P : Seat A X U) :=
  Recipe U (P.years.lamp P.m) (Plaque S)

end Seat

namespace Seat

variable {X : WireSys W.bg.N}
variable (P : Seat W.toPalace X U)
variable (z : Mood W.toPallas (fun _ : I => X)) (s : Sign) (fc : Col → g.clock.Color)
variable (j : ℚ) (l h : ℝ)

/-- Voucher sold at this office. Two heights track respectively the
realm of authorization (typically width threshold low) and of resonance
(where the broker approves this specific issue). -/
abbrev Voucher (r : P.Dancer) : Prop :=
  Choreo.Claim (P.career s.pair.face) P.buttons (fun _ => g.clock.totalDim)
    (s.band j l) (s.band j h) (rate g.clock s fc j)
    (z.bill s fc j) (z.meeting s fc j) r

end Seat

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
