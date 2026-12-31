module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Program
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Front
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Street.Sunny
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Licensed
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.TwoRoads

/-!
A program's itinerary for motions can equivalently be read
using the recipe "move at the singleton, then enter the mixer,
then …".
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance

open LatticeModifications Supply Travel Emission _root_.CategoryTheory

variable {F : Type} [Field F] [NumberField F] {g : Config F} {L : Ac.{0}} [Tensor L]
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]

variable [Evaluators K] [Serre.Available.{0}] {w : Street g K L}

theorem Program.hub_front [Theme.GrowLaw] [CableKit]
    (sun : w.Sunny) {p : Premiere w} {x} (b : Program p x) (z) {f} :
    Front (rankVenue p) w.D p.m.p b.j b.i b.board z (engine p z) f ↔
      Travels (rankVenue p) w.D p.m.p b.j b.i b.board z (engine p z) f :=
  let d := sun.gen p.hS (loose g)
  front_iff d.gUp sun.law.toBasicLaw d.air (licensed (d.gRad _))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
