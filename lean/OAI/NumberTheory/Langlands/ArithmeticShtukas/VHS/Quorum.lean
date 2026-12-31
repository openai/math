module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS.Pact
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS.Value
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Rights
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Routing

/-!
# Vertical year crew and wage requests

The same sheet applies to both oriented rebate plans; weather and charge
amounts have a common control scale, while actual payloads need not agree.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup
open Supply Latitude Mountain Clearance
open Tempest

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
  {W : Hanger g} {S : Finset Nat.Primes} {s : Stage g.d.N}

variable (P : Pact W S s) (b : Spark g)

open Diagonal
variable {Q : WireSys W.bg.N.op} {σ : SpoolData W.bg.N.op}
  (d : Harbor W.M (W.gsys S s).op Q σ)


variable {I : Type}

/-- Era room carrier with its lane routing. -/
abbrev shiftCrew (x : Craft W S s) (v : I → x.View) (r : Routing x W.routes) :
    Crew W.bg.N.op ((W.G S s).script.theme I) where
  years := x.years W.shop v
  p := x.buttons W.shop v
  streets _ := r.route

/-- Room carrier at widths varying over years. -/
abbrev vc (w : I → SpanWidth) :=
  shiftCrew (W := W) d.vert w (d.vertRoute W.routes)

namespace Pact

abbrev temp (ι : Bool) := thermo b ι P.t

/-- Requests assigned by the poll and its static schedule. -/
abbrev bill (ι : Bool) (U : UFrame I) (x : Craft W S s) (v : I → x.View)
    (m : ((W.G S s).script.theme I).Records) (τ : Mountain.Task (Worth.Mask g.setup)) :
    Grant (Worth.Mask g.setup) (x.years W.shop v) U m where
  recipe := (P.issue U x v).recipe m ι τ.a
  rate := rate b τ

abbrev vb (ι : Bool) (U : UFrame I) (w : I → SpanWidth) :=
  P.bill b ι U d.vert w

end Pact

end OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS
