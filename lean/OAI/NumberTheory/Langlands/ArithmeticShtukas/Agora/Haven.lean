module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Marconi
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Cruise
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Agora.Consulate
public import OAI.NumberTheory.Langlands.LatticeModifications.Costume.Track
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.WideService

/-!
# Entering actual port
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Agora

open Tempest

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup
open Filter WireSys
open scoped Ac

variable {F : Type} [Field F] [NumberField F]
    [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
    {g : Config F}

variable (W : Agora g) (e : Donor W.T.K) (he : e.p ∉ g.S₀)

/-- Actual port. Unlike internal chamber ships, the actual port may
correspond to a more extensive slot store. Ignore the store as far as
the ship syntax goes; buyer guards will operate between specified lanes
on both sides, not via `loc`. -/
@[instance_reducible] def haven : PortCall W.store (W.o e he).sys.op where
  A := (W.act e he).A.op
  linear := (W.act e he).minusQ
  wire := (W.act e he).emb.op
  loc _ := ⊤
  seed := (W.act e he).seed
  test := (W.act e he).test
  special := (W.windowIssuer e.p e.eval).tailor.special

theorem haven_complete : LengthComplete (W.haven e he).A.C :=
  inferInstanceAs (LengthComplete (W.act e he).A.C.op)

variable [VelocityKit.{0}]

theorem haven_years {I : Type} (w : I → ℝ) :
    (W.haven e he).ship.years W.shop (fun i => Cloud.normalize (w i)) =
      (W.Q e he).film.years w := rfl

/-- Keep one actual year as reference and change the lamp according
to width. Definitionally the same years as `W.Q`. -/
@[instance_reducible] def widePort : WideService g.setup W.bg.N.op e.p where
  scope := W.scope e he
  script := (W.Q e he).script
  reels :=
    { reel := ((W.haven e he).ship.actor W.shop).track 0 Cloud.normalize
      ask := (W.Q e he).film.ask }

theorem widePort_service : (W.widePort e he).service = W.Q e he := rfl

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Agora
