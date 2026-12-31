module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Fairway
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.VoyagePlan
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Reader.Recorded
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Reader.InStep
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Variable.Grows
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Stage.Score
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Agora.Forecast
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel.Plan.Engine

/-!
# Cumulus authorization

Capsule for operating the era traffic at a fixed expansion. No age
requirement or legitimacy claim about economic or other downstream uses.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup
open Filter WireSys
open scoped Ac

variable {F : Type} [Field F] [NumberField F]
    [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
    [Serre.Available.{0}] [Brew] [Blend]
    {g : Config F}

variable [VelocityKit.{0}] [Reamp.{0}]

namespace Cumulus

variable {W : Hanger g} {S : Finset Nat.Primes} {h : Stage g.d.N} {hs : h.size < g.d.N}
    (c : Cumulus W S h hs)

def Prediction : Prop :=
  letI := c.can
  ∀ e he ha, W.Forecast e he S ha c.radio c.d.sky.w (px h hs) (py h hs)

/-- Physical conditions and traffic. -/
structure Atmos : Prop where
  covers : g.S₀ ⊆ S
  axes : c.Axes
  back {X} (p : (W.gsys S h).pred X) :
    c.k.sp ((W.lock S).reindex (more h hs) p) = p
  mass : c.σ.mass = W.foundry.rank
  register : c.d.Register W.shop
  daylight : c.d.sky.Daylight
  scored : ∃ m, Nonempty (c.d.s.Score m)
  prediction : c.Prediction
  shore (e he) :
    (W.haven e he).seed = (W.road e he).place seedLane ∧
    (W.haven e he).test = (W.road e he).place testLane
  key (e he) : (W.haven e he).ship.tailor.Key W.shop
  sail {I J : Type} {E : UFrame I} {R : UFrame J}
      {x y : Ship W.store (W.gsys S (h.next hs)).op} {v w} {b : E.Branch R}
      {f : Ferry x v y w b} :
    c.d.Crew x → c.d.Crew y → f.OK → c.FerryFare f
  receipt {I J : Type} {E : UFrame I} {R : UFrame J}
      (e : Donor W.T.K) (he ha) {B : Vice.Book (h.next hs) c.Ang e.p J} {b : E.Branch R} {u w} :
    B.Time (px h hs) c.U b u w → c.Receipt e he ha B b u w

/-- Activation key: harbor ready with fare coverage, reader and engine. -/
structure Capsule : Prop extends c.Atmos where
  replay : c.replay.Live c.U
  grows : c.drawer.Grows (fun w => w.val)
  live (e he ha) : (c.reader e he ha).Live (px h hs) (py h hs) c.U
  recorded (e he ha) :
    (c.reader e he ha).Recorded (px h hs) c.U c.replay
  step (e he ha) :
    Service.Reader.InStep (G := W.G S (h.next hs)) (W.widePort e he) c.drawer
      (c.reader e he ha) (px h hs) c.U
  engine (r : Regatta) :
    r.Brisk →
    (c.d.helm W.shop r).Engine c.d.sky.exp c.d.H.stored c.d.sky.floor

end Cumulus

/-- Uniform availability for a hanger. -/
def Weatherproof (W : Hanger g) : Prop :=
  ∀ S h hs, g.S₀ ⊆ S → ∃ c : Cumulus W S h hs, c.Capsule

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest
