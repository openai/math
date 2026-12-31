module
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.SlotPrice
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Radio
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.WorldCore

/-!
# Era booking data

A signal: appointment donor, expected terrain and weather gauge,
tariff. A mood: era mission buying high-width coverage on the same
tariff. A booking: mission with the route for actual ingress.
The structures in this file carry no qualification conditions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
open ArithmeticIntersections Arith LatticeModifications Supply Clearance Latitude Regional WireSys

variable {F : Type} [Field F] [NumberField F]
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {g : Config F} {I J : Type}

structure Signal (W : Pallas g) where
  q : Donor W.T.K
  hq : q.p ∉ g.S₀
  δ : g.d.Leg → ℝ
  D : Domain g.clock
  card : TariffCard
  hi : ℝ
  t : Terrain (W.scope q hq) (fun _ => g.slot (W.scope q hq))

namespace Signal
variable {W : Pallas g} (z : Signal W)

abbrev o := W.o z.q z.hq

abbrev l := W.scope z.q z.hq

abbrev a := g.slot z.l

abbrev Track := Terrain z.l (fun _ => z.a)

abbrev n := Regional.cradle g z.l

abbrev fold (fc : Col → g.clock.Color) := g.clock.shift z.δ ∘ fc

def w (s : Sign) (fc : Col → g.clock.Color) :=
  g.clock.speed (z.fold fc s.left)

end Signal

structure Mood (W : Pallas g) (X : I → WireSys W.bg.N)
    extends Signal W where
  run : Mission.Run X toSignal.o toSignal.l (fun _ => toSignal.a)

structure Booking (W : Pallas g) (X : I → WireSys W.bg.N)
    (U : UFrame I) (V : UFrame J) extends Mood W X where
  b : U.Branch V
  T : J → toSignal.Track
  p : Fuze X (fun _ : J => toSignal.o.sys)

abbrev Booking.Live {W : Pallas g} {X : I → WireSys W.bg.N}
    {U : UFrame I} {V : UFrame J} (z : Booking W X U V) : Prop :=
  Gig.Live z.run z.b z.T z.p

namespace Signal
variable {W : Pallas g} (z : Signal W) {X : I → WireSys W.bg.N}

def visit (U : UFrame I) (e : ∀ i, (X i).Emb z.o.sys) (T : I → z.Track) :
    Booking W X U U where
  toSignal := z
  run := radio e T
  b := .id U
  T := T
  p i _ := (e i).spec

lemma visit_live (U : UFrame I) (e : ∀ i, (X i).Emb z.o.sys) (T : I → z.Track) :
    (z.visit U e T).Live :=
  radio_live ..

variable {U : UFrame I} {V : UFrame J}
    (b : U.Branch V) (T : J → z.Track) (p : Fuze X (fun _ : J => z.o.sys))

def drive : Booking W X U V where
  toSignal := z
  run := liveRun b T p
  b := b
  T := T
  p := p

lemma drive_live : (z.drive b T p).Live :=
  driven ..

end Signal

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
