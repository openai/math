module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.EngineKilnClaspPacket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.ClaspCabin

/-!
# Codec at active nodes

We roll profiles in Penrose coordinates as Kiln packets at one label,
covering all reach points. Conversely read such packets as profiles,
by sampling a seat.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Place Aurora
open scoped Classical

variable [Request] [Design] [Forecast] [E.Size] [Place.Socket] [Zoom]

variable {b : Book} (o : Office b) (p : Pod o.toJar)

structure Packs (l : Label b.page) (f : Packet b.page) : Prop where
  cabin : Cabin o p.age f
  tt : tt o f = f
  tone : PureTone o f p.ζ
  supp {d l'} : CartInt l' → f.seats d l' ≠ 0 → l' = l ∧ p.Reaches d

/-- A representative to test at a booth point:
use U=0, only passive sky. -/
def Pod.test {h : Jar b} (p : Pod h) (z : Booth) : SeatPoint × K × KV 4 :=
  let q := h.a.qs z 0
  let ξ := h.a.mark p.c p.n.job q
  let k := h.a.send p.c (z.2 0) q
  (h.field (![0,0,z.2 1]) ξ k, ξ, k)

/-- A frame, given as functions of pocket point k (before sky slide). -/
structure Mount (A : Type) where
  pack : KV 4 → A → KM
  unpack : KV 4 → KM → A

/-- Fee phase uses the sky slide; frame itself does not. -/
structure Envelope (m : Menu) (A : Type) where
  key : Label m
  fee : K → KV 4 → K
  mount : Mount A

namespace Envelope
variable {A : Type} (s : Envelope b.page A)

def carry (d : SeatPoint) (ξ : K) (k : KV 4) (f : Booth → A) : KM :=
  KC.phase (s.fee ξ (b.fly d.1 k)) • s.mount.pack k (f (p.atBooth d.1 ξ k))

def slots (f : Booth → A) : Seats b.page := fun d l =>
  if l = s.key then
    if hr : p.Reaches d then s.carry o p d hr.choose hr.choose_spec.choose f else 0
  else 0

def push (f : Booth → A) : Packet b.page :=
  publish (s.slots o p f)

def pull [Zero A] (f : Packet b.page) : Booth → A := fun z =>
  if p.Wax z then
    let (d, ξ, k) := p.test z
    s.mount.unpack k
      (KC.phase (-s.fee ξ (b.fly d.1 k)) • f.seats d s.key)
  else 0

end Envelope

def baseEnvelope (k : Form) : Envelope b.page KM where
  key := 0
  fee := p.phase
  mount := ⟨k.fromGlass o.a p.c, k.toGlass o.a p.c⟩

def rayEnvelope (r : Ray b.page) (x : Chit b.page K) :
    Envelope b.page (Fin 2 → KC) where
  key := (p.stem r x).word
  fee := p.phaseTT r x
  mount :=
    let pixel k := o.vignette.view (b.ann.pocketChart k) (p.stem r x).code
    ⟨fun k => (pixel k).emit, fun k => (pixel k).label⟩

def roll (k : Form) (f : Booth → KM) : Packet b.page :=
  (baseEnvelope o p k).push o p f

def read (k : Form) (f : Packet b.page) : Booth → KM :=
  (baseEnvelope o p k).pull o p f

def rollTT (r : Ray b.page) (x : Chit b.page K) (f : IOU) : Packet b.page :=
  (rayEnvelope o p r x).push o p f

def readTT (r : Ray b.page) (x : Chit b.page K) (f : Packet b.page) : IOU :=
  (rayEnvelope o p r x).pull o p f

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln
