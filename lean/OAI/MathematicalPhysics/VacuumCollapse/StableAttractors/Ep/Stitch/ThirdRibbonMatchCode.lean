module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Stitch.Dot
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonMatchEnvelope
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.Pour.CalcComplexChord -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Radio.Rotate

-- internal

/-!
# Message encoding on one ribbon

Encode the TT envelope of an incoming ribbon as a comoving packet
profile (a primitive message for the indicial problem); conversely
given a variation of background and message, set corresponding
incoming ribbon data. See `Polarizations`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Stitch

set_option autoImplicit false

noncomputable section

open Packet Ribbon ER

variable [Epoch]

@[expose] public section

/-- The designed incoming ribbon envelope, along with the plane and axis
dot in which to interpret it. -/
structure Ticket where
  s : Span
  seed : Seed
  spot : Dot
  inc : Incoming

def Ticket.parcel [Cur] (k : Ticket) : Parcel := Stitch.parcel k.s k.seed

def dot (S : Stage) (t : ℝ) : Dot := (S.axis t, S.slots t)

def Ticket.spin (k : Ticket) : ℝ := 2 * rates.ω * k.s.lo

namespace Harmonic

/-- Two complex amplitudes on one harmonic. -/
abbrev Pair := Fin 2 → ℂ

/-- Pointwise incoming amplitudes: gauge vector at positive harmonic
(in the "real part" convention), plus and minus TT channels. -/
abbrev Triple := Four ℂ × ℂ × ℂ

def triple (g : Incoming) (y : X 3) : Triple := (g.a y, g.b y, g.minus y)

end Harmonic
end

-- begin internal

namespace Harmonic
open scoped ComplexConjugate

def ofTriple (z : X 3 → Triple) : Incoming where
  a y := (z y).1
  b y := (z y).2.1
  minus y := (z y).2.2

/-- TT pair z is a negative harmonic (physical value at phase ψ:
`2 Re (exp(-iψ) z)`, componentwise). Equivalently one can read off
the full, complex TT signal (plus component + i × cross component)
as `exp(iψ) * plus z + exp(-iψ) * minus z`. -/
def plus : Pair →ₗ[ℝ] ℂ where
  toFun z := conj (z 0) + Complex.I * conj (z 1)
  map_add' x y := by simp; ring
  map_smul' a x := by simp; ring

def minus : Pair →ₗ[ℝ] ℂ where
  toFun z := z 0 + Complex.I * z 1
  map_add' x y := by simp; ring
  map_smul' a x := by simp; ring

/-- The circular case: minus vanishes and plus is b. -/
def circular (b : ℂ) : Pair :=
  ![conj b / 2, Complex.I * (conj b / 2)]

/-- Lift for non-pure signals as well. -/
def tune (l : Four ℂ) : Pair →ₗ[ℝ] Triple where
  toFun z := (fun i => l i * plus z + conj (l i * minus z), plus z, minus z)
  map_add' x y := by
    simp only [map_add, Prod.mk_add_mk, Prod.mk.injEq, and_true]
    funext i
    simp; ring
  map_smul' a x := by
    simp only [map_smul, RingHom.id_apply, Prod.smul_mk, Prod.mk.injEq, and_true]
    funext i
    simp; ring

end Harmonic

namespace Ticket
variable (k : Ticket)

open Harmonic Source.Radio Packet.Pour

/-- Desired envelope in message basis, with phase removed. -/
def envelope : CMsg := fun y =>
  chord ((rotate (-k.spin)).comp k.spot.B.inv.clm) (circular (k.inc.b y))

/-- How a demodulated message sounds in this TT basis
(with spin rotation; amplitude a). -/
def sound (d : Dot) (a : ℝ) : Pair →L[ℂ] Pair :=
  chord (d.B.clm.comp (a • rotate k.spin))

/-- Decode at an already-demodulated pair. -/
def decode (d : Dot) (a : ℝ) : Pair →ₗ[ℝ] Triple :=
  (tune d.lift).comp ((k.sound d a).restrictScalars ℝ).toLinearMap

/-- Receiving a message (including its gauge lift). -/
def receive (d : Dot) (a : ℝ) (m : CMsg) (y : X 3) : Triple :=
  k.decode d a (unwrap k.s k.seed m y)

end Ticket

-- end internal

open Harmonic

/-- Message inducing this envelope. -/
public def Ticket.letter [Cur] (k : Ticket) : CMsg := /-impl-/
  wrap k.s k.seed k.envelope

/-- Set incoming mode on same plane as ticket, when stage or letter
has changed; the ticket itself replays to `inc` exactly. -/
public def Ticket.code [Cur] (k : Ticket) (d : Dot) (a : ℝ) (m : CMsg) : Incoming := /-impl-/
  ofTriple (k.receive d a m + (triple k.inc - k.receive k.spot 1 k.letter))

public theorem Ticket.replay [Cur] (k : Ticket) : k.code k.spot 1 k.letter = k.inc := /-impl-/ by
  rw [code, add_sub_cancel]
  rfl

@[expose] public section

/-- Play at a given center time and stage. -/
def Ticket.play [Cur] (k : Ticket) (c : ℝ) (S : Stage) (m : CMsg) : Incoming :=
  k.code (dot S (k.s.lo + c)) (S.amp (k.s.lo + c)) m

/-- Tiny amplitude for incoming plot errors. -/
def margin : ℋ ℝ := H.val ^ (-Epoch.big 32_000_000)

variable {n : ℕ}

/-- Plot-free reference test for the design. -/
def refTest (l : ℋ Kit.Lens) : Test (Fin 0) :=
  (Reed.mk (fun _ => baseLoom) 0 RI 1).test (rail l)

/-- Validity of a ticket at a particular lens, including access to the
envelope conversion estimates. -/
structure Invoice (l : ℋ Kit.Lens) (k : ℋ Ticket) : Prop where
  face : Ev (k.s = (album l).s)
  sound : ordinary.Safe {d : Dot | d.Solid} k.spot
  seed : SeedOK (rail l) RI k.seed
  ink : (refTest l).IncomingOK (0 : ℋ (X 0)) (fun _ => k.inc)
  lifted : Ev (k.inc.minus = 0 ∧ ∀ y, ∀ i, k.inc.a y i = k.spot.lift i * k.inc.b y)
  noon : Ev (∀ y, k.s.r / 2 ≤ |y 0| → k.inc.b y = 0)
  roll : Rollup k.s k.seed

/-- Affordable family of frozen incoming messages: base letter with affordable scalar variation
and much tinier additional parcels. -/
def Funded (k : ℋ Ticket) (pc : ℋ (X n)) (m : ℋ (X n → CMsg)) : Prop :=
  ∃ a : ℋ (X n), ∃ b : ℋ (Fin n → CMsg),
    Ev (∀ p, m p = k.letter + ∑ i, p i • (a i • k.letter + b i)) ∧
    ∀ i, K.g.Dom (a i) (pc i) ∧ Put k.parcel (b i) (margin * pc i)

end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Stitch
