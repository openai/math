module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Token.Linear
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthBusPulse
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Bus.BusTight
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Gate.ScatterBare
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthLayoutBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.TwistScreen

/-!
# Selected beats

A beat reads one row of a computing node with its token supplies. It has
up to one signal input. All other inputs are tokens. This file describes
the selected operation: the monochromatic bare step using the *ideal linear*
tokens. This is also used at zero LF for scalar calibration.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Bus

set_option autoImplicit false

open Far
open Ep (K χ)

/-- Token programs at the leaves of the beat. Other locations disregarded. -/
abbrev Payload := Addr → X 3 → ℂ

structure Beat where
  shape : StarGate 3
  base : Gate
  key : Addr
  tok : Addr → Token
deriving Inhabited

namespace Beat

variable (b : Beat)

/-- Set recipe to a cubic star. This presentation gives definitional
row degree without requiring dependent types. -/
def gate : Gate := { b.base with recipe := b.shape.recipe }

def row := b.gate.recipe.row b.key
def leaf : Fin 3 → Addr := b.row.leaf
def out : Addr := b.row.out
def input (j : Fin 3) : Socket := b.gate.consumes (b.leaf j)
def output : Socket := b.gate.sends b.out
def tx : Tx := b.gate.tx b.out
def collision : Collision 3 := b.gate.collision b.key

variable [Epoch]

structure Good (b : ℋ Beat) (sig : Option (Fin 3)) (screen : Bool) : Prop where
  onBoard : OnBoard b.gate
  key : Ev (b.key ∈ b.gate.recipe.keys)
  link : Ev (b.out ∈ b.gate.links)
  shift : Ev (b.gate.shift b.out = Ep.beatShift)
  center : Ev (b.tx.d = 0)
  gain : Ev (b.gate.gainExp b.key = if screen then χ/2 else 0)
  flat : screen = false → FlatPhase b.gate b.key
  screened : screen = true → SingleScreen 0 b.gate b.key (X.cons 1 0)
  token (i : Fin 3) (_ : some i ≠ sig) :
    Token.Valid (b.tok (b.leaf i)) ∧ Installed (b.tok (b.leaf i)).layout ∧
      Ev ((b.tok (b.leaf i)).out = b.input i)

/-- Admissible payloads on token slots. -/
def Allowed (b : ℋ Beat) (sig : Option (Fin 3)) (pay : ℋ Payload) : Prop :=
  ∀ i : Fin 3, some i ≠ sig →
    Token.Target (1.5 * Ep.q) (-(10^8)) (pay (b.leaf i))

variable [Cur]

def unitPay : Payload := fun a => (b.tok a).unit

/-- Selected bare operation at priced coordinates, reading all positive
fundamental profiles (negative-leg input conjugated internally). -/
def bare (f : LF) (ep : ℤ) (u : Addr → Profile) : Profile :=
  (b.gate.gain b.key) • b.gate.bare f ep b.key u

/-- Program tokens at a beat, using the specified *delivered* era.
Only the token locations are read when supplying a signal. -/
def inputs (f : LF) (ep : ℤ) (pay : Payload) (a : Addr) : Profile :=
  (b.tok a).linear f ep (pay a)

/-- With signal at slot `j`. -/
def run (f : LF) (ep : ℤ) (pay : Payload) (j : Fin 3) (v : Profile) : Profile :=
  b.bare f ep (Function.update (b.inputs f ep pay) (b.leaf j) v)

abbrev single (f : LF) (ep : ℤ) (pay : Payload) :=
  b.run f ep pay 2

def detect (f : LF) (ep : ℤ) (pay : Payload) : Profile :=
  b.bare f ep (b.inputs f ep pay)

end Beat

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Bus
