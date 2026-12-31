module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac.LogicMake
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Relay.LogicRelay
meta import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price.Lex

/-!
# Gain tokens: hardware

A token supplier is a waveform source implementing the token operation
of Plant.4. A DAC produces at `leaf` price, then a relay line amplifies
to the target. We bake in an extra reserve at the last hop (to be offset
at programming time), so as to accept payloads with large negative cost.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth

set_option autoImplicit false

/-- A token supplier, outputting to one specified socket.
The gate configuration may vary as a function of hops remaining
(after the current one). -/
structure Token where
  region : Addr
  out : Socket
  cfg : ℕ → Relay.Config := fun _ => Relay.basic
deriving Inhabited

namespace Token
open scoped Price

variable [Epoch]

@[price_unfold] def depth : ℕ := Dac.depth + Relay.depth

@[price_unfold] def ticks : ℋ ℤ :=
  ⌈(10^6 * Ep.s) * Real.log Ep.K.val / Ep.Δ⌉

@[price_unfold] def reserve : ℝ := 10^9

section
variable (t : Token)

def leafId : Addr := t.region.slot ()

def leaf : Socket := Dac.output t.leafId

def dacRegion : Addr := t.region.child false

variable [Cur]

def dac : Layout := Dac.make t.dacRegion t.leafId

def line : Relay.Line where
  region := t.region.child true
  input := t.leaf
  output := t.out
  ticks := ticks
  extra := reserve
  cfg n := t.cfg (Relay.rounds ticks - (n + 1))

def layout : Layout := t.dac + t.line.layout

end

/-- Conditions on a token supplier. -/
structure Valid (t : ℋ Token) : Prop where
  zone : Ev (¬ t.out.zone.Supply)
  weak : Ev (t.out.strong = false)
  uncut : Ev (t.out.cut = false)
  floor : Ev (t.out.zone.floor ≤ t.out.price)
  upper : Ev (t.out.price ≤ Ep.s)
  cfg (n : ℋ ℕ) : Relay.Valid (t.cfg n)
  amp (n : ℋ ℕ) : Ev ((t.cfg n).amp ≠ 0)

end Token

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth
