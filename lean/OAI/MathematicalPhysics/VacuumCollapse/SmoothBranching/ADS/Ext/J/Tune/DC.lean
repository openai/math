module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysNeutralTicket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Tune.SysEcho

/-!
# The stationary response at a neutral solution

ADS janchor, modulated system. We test the linearization here on
a macroscopic ball: insert a modulation in power, velocity, and
phase; keep scripts, reset, and absent through data unchanged.
The coefficients **evaluated at DC**, also inserting the new data
at DC, should change by a linear expression up to small errors.
This includes WW (giving the stationary result under freezing the
slow modulation at a point, hence relevant even with no WW row
in the final DC system).

What's tested:

* jump/payout and WW readings, including accuracy on lock readings;
* also the trace functional with counterterms.

Here we specify the equations, modulation, and bounds.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Tune

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Pod Soft
open scoped ZoomCalc.Tablet ComplexConjugate

variable [Request] [Design] [Forecast]

section
variable [Zoom]

/-- The setting for testing the DC response. -/
structure Hall where
  s : Stage
  S : Seats
  k : S.Net
  G : Rest
  r : S.Dock
  cap : ℕ

namespace Hall
variable (h : Hall)

/-- Baseline. -/
abbrev base [ResetKit] := h.r.row h.s h.G

/-- Masked reading. -/
def read (r' : Row h.S.toBook) : Bill h.S.toBook :=
  ((h.S.scene h.s h.G).brew r').tally h.cap h.S.neutralMask

/-- Lock charge. -/
def q (z : h.S.Lock) : KC :=
  ((∏ i ∈ (h.S.lock z).support, h.r.amp i : K) : KC) * (h.S.instrument h.s h.G).j z

variable (ξ : Slice h.S.toBook)

/-- Wave phase adjustment. -/
def phi (i : h.S.Wave) : KC :=
  ∫ᶻ z, h.k.dual (.inl z) i • (ξ (.L z) / h.q z) ∂tabZ h.S.Lock

/-- Strike modulation. -/
def shift (a : Atom h.S.toBook) : KC :=
  (h.r.amp a.2 : KC) *
    (ξ (.E a.2) / (2 * (h.r.amp a.2 : KC) ^ 2) + (a.1 : ℤ) • h.phi ξ a.2)

abbrev p := h.s.fy (h.s.v 230.20) - h.s.ny (h.s.v 230.47)
abbrev p' := h.s.fy (h.s.v 230.20) + h.s.ny (h.s.v 230.49)

structure Ready [Casting] [ResetKit] : Prop where
  seats : h.S.Ready h.s h.G .tanner
  chair : h.S.Chair h.s h.k
  net : h.k.Valid h.s
  location : ∃ w j, Trainer.Eligible h.s h.G w ∧ h.S.Station h.s h.G w .tanner j h.r
  deep : h.s.m.v 233 ≤ h.cap
  depth : h.cap ≤ h.s.shelves

structure Ticket [ResetKit] : Prop where
  lifts_q : Lifts h.q
  real_q (z) : conj (h.q z) = h.q z
  low_q (z) : Low (h.s.fy (h.s.v 230.19)) (h.q z)
  earns : (Duty.wage h.s h.S.toBook).Pays h.base

structure Small : Prop where
  lifts_E : Lifts fun i => ξ (.E i)
  lifts_W : Lifts fun i => ξ (.W i)
  lifts_L : Lifts fun z => ξ (.L z)
  real_E (i) : conj (ξ (.E i)) = ξ (.E i)
  price (c) : Price (h.p + xCost h.s c) (ξ c)

structure Trial [ResetKit] (r' : Row h.S.toBook) : Prop where
  valid : ∃ w, r'.Valid h.s w
  dc : r'.DC
  strike (a) : r'.strike a 0 = (h.r.amp a.2 : KC) + h.shift ξ a
  pace (i) : r'.pace i 0 = (h.r.vel i : KC) + ξ (.W i)
  reset : r'.reset = h.base.reset
  thru : r'.thru = 0
  needle : r'.needle = h.base.needle

structure Response [Det.Temper] (P : Bill h.S.toBook) : Prop where
  even (i) :
    Price (h.p' + (2 * h.s.amplitude (h.S.weight i) - h.s.volume - h.s.reward (h.S.side i)))
      ((P.pay 0 (1, i) + P.pay 0 (-1, i)) / 2 -
        (h.r.amp i : KC) ^ 2 *
          ((h.S.swapRate h.s h.G i : KC) * ξ (.E (h.S.bond i)) + ξ (.W i)))
  ward (l) : Rot h.s h.S.toBook l →
    Price (h.p' - h.s.fy (h.s.v 219))
      (P.ww 0 l - ∫ᶻ i, l i • ξ (.E i) ∂tabZ h.S.Wave)
  lock (z) : Price h.p'
    ((∫ᶻ i, h.k.dual (.inl z) i • ((P.pay 0 (1, i) - P.pay 0 (-1, i)) / 2)
      ∂tabZ h.S.Wave) - ξ (.L z))
  high (a) : a ∉ LowMark h.s →
    Price (h.p' - h.s.fy (h.s.v 220)) (P.jump 0 a)
  low (v) : Det.Eligible h.s 0 v → Det.Sized h.s h.G 0 v →
    Price h.p'
      (h.S.tested h.s h.G 0 (P.jump 0) (P.pay 0) v - D h.S h.s h.G h.r.amp ξ v)

end Hall
end

class DCTheory [Casting] [ResetKit] [Det.Temper] : Prop where
  ticket [Zoom] {h : Hall} : h.Ready → h.Ticket
  response [Zoom] {h : Hall} {ξ r'} :
    h.Ready → h.Small ξ → h.Trial ξ r' → h.Response ξ (h.read r' - h.read h.base)

namespace Hall.Ready
export DCTheory (ticket response)
end Hall.Ready

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Tune
