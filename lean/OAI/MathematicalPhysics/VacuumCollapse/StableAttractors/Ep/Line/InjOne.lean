module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.BurstStage
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdPacketBurstIndex
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthInteriorState
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketBurstListen
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthLF

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line.Post

-- internal

/-!
# Local data and per-packet injection

An individual coupon; `Ep.inject` sums these.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line

set_option autoImplicit false
public section
noncomputable section

open Packet ER Fifth

/-- Metric and scale increments on the flight segment. -/
@[expose] def listen [Epoch] [Cur] (u : XState) : LF :=
  fun x => (packetRead u.h x, scaleAux u.M x, 0)

-- begin internal

namespace Stamp

variable [Epoch] [Cur]

private abbrev Pair := LF × FVec

private def input (u : XState) (i : BID) : Pair :=
  (listen u, u.F i.1)

/-- Linearization by arc coefficient. -/
private def delta (i : BID) (v : Pair) : CLight :=
  K.pcoeff .arc (fun t => stamp i (t • v.1) (t • v.2)) 1

/-- Harmless floor to avoid zero normalizer on zero inputs. -/
private def dust (t : ℝ) : ℝ :=
  Real.exp (-K.val * |t|) * K.val ^ (-K.val)

private def samples (u : XState) (i : BID) : Set ℝ :=
  let s := (birth i).slot
  {r | r = dust s ∨ r = ‖u.F i.1‖ ∨
    (∃ x ∈ wedge 20, x 0 ≤ s + 10 ∧ r = ‖u.h x‖) ∨
    ∃ j, mark j ≤ s + 10 ∧ r = ‖u.M j‖}

private def budget (u : XState) (i : BID) : ℝ :=
  sSup (samples u i) * K.val ^ (100*p)

end Stamp

open Stamp

-- end internal

/-- Per-packet linear prescription. -/
def injOne [Epoch] : ℋ (XState → BID → CLight) := /-impl-/
  fun u i => budget u i • delta i ((budget u i)⁻¹ • input u i)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line
